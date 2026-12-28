open Ocaml_tla_core

type t = { scope : Program.scope; expression : Types.type_expr }
type instance = (int * Ty.t) list
type arrows = { arguments : (Asttypes.arg_label * t) list; result : t }
type match_ = Same | Other

let print t = Format.asprintf "%a" Printtyp.type_expr t.expression

let of_binding (binding : Program.binding) =
  {
    scope = Program.inside binding.owner;
    expression = binding.definition.vb_pat.pat_type;
  }

let option_argument t =
  match Types.get_desc t.expression with
  | Tconstr (path, [ argument ], _) -> (
      match Program.type_ t.scope path with
      | Predefined "option" -> Some { t with expression = argument }
      | Predefined _ | Declared _ | Unknown_type _ -> None)
  | _ -> None

let lowering instance =
  let ( let* ) = Result.bind in
  let rec all lowered = function
    | [] -> Ok (List.rev lowered)
    | item :: rest ->
        let* ty = item () in
        all (ty :: lowered) rest
  in
  let rec visit visiting t =
    let within expression = { t with expression } in
    match Types.get_desc t.expression with
    | Tvar _ | Tunivar _ ->
        Option.to_result ~none:"a type variable; add a type annotation"
          (List.assoc_opt (Types.get_id t.expression) instance)
    | Tpoly (body, []) -> visit visiting (within body)
    | Ttuple _ -> (
        match Compat.tuple_type t.expression with
        | Some (Labeled _) | None -> Error (print t ^ " is a labeled tuple")
        | Some (Unlabeled components) ->
            let* types =
              all []
                (List.map
                   (fun component () -> visit visiting (within component))
                   components)
            in
            Ok (Ty.Tuple types))
    | Tconstr (path, _ :: _, _) ->
        Option.fold
          ~none:(Error (Path.name path ^ " is a parameterized type"))
          ~some:(fun argument ->
            Result.map (fun ty -> Ty.Option ty) (visit visiting argument))
          (option_argument t)
    | Tconstr (path, [], _) -> resolved visiting (Program.type_ t.scope path)
    | Tarrow _ -> Error "a function used as data"
    | _ -> Error (print t ^ " is outside the supported subset")
  and resolved visiting = function
    | Program.Predefined "unit" -> Ok Ty.Unit
    | Predefined "bool" -> Ok Bool
    | Predefined "int" -> Ok Int
    | Predefined name -> Error (name ^ " is outside the supported subset")
    | Unknown_type reason -> Error reason
    | Declared declared -> declaration visiting declared
  and declaration visiting (declared : Program.declared_type) =
    let key = declared.type_key and name = declared.type_name in
    let inner expression = { scope = declared.declared_in; expression } in
    if List.mem key visiting then Error (name ^ " is recursive")
    else
      match (declared.declaration.type_kind, declared.declaration) with
      | Type_abstract _, { type_manifest = Some _; type_private = Private; _ }
        ->
          Error (name ^ " is a private abbreviation")
      | Type_abstract _, { type_manifest = Some manifest; _ } ->
          visit (key :: visiting) (inner manifest)
      | Type_abstract _, { type_manifest = None; _ } ->
          Error (name ^ " is abstract and has no visible representation")
      | Type_record (labels, _), _ ->
          let field (label : Types.label_declaration) () =
            let field_name = Ident.name label.ld_id in
            match label.ld_mutable with
            | Mutable ->
                Error (Printf.sprintf "%s.%s is mutable" name field_name)
            | Immutable ->
                visit (key :: visiting) (inner label.ld_type)
                |> Result.map (fun ty -> (field_name, ty))
                |> Result.map_error (fun reason ->
                    Printf.sprintf "field %s.%s: %s" name field_name reason)
          in
          let* fields = all [] (List.map field labels) in
          Ok (Ty.Record { record_key = key; record_name = name; fields })
      | Type_variant (constructors, _), _ -> (
          let case (constructor : Types.constructor_declaration) () =
            let case_name = Ident.name constructor.cd_id in
            let refuse reason =
              Error
                (Printf.sprintf "constructor %s.%s %s" name case_name reason)
            in
            match (constructor.cd_args, constructor.cd_res) with
            | _, Some _ -> refuse "has its own result type"
            | Cstr_record _, None -> refuse "carries an inline record"
            | Cstr_tuple arguments, None ->
                all []
                  (List.map
                     (fun argument () ->
                       visit (key :: visiting) (inner argument))
                     arguments)
                |> Result.map (fun payload : Ty.case -> { case_name; payload })
                |> Result.map_error (fun reason ->
                    Printf.sprintf "constructor %s.%s: %s" name case_name reason)
          in
          let* cases = all [] (List.map case constructors) in
          let case_name (case : Ty.case) = case.case_name in
          match cases with
          | [] -> Error (name ^ " has no values")
          | first :: rest
            when List.for_all (fun (case : Ty.case) -> case.payload = []) cases
            ->
              Ok
                (Ty.Variant
                   {
                     variant_key = key;
                     variant_name = name;
                     constructors = (case_name first, List.map case_name rest);
                   })
          | first :: rest ->
              Ok
                (Ty.Sum
                   { sum_key = key; sum_name = name; cases = (first, rest) }))
      | _ -> Error (name ^ " is an extensible or external type")
  in
  (visit [], resolved [])

let lower instance t = fst (lowering instance) t
let target target = snd (lowering []) target

let rec arrows t =
  match Types.get_desc t.expression with
  | Tarrow (label, argument, result, _) ->
      let rest = arrows { t with expression = result } in
      let argument =
        match Types.get_desc argument with
        | Tpoly (body, []) -> body
        | _ -> argument
      in
      {
        rest with
        arguments = (label, { t with expression = argument }) :: rest.arguments;
      }
  | Tpoly (body, []) -> arrows { t with expression = body }
  | Tconstr (path, [], _) -> (
      match Program.type_ t.scope path with
      | Declared
          {
            declaration =
              {
                type_kind = Type_abstract _;
                type_manifest = Some expression;
                type_private = Public;
                _;
              };
            declared_in = scope;
            _;
          } -> (
          match arrows { scope; expression } with
          | { arguments = []; _ } -> { arguments = []; result = t }
          | expanded -> expanded)
      | Declared _ | Predefined _ | Unknown_type _ ->
          { arguments = []; result = t })
  | _ -> { arguments = []; result = t }

let instantiate ~scheme:schemes ~outer instance =
  let rec visit bound (scheme : Types.type_expr) (instance : Types.type_expr)
      from =
    match (Types.get_desc scheme, Types.get_desc instance) with
    | (Tvar _ | Tunivar _), _ -> (
        let id = Types.get_id scheme in
        match lower outer { from with expression = instance } with
        | Ok ty when not (List.mem_assoc id bound) -> (id, ty) :: bound
        | Ok _ | Error _ -> bound)
    | Tarrow (_, a, b, _), Tarrow (_, c, d, _) ->
        visit (visit bound a c from) b d from
    | Ttuple _, Ttuple _ -> (
        match (Compat.tuple_type scheme, Compat.tuple_type instance) with
        | Some (Unlabeled a), Some (Unlabeled b)
          when List.compare_lengths a b = 0 ->
            List.fold_left2 (fun bound a b -> visit bound a b from) bound a b
        | _ -> bound)
    | Tconstr _, Tconstr _ -> (
        match
          ( option_argument { schemes with expression = scheme },
            option_argument { from with expression = instance } )
        with
        | Some scheme, Some instance ->
            visit bound scheme.expression instance.expression from
        | _ -> bound)
    | Tpoly (scheme, []), _ -> visit bound scheme instance from
    | _, Tpoly (instance, []) -> visit bound scheme instance from
    | _ -> bound
  in
  visit [] schemes.expression instance.expression instance

let compare_state ~state ~identity t =
  let same_identity () =
    match (state : Ty.t) with
    | Variant _ | Sum _ | Record _ -> true
    | Unit | Bool | Int | Option _ | Tuple _ -> (
        match Types.get_desc t.expression with
        | Tconstr (path, _, _) ->
            Option.equal String.equal identity
              (Program.hidden_identity t.scope path)
        | _ -> Option.is_none identity)
  in
  match lower [] t with
  | Ok ty when Ty.equal ty state && same_identity () -> Same
  | Ok _ | Error _ -> Other

let children t =
  let within expression = { t with expression } in
  match Types.get_desc t.expression with
  | Tarrow (_, a, b, _) -> [ within a; within b ]
  | Ttuple _ ->
      Option.fold ~none:[]
        ~some:(fun tuple -> List.map within (Compat.components tuple))
        (Compat.tuple_type t.expression)
  | Tconstr (_, types, _) -> List.map within types
  | Tpoly (body, _) -> [ within body ]
  | _ -> []

let rec state_occurrences ~state ~identity t =
  match compare_state ~state ~identity t with
  | Same -> [ t ]
  | Other -> List.concat_map (state_occurrences ~state ~identity) (children t)

let rec variables t =
  match Types.get_desc t.expression with
  | Tvar _ | Tunivar _ -> `Polymorphic
  | _ ->
      if List.exists (fun child -> variables child = `Polymorphic) (children t)
      then `Polymorphic
      else `Monomorphic
