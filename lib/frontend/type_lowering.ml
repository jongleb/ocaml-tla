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

type row = {
  tags : (string * (Types.type_expr list, string) result) list;
  extent : extent;
}
(** A polymorphic variant type, with a payload or the reason for having none. *)

and extent =
  | Exactly
  | At_most of int  (** Some of these tags; the row variable. *)
  | At_least of int  (** Maybe more tags; the row variable. *)
  | Unusable of string

let row_of (expression : Types.type_expr) (description : Types.row_desc) =
  let recursive () =
    let start = Types.get_id expression in
    let rec visit seen inner =
      let id = Types.get_id inner in
      if List.mem id seen then seen
      else
        let reached = ref (id :: seen) in
        Btype.iter_type_expr (fun next -> reached := visit !reached next) inner;
        !reached
    in
    let reached = ref [] in
    Btype.iter_type_expr (fun next -> reached := visit !reached next) expression;
    List.mem start !reached
  in
  let tag (name, field) =
    match Types.row_field_repr field with
    | Rabsent -> None
    | Rpresent payload -> Some (name, Ok (Option.to_list payload))
    | Reither (true, [], _) -> Some (name, Ok [])
    | Reither (false, [ payload ], _) -> Some (name, Ok [ payload ])
    | Reither _ -> Some (name, Error ("`" ^ name ^ " has several types"))
  in
  if recursive () then
    { tags = []; extent = Unusable "a recursive polymorphic variant" }
  else
    let more = Types.row_more description in
    {
      tags =
        List.sort
          (fun (a, _) (b, _) -> String.compare a b)
          (List.filter_map tag (Types.row_fields description));
      extent =
        (match (Types.get_desc more, Types.row_closed description) with
        | (Tvar _ | Tunivar _), true -> At_most (Types.get_id more)
        | (Tvar _ | Tunivar _), false -> At_least (Types.get_id more)
        | Tconstr _, _ -> Unusable "a private polymorphic variant"
        | _ -> Exactly);
    }

type around = { definitions : string list; abbreviations : string list }
(** The declarations around a type; abbreviations since the last definition. *)

let lowering () =
  let known = Hashtbl.create 16 in
  let ( let* ) = Result.bind in
  let rec all lowered = function
    | [] -> Ok (List.rev lowered)
    | item :: rest ->
        let* ty = item () in
        all (ty :: lowered) rest
  in
  let applied key = function
    | [] -> key
    | arguments ->
        Printf.sprintf "%s(%s)" key
          (String.concat "," (List.map Ty.key arguments))
  in
  let variables labels =
    let rec visit seen expression =
      match Types.get_desc expression with
      | Tvar _ ->
          let id = Types.get_id expression in
          if List.mem id seen then seen else id :: seen
      | _ ->
          let found = ref seen in
          Btype.iter_type_expr
            (fun inner -> found := visit !found inner)
            expression;
          !found
    in
    List.fold_left
      (fun seen (label : Types.label_declaration) -> visit seen label.ld_type)
      [] labels
  in
  let defined around ~family ~key ~name contents make =
    match Hashtbl.find_opt known key with
    | Some ty -> Ok ty
    | None when List.mem family around.definitions ->
        Error (name ^ " is recursive with other type arguments")
    | None ->
        let around =
          { definitions = family :: around.definitions; abbreviations = [] }
        in
        let rec found = lazy (contents around)
        and ty = lazy (make (lazy (Result.get_ok (Lazy.force found)))) in
        let ty = Lazy.force ty in
        Hashtbl.replace known key ty;
        Result.map (fun _ -> ty) (Lazy.force found)
  in
  let rec visit ~instance around t =
    let within expression = visit ~instance around { t with expression } in
    let several types =
      all [] (List.map (fun expression () -> within expression) types)
    in
    match Types.get_desc t.expression with
    | Tvar _ | Tunivar _ ->
        Option.to_result ~none:"a type variable; add a type annotation"
          (List.assoc_opt (Types.get_id t.expression) instance)
    | Tpoly (body, []) -> within body
    | Ttuple _ -> (
        match Compat.tuple_type t.expression with
        | Some (Labeled _) | None -> Error (print t ^ " is a labeled tuple")
        | Some (Unlabeled components) ->
            let* types = several components in
            Ok (Ty.Tuple types))
    | Tconstr (Pextra_ty (parent, Pcstr_ty name), arguments, _) -> (
        let* arguments = several arguments in
        match Program.type_ t.scope parent with
        | Declared declared ->
            let constructors =
              match declared.declaration.type_kind with
              | Type_variant (constructors, _) -> constructors
              | _ -> []
            in
            Option.fold
              ~none:(Error ("no constructor named " ^ name))
              ~some:(fun (constructor : Types.constructor_declaration) ->
                match constructor.cd_args with
                | Cstr_record labels ->
                    inline_record around declared name labels arguments
                | Cstr_tuple _ -> Error (name ^ " has no inline record"))
              (List.find_opt
                 (fun (constructor : Types.constructor_declaration) ->
                   String.equal (Ident.name constructor.cd_id) name)
                 constructors)
        | Hidden { hidden_name = name; _ }
        | Predefined name
        | Collected { made = { label = name; _ }; _ } ->
            Error (name ^ " has no inline record")
        | Unknown_type reason -> Error reason)
    | Tconstr (Pextra_ty (path, Pext_ty), _, _) -> (
        let* { exception_name = name; inline } =
          Program.exception_ t.scope path
        in
        match inline with
        | None -> Error (name ^ " has no inline record")
        | Some (labels, scope) ->
            let key = "exception " ^ name in
            defined around ~family:key ~key ~name
              (fun around -> labels_of ~instance:[] around scope name labels)
              (fun fields ->
                Ty.Record { record_key = key; record_name = name; fields }))
    | Tconstr (path, arguments, _) ->
        let* arguments = several arguments in
        resolved around arguments (Program.type_ t.scope path)
    | Tarrow _ -> Error "a function used as data"
    | Tvariant description -> (
        let { tags; extent } = row_of t.expression description in
        let known id = List.assoc_opt id instance in
        let case (name, payload) () =
          let* payload = payload in
          let* payload = several payload in
          Ok (Ty.row_case name payload)
        in
        let listed () =
          let* cases = all [] (List.map case tags) in
          match cases with
          | [] -> Error (print t ^ " has no known values")
          | first :: rest -> Ok (Ty.Row (first, rest))
        in
        match extent with
        | Unusable reason -> Error reason
        | Exactly -> listed ()
        | At_most id | At_least id ->
            Option.fold ~none:listed ~some:(fun ty () -> Ok ty) (known id) ())
    | _ -> Error (print t ^ " is outside the supported subset")
  and resolved around arguments (target : Program.type_target) =
    match (target, arguments) with
    | Predefined "unit", [] -> Ok Ty.Unit
    | Predefined "bool", [] -> Ok Bool
    | Predefined "int", [] -> Ok Int
    | Predefined "string", [] -> Ok String
    | Predefined "float", [] -> Ok Float
    | Predefined "exn", [] -> Ok Exception
    | Predefined "option", [ ty ] -> Ok (Option ty)
    | Predefined "list", [ ty ] -> Ok (List ty)
    | Predefined "result", [ ok; error ] -> Ok (Result { ok; error })
    | Predefined name, _ -> Error (name ^ " is outside the supported subset")
    | Collected { made; shape; keys }, _ -> (
        let collection holds =
          Ok
            (Ty.Collection
               {
                 collection_key = made.application;
                 collection_name = made.label ^ ".t";
                 keys;
                 holds;
               })
        in
        match (shape, arguments) with
        | Sets, [] -> collection Elements
        | Maps, [ held ] -> collection (Bindings held)
        | (Sets | Maps), _ -> Error (made.label ^ ".t needs type arguments"))
    | Unknown_type reason, _ -> Error reason
    | Declared declared, _ -> declaration around declared arguments
    | Hidden { hidden_key; hidden_name; hidden_unit }, _ ->
        Ok
          (Opaque
             {
               opaque_key = applied hidden_key arguments;
               opaque_name = hidden_name;
               opaque_unit = hidden_unit;
             })
  and labels_of ~instance around scope owner labels =
    let field (label : Types.label_declaration) () =
      let field_name = Ident.name label.ld_id in
      match label.ld_mutable with
      | Mutable -> Error (Printf.sprintf "%s.%s is mutable" owner field_name)
      | Immutable ->
          visit ~instance around { scope; expression = label.ld_type }
          |> Result.map (fun ty -> (field_name, ty))
          |> Result.map_error (fun reason ->
              Printf.sprintf "field %s.%s: %s" owner field_name reason)
    in
    all [] (List.map field labels)
  and inline_record around (declared : Program.declared_type) constructor labels
      arguments =
    let used = variables labels in
    let name = declared.type_name ^ "." ^ constructor in
    let family = declared.type_key ^ "." ^ constructor in
    match (used, arguments) with
    | [], [] | [ _ ], [ _ ] ->
        let key = applied family arguments in
        defined around ~family ~key ~name
          (fun around ->
            labels_of
              ~instance:(List.combine used arguments)
              around declared.declared_in name labels)
          (fun fields ->
            Ty.Record { record_key = key; record_name = name; fields })
    | _ -> Error (name ^ " is an inline record with several type parameters")
  and declaration around (declared : Program.declared_type) arguments =
    let name = declared.type_name in
    let parameters = declared.declaration.type_params in
    let instance () =
      List.combine (List.map Types.get_id parameters) arguments
    in
    let inner around expression =
      visit ~instance:(instance ()) around
        { scope = declared.declared_in; expression }
    in
    let key = applied declared.type_key arguments in
    if List.compare_lengths parameters arguments <> 0 then
      Error (name ^ " needs type arguments; use an instance such as int " ^ name)
    else
      match (declared.declaration.type_kind, declared.declaration) with
      | Type_abstract _, { type_manifest = Some _; type_private = Private; _ }
        ->
          Error (name ^ " is a private abbreviation")
      | Type_abstract _, { type_manifest = Some manifest; _ } ->
          if List.mem declared.type_key around.abbreviations then
            Error (name ^ " is a recursive abbreviation")
          else
            inner
              {
                around with
                abbreviations = declared.type_key :: around.abbreviations;
              }
              manifest
      | Type_abstract _, { type_manifest = None; _ } ->
          Error (name ^ " is abstract and has no visible representation")
      | Type_record (labels, _), _ ->
          defined around ~family:declared.type_key ~key ~name
            (fun around ->
              labels_of ~instance:(instance ()) around declared.declared_in name
                labels)
            (fun fields ->
              Ty.Record { record_key = key; record_name = name; fields })
      | Type_variant ([], _), _ -> Error (name ^ " has no values")
      | Type_variant ((first :: rest as constructors), _), _ ->
          let case_name (constructor : Types.constructor_declaration) =
            Ident.name constructor.cd_id
          in
          let constant (constructor : Types.constructor_declaration) =
            match (constructor.cd_args, constructor.cd_res) with
            | Cstr_tuple [], None -> true
            | (Cstr_tuple _ | Cstr_record _), _ -> false
          in
          let case around (constructor : Types.constructor_declaration) () =
            let case_name = case_name constructor in
            let payload =
              match (constructor.cd_args, constructor.cd_res) with
              | _, Some _ -> Error "it has its own result type"
              | Cstr_tuple types, None ->
                  all [] (List.map (fun ty () -> inner around ty) types)
              | Cstr_record labels, None ->
                  let used =
                    let ids = variables labels in
                    List.filter (fun (id, _) -> List.mem id ids) (instance ())
                  in
                  Result.map
                    (fun record -> [ record ])
                    (inline_record around declared case_name labels
                       (List.map snd used))
            in
            payload
            |> Result.map (fun payload : Ty.case -> { case_name; payload })
            |> Result.map_error (fun reason ->
                Printf.sprintf "constructor %s.%s: %s" name case_name reason)
          in
          if List.for_all constant constructors then
            Ok
              (Ty.Variant
                 {
                   variant_key = key;
                   variant_name = name;
                   constructors = (case_name first, List.map case_name rest);
                 })
          else
            defined around ~family:declared.type_key ~key ~name
              (fun around ->
                let* first = case around first () in
                let* rest = all [] (List.map (case around) rest) in
                Ok (first, rest))
              (fun cases -> Ty.Sum { sum_key = key; sum_name = name; cases })
      | _ -> Error (name ^ " is an extensible or external type")
  in
  (visit, resolved)

let outermost = { definitions = []; abbreviations = [] }
let lower instance t = fst (lowering ()) ~instance outermost t
let target target = snd (lowering ()) outermost [] target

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
      | Declared _ | Hidden _ | Predefined _ | Collected _ | Unknown_type _ ->
          { arguments = []; result = t })
  | _ -> { arguments = []; result = t }

let instantiate ~scheme:schemes ~outer instance =
  let rec fit bound (scheme : Types.type_expr) (ty : Ty.t) =
    match (Types.get_desc scheme, ty) with
    | (Tvar _ | Tunivar _), _ ->
        let id = Types.get_id scheme in
        if List.mem_assoc id bound then bound else (id, ty) :: bound
    | Tconstr (path, parameters, _), _ -> (
        match (Program.type_ schemes.scope path, parameters, ty) with
        | Predefined "list", [ item ], List ty
        | Predefined "option", [ item ], Option ty ->
            fit bound item ty
        | Predefined "result", [ ok; error ], Result types ->
            fit (fit bound ok types.ok) error types.error
        | _ -> bound)
    | Ttuple _, Tuple types -> (
        match Compat.tuple_type scheme with
        | Some (Unlabeled parts) when List.compare_lengths parts types = 0 ->
            List.fold_left2 fit bound parts types
        | _ -> bound)
    | _ -> bound
  in
  let rec visit bound (scheme : Types.type_expr) (instance : Types.type_expr)
      from =
    let by_type () =
      Result.fold ~ok:(fit bound scheme)
        ~error:(fun _ -> bound)
        (lower outer { from with expression = instance })
    in
    match (Types.get_desc scheme, Types.get_desc instance) with
    | Tarrow (_, a, b, _), Tarrow (_, c, d, _) ->
        visit (visit bound a c from) b d from
    | Ttuple _, Ttuple _ -> (
        match (Compat.tuple_type scheme, Compat.tuple_type instance) with
        | Some (Unlabeled a), Some (Unlabeled b)
          when List.compare_lengths a b = 0 ->
            List.fold_left2 (fun bound a b -> visit bound a b from) bound a b
        | _ -> bound)
    | Tconstr (a, scheme, _), Tconstr (b, instance, _)
      when List.compare_lengths scheme instance = 0 -> (
        let inside () =
          List.fold_left2
            (fun bound a b -> visit bound a b from)
            bound scheme instance
        in
        match (Program.type_ schemes.scope a, Program.type_ from.scope b) with
        | Predefined a, Predefined b when String.equal a b -> inside ()
        | Collected a, Collected b
          when String.equal a.made.application b.made.application ->
            inside ()
        | Declared a, Declared b when String.equal a.type_key b.type_key ->
            inside ()
        | Hidden a, Hidden b when String.equal a.hidden_key b.hidden_key ->
            inside ()
        | _ -> by_type ())
    | Tpoly (scheme, []), _ -> visit bound scheme instance from
    | Tvariant described, target -> (
        let { tags; extent } = row_of scheme described in
        let bound =
          match (extent, lower outer { from with expression = instance }) with
          | (At_most id | At_least id), Ok (Row _ as ty)
            when not (List.mem_assoc id bound) ->
              (id, ty) :: bound
          | _ -> bound
        in
        match target with
        | Tvariant described ->
            let given = (row_of instance described).tags in
            List.fold_left
              (fun bound (name, payload) ->
                match (payload, List.assoc_opt name given) with
                | Ok [ scheme ], Some (Ok [ instance ]) ->
                    visit bound scheme instance from
                | _ -> bound)
              bound tags
        | _ -> bound)
    | _, Tpoly (instance, []) -> visit bound scheme instance from
    | _ -> by_type ()
  in
  visit [] schemes.expression instance.expression instance

let denotes ~(state : Ty.t) t =
  let extent =
    match Types.get_desc t.expression with
    | Tvariant description -> (row_of t.expression description).extent
    | _ -> Exactly
  in
  match (lower [] t, state, extent) with
  | Ok ty, _, _ when Ty.equal ty state -> Same
  | Ok (Row (first, rest)), Row (one, others), At_least _
    when List.for_all
           (fun case ->
             List.exists
               (fun other -> Ty.equal (Row (case, [])) (Row (other, [])))
               (one :: others))
           (first :: rest) ->
      Same
  | (Ok _ | Error _), _, _ -> Other

let compare_state ~state ~identity t =
  let same_identity () =
    match (state : Ty.t) with
    | Variant _ | Sum _ | Record _ -> true
    | Unit | Bool | Int | String | Float | Exception | Opaque _ | List _
    | Option _ | Result _ | Row _ | Tuple _ | Collection _ -> (
        match Types.get_desc t.expression with
        | Tconstr (path, _, _) ->
            Option.equal String.equal identity
              (Program.hidden_identity t.scope path)
        | _ -> Option.is_none identity)
  in
  match denotes ~state t with
  | Same when same_identity () -> Same
  | Same | Other -> Other

type carried =
  | Nothing
  | Product of t list
  | Maybe of t
  | Either of { ok : t; error : t }

let children t =
  let within expression = { t with expression } in
  match Types.get_desc t.expression with
  | Tarrow (_, a, b, _) -> [ within a; within b ]
  | Ttuple _ ->
      Option.fold ~none:[]
        ~some:(fun tuple -> List.map within (Compat.components tuple))
        (Compat.tuple_type t.expression)
  | Tconstr (_, types, _) -> List.map within types
  | Tvariant description ->
      List.concat_map
        (fun (_, payload) ->
          Result.fold ~ok:(List.map within) ~error:(fun _ -> []) payload)
        (row_of t.expression description).tags
  | Tpoly (body, _) -> [ within body ]
  | _ -> []

let rec state_occurrences ~state ~identity t =
  match compare_state ~state ~identity t with
  | Same -> [ t ]
  | Other -> List.concat_map (state_occurrences ~state ~identity) (children t)

let rec carried t =
  match Types.get_desc t.expression with
  | Ttuple _ -> Product (children t)
  | Tpoly (expression, []) -> carried { t with expression }
  | Tconstr (path, _, _) -> (
      match (Program.type_ t.scope path, children t) with
      | Predefined "option", [ present ] -> Maybe present
      | Predefined "result", [ ok; error ] -> Either { ok; error }
      | ( Declared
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
            },
          [] ) ->
          carried { scope; expression }
      | (Declared _ | Hidden _ | Predefined _ | Collected _ | Unknown_type _), _
        ->
          Nothing)
  | _ -> Nothing

let rec variables ~rows t =
  match (Types.get_desc t.expression, rows) with
  | (Tvar _ | Tunivar _), _ -> `Polymorphic
  | Tvariant description, `Exact
    when match (row_of t.expression description).extent with
         | At_least _ -> true
         | Exactly | At_most _ | Unusable _ -> false ->
      `Polymorphic
  | _ ->
      if
        List.exists
          (fun child -> variables ~rows child = `Polymorphic)
          (children t)
      then `Polymorphic
      else `Monomorphic
