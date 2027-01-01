open Ocaml_tla_core
module Locals = Map.Make (String)

type t = {
  mutable known : string Locals.t;
      (** Function ids, also of those being translated. *)
  mutable functions : Model.func list;
  mutable sites : Site.t list;
  mutable choices : Model.choice list;
      (** Of the function being translated, latest first. *)
  mutable names : string list;
  mutable binders : int;
  mutable caller : string option;  (** The function being translated. *)
  mutable calls : (string * string) list;
  mutable circles : (string * Site.t) list;
      (** Functions called before their translation is done. *)
}

type local = { binder : Expr.binder; holds : Ty.t }

type env = {
  scope : Program.scope;
  instance : Type_lowering.instance;
  locals : local Locals.t;
  closures : closure Locals.t;
  chain : string list;
  active : string list;  (** Keys of the definitions being translated. *)
}

and closure = {
  definition : Typedtree.expression;
  scheme : Types.type_expr;
  captured : env Lazy.t;
  meaning : meaning;
}
(** A function with a local name. *)

and meaning =
  | Expanded of argument list
      (** Where it is called, after the arguments it already has. *)
  | Recursive of { name : string; group : int }
      (** Becomes a function of the model that also takes what it captures. *)

(** An argument of a call: still OCaml, or translated already. *)
and argument =
  | Source of env * Typedtree.expression
      (** With the scope it is written in. *)
  | Lowered of Expr.t

type partial = {
  before : (Expr.pattern * Expr.t) list;  (** What it evaluates once. *)
  callee : Typedtree.expression;
  earlier : argument list;
}
(** A function with some of its arguments. *)

let create () =
  {
    known = Locals.empty;
    functions = [];
    sites = [];
    choices = [];
    names = [];
    binders = 0;
    caller = None;
    calls = [];
    circles = [];
  }

let functions t =
  let module Names = Set.Make (String) in
  let reached_from id =
    let rec visit seen id =
      List.fold_left
        (fun seen (caller, callee) ->
          if String.equal caller id && not (Names.mem callee seen) then
            visit (Names.add callee seen) callee
          else seen)
        seen t.calls
    in
    visit Names.empty id
  in
  let circles =
    List.rev_map (fun (id, site) -> (id, site, reached_from id)) t.circles
  in
  List.rev_map
    (fun (func : Model.func) ->
      let reached = lazy (reached_from func.id) in
      let cycle =
        List.find_map
          (fun (id, site, from_circle) ->
            if
              Names.mem func.id from_circle && Names.mem id (Lazy.force reached)
            then Some site
            else None)
          circles
      in
      { func with cycle })
    t.functions

let sites t = List.rev t.sites
let source_names t = List.rev t.names

let is_function scope (expression : Typedtree.expression) =
  match
    (Type_lowering.arrows { scope; expression = expression.exp_type }).arguments
  with
  | [] -> `Data
  | _ :: _ -> `Function

let rec callable (binding : Program.binding) =
  let scope = Program.inside binding.owner in
  let source = binding.definition.vb_expr in
  match (source.exp_desc, is_function scope source) with
  | Texp_ident (path, _, _), `Function -> (
      match Program.value scope path with
      | Binding binding -> callable binding
      | (Standard _ | Foreign _ | Unresolved _) as value -> value)
  | _ -> Binding binding

let rec flatten (expression : Typedtree.expression) =
  let special =
    List.filter
      (fun ((extra : Typedtree.exp_extra), _, _) ->
        match extra with
        | Texp_constraint _ -> false
        | Texp_coerce _ | Texp_poly _ | Texp_newtype _ -> true)
      expression.exp_extra
  in
  match (expression.exp_desc, special) with
  | Texp_function (params, Tfunction_body body), [] ->
      let inner, rest = flatten body in
      (params @ inner, rest)
  | Texp_function (params, (Tfunction_cases _ as cases)), [] ->
      (params, `Cases cases)
  | _ -> ([], `Expression expression)

let arity expression =
  let params, body = flatten expression in
  List.length params + match body with `Cases _ -> 1 | `Expression _ -> 0

let parameter_names (binding : Program.binding) =
  let params, body = flatten binding.definition.vb_expr in
  let name (param : Typedtree.function_param) =
    match param.fp_kind with
    | Tparam_pat pattern | Tparam_optional_default (pattern, _) ->
        Option.map Ident.name (Pattern_name.of_pattern pattern)
  in
  List.map name params
  @ match body with `Cases _ -> [ None ] | `Expression _ -> []

let rec refutable (pattern : Typedtree.pattern) =
  let all patterns =
    if List.exists (fun pattern -> refutable pattern = `Refutable) patterns then
      `Refutable
    else `Irrefutable
  in
  match pattern.pat_desc with
  | Tpat_any | Tpat_var _ -> `Irrefutable
  | Tpat_alias _ ->
      all (List.map fst (Option.to_list (Compat.alias_pattern pattern)))
  | Tpat_tuple _ ->
      Option.fold ~none:`Refutable
        ~some:(fun tuple -> all (Compat.components tuple))
        (Compat.tuple_pattern pattern)
  | Tpat_record (fields, _) -> all (List.map (fun (_, _, p) -> p) fields)
  | Tpat_construct _ | Tpat_or _ -> (
      let rec alternatives (pattern : Typedtree.pattern) =
        match pattern.pat_desc with
        | Tpat_or (first, second, _) -> alternatives first @ alternatives second
        | _ -> [ pattern ]
      in
      let covered (pattern : Typedtree.pattern) =
        match pattern.pat_desc with
        | Tpat_construct
            (_, { cstr_name; cstr_consts; cstr_nonconsts; _ }, patterns, _) -> (
            match all patterns with
            | `Irrefutable -> `One_of (cstr_name, cstr_consts + cstr_nonconsts)
            | `Refutable -> `Nothing)
        | Tpat_or _ -> `Nothing
        | _ -> (
            match refutable pattern with
            | `Irrefutable -> `Everything
            | `Refutable -> `Nothing)
      in
      let leaves = List.map covered (alternatives pattern) in
      let constructors =
        List.sort_uniq compare
          (List.filter_map
             (function
               | `One_of constructor -> Some constructor
               | `Everything | `Nothing -> None)
             leaves)
      in
      match constructors with
      | _ when List.mem `Everything leaves -> `Irrefutable
      | (_, count) :: _ when List.length constructors = count -> `Irrefutable
      | _ -> `Refutable)
  | _ -> `Refutable

let fail env location code message =
  Reject.fail ~location ~call_chain:(List.rev env.chain) code message

let lower_type env location expression =
  match Type_lowering.lower env.instance { scope = env.scope; expression } with
  | Ok ty -> ty
  | Error reason -> fail env location "unsupported_type" reason

let fresh t name : Expr.binder =
  t.binders <- t.binders + 1;
  { name; id = t.binders }

let choose t text extent span : Expr.t =
  let binder = fresh t "either" in
  t.choices <- { binder; text; extent; span } :: t.choices;
  { desc = Variable binder; ty = Bool; span }

let translated t id =
  List.find_opt (fun (f : Model.func) -> String.equal f.id id) t.functions

let choices t id =
  Option.fold ~none:[]
    ~some:(fun (f : Model.func) -> f.choices)
    (translated t id)

let invoke t id values =
  Option.iter
    (fun caller ->
      if not (List.mem (caller, id) t.calls) then
        t.calls <- (caller, id) :: t.calls)
    t.caller;
  Expr.Call
    ( id,
      values
      @ List.map
          (fun ({ text; extent; span; _ } : Model.choice) ->
            choose t text extent span)
          (choices t id) )

let choosing t work =
  let outer = t.choices in
  t.choices <- [];
  Fun.protect
    ~finally:(fun () -> t.choices <- outer)
    (fun () ->
      let result = work () in
      (result, List.rev t.choices))

let site t env kind location : Site.t =
  let label =
    match (kind : Site.kind) with
    | Assertion -> "assert"
    | Raise -> "raise"
    | Range -> "range"
    | Items -> "items"
    | Depth -> "depth"
  in
  let site : Site.t =
    {
      tag = Printf.sprintf "%s_%d" label (List.length t.sites + 1);
      kind;
      owner = List.hd env.chain;
      span = Reject.span location;
    }
  in
  t.sites <- site :: t.sites;
  site

let literal env location n =
  match Safe_int.of_int n with
  | Some n -> n
  | None ->
      fail env location "literal_out_of_range"
        (Printf.sprintf "%d is outside %d..%d" n Safe_int.minimum
           Safe_int.maximum)

let within_opaque (value : Program.value) (ty : Ty.t) =
  let of_unit name =
    match ty with
    | Opaque { opaque_unit; _ } when String.equal opaque_unit name -> `Hidden
    | _ -> `Visible
  in
  match value with
  | Binding { owner; _ } -> of_unit (Program.unit_of owner).name
  | Foreign { unit_name; _ } -> of_unit unit_name
  | Standard _ | Unresolved _ -> `Visible

let exception_name env location path =
  match Program.exception_ env.scope path with
  | Ok { exception_name; _ } -> exception_name
  | Error reason ->
      fail env location "unresolved_value" (Path.name path ^ ": " ^ reason)

let polymorphic_result env (source : Typedtree.expression) =
  Result.value ~default:Ty.Unit
    (Type_lowering.lower env.instance
       { scope = env.scope; expression = source.exp_type })

let rec pattern t env (source : Typedtree.pattern) : env * Expr.pattern =
  let unsupported what =
    fail env source.pat_loc "unsupported_pattern"
      (what ^ " patterns are not supported")
  in
  let several env patterns = List.fold_left_map (pattern t) env patterns in
  let tagged type_name name patterns =
    let env, arguments = several env patterns in
    (env, Expr.Tagged { type_name; name; arguments })
  in
  List.iter
    (fun ((extra : Typedtree.pat_extra), _, _) ->
      match extra with
      | Tpat_constraint _ | Tpat_open _ | Tpat_type _ -> ()
      | _ -> unsupported "module")
    source.pat_extra;
  let ty = lower_type env source.pat_loc source.pat_type in
  let name env id =
    let key = Ident.unique_name id in
    let binder =
      match Locals.find_opt key env.locals with
      | Some bound_by_the_other_side -> bound_by_the_other_side.binder
      | None -> fresh t (Ident.name id)
    in
    ( { env with locals = Locals.add key { binder; holds = ty } env.locals },
      binder )
  in
  match (Pattern_name.of_pattern source, source.pat_desc, ty) with
  | Some id, _, _ ->
      let env, binder = name env id in
      (env, Bind binder)
  | None, Tpat_any, _ -> (env, Wildcard)
  | None, Tpat_construct (_, _, [], None), Unit -> (env, Wildcard)
  | None, Tpat_construct (_, { cstr_name; _ }, [], None), Bool ->
      (env, Boolean (String.equal cstr_name "true"))
  | ( None,
      Tpat_construct (_, { cstr_name; _ }, [], None),
      Variant { variant_name; _ } ) ->
      (env, Nullary { type_name = variant_name; name = cstr_name })
  | ( None,
      Tpat_construct (_, { cstr_name; _ }, patterns, None),
      Sum { sum_name; _ } ) ->
      tagged sum_name cstr_name patterns
  | None, Tpat_construct (_, { cstr_name; _ }, patterns, None), Option _ ->
      tagged Ty.option_name cstr_name patterns
  | None, Tpat_construct (_, { cstr_name; _ }, patterns, None), Result _ ->
      tagged Ty.result_name cstr_name patterns
  | ( None,
      Tpat_construct
        (_, { cstr_tag = Cstr_extension (path, _); _ }, patterns, None),
      Exception ) ->
      tagged Ty.exception_name (exception_name env source.pat_loc path) patterns
  | None, Tpat_variant (tag, payload, _), Row _ ->
      tagged Ty.row_name (Ty.row_case tag []).case_name (Option.to_list payload)
  | None, Tpat_construct (_, _, [], None), List _ -> (env, Empty_list)
  | None, Tpat_construct (_, _, [ head; tail ], None), List _ ->
      let env, head = pattern t env head in
      let env, tail = pattern t env tail in
      (env, Cons (head, tail))
  | None, Tpat_constant (Const_string (text, _, _)), String -> (env, Text text)
  | None, Tpat_tuple _, _ ->
      let patterns =
        match Compat.tuple_pattern source with
        | Some (Unlabeled patterns) -> patterns
        | Some (Labeled _) | None -> unsupported "labeled tuple"
      in
      let env, patterns = several env patterns in
      (env, Components patterns)
  | None, Tpat_record _, Record record ->
      let fields = Option.value ~default:[] (Compat.record_pattern source) in
      let env, patterns = several env (List.map snd fields) in
      (env, Fields (record, List.combine (List.map fst fields) patterns))
  | None, Tpat_alias _, _ ->
      Option.fold
        ~none:(fun () -> unsupported "these")
        ~some:(fun (inner, id) () ->
          let env, inner = pattern t env inner in
          let env, binder = name env id in
          (env, Expr.Named (inner, binder)))
        (Compat.alias_pattern source)
        ()
  | None, Tpat_or (first, second, _), _ ->
      let env, first = pattern t env first in
      let env, second = pattern t env second in
      (env, Either (first, second))
  | None, Tpat_constant (Const_int n), Int ->
      (env, Integer (literal env source.pat_loc n))
  | _, _, Opaque { opaque_name; _ } ->
      unsupported ("the type " ^ opaque_name ^ " is opaque, so these")
  | _ -> unsupported "these"

let unseen location ty arguments : Expr.t =
  let build desc : Expr.t = { desc; ty; span = Reject.span location } in
  let value = build (Constant (Opaque (Ty.to_string ty))) in
  match arguments with
  | [] -> value
  | arguments ->
      build
        (Let
           ( List.map (fun argument -> (Expr.Wildcard, argument)) arguments,
             value ))

let rec lower t env (source : Typedtree.expression) : Expr.t =
  match Annotation.either source with
  | Decided -> translate t env source
  | Either { items } ->
      let bare =
        Untypeast.untype_expression
          { source with exp_attributes = []; exp_extra = [] }
      in
      let text =
        Format.asprintf "%t" (fun ppf ->
            Format.pp_set_geometry ppf ~max_indent:900 ~margin:1000;
            Pprintast.expression ppf bare)
      in
      choose t
        (String.concat " "
           (List.map String.trim (String.split_on_char '\n' text)))
        (Once { items })
        (Reject.span source.exp_loc)

and translate t env (source : Typedtree.expression) : Expr.t =
  let location = source.exp_loc in
  let unsupported what =
    fail env location "unsupported_expression" (what ^ " not supported")
  in
  List.iter
    (fun ((extra : Typedtree.exp_extra), _, _) ->
      match extra with
      | Texp_constraint _ -> ()
      | Texp_coerce _ when Program.opaque_declared env.scope = [] -> ()
      | Texp_coerce _ -> (
          let coerced =
            match source.exp_desc with
            | Texp_ident (_, _, { val_type; _ }) -> Some val_type
            | Texp_field (_, _, { lbl_arg; lbl_res; _ }) -> (
                match Types.get_desc lbl_res with
                | Tconstr (_, [], _) -> Some lbl_arg
                | _ -> None)
            | _ -> None
          in
          match Option.map (lower_type env location) coerced with
          | Some original
            when Ty.equal original (lower_type env location source.exp_type) ->
              ()
          | Some _ | None ->
              unsupported "type coercions next to opaque types are")
      | Texp_poly _ | Texp_newtype _ -> unsupported "explicit polymorphism is")
    source.exp_extra;
  let type_of (expression : Typedtree.expression) =
    match is_function env.scope expression with
    | `Data -> lower_type env expression.exp_loc expression.exp_type
    | `Function ->
        fail env expression.exp_loc "unsupported_expression"
          "functions as values and partial applications are not supported here"
  in
  let descend source = lower t env source in
  let build desc : Expr.t =
    { desc; ty = type_of source; span = Reject.span location }
  in
  let cases sources partial =
    (match (partial : Typedtree.partial) with
    | Total -> ()
    | Partial ->
        fail env location "partial_match" "this pattern match is not exhaustive");
    List.map (case t env) sources
  in
  match source.exp_desc with
  | Texp_constant (Const_int n) ->
      build (Constant (Int (literal env location n)))
  | Texp_constant (Const_string (text, _, _)) -> build (Constant (String text))
  | Texp_constant (Const_float _) ->
      build (Constant (Opaque (Ty.to_string Float)))
  | Texp_constant _ ->
      unsupported
        "only integer, float and string literals are supported; this one is"
  | Texp_ident (path, _, _) -> (
      let ty = type_of source in
      let local =
        match path with
        | Pident id -> Locals.find_opt (Ident.unique_name id) env.locals
        | _ -> None
      in
      match local with
      | Some { binder; _ } -> build (Variable binder)
      | None -> (
          match Program.value env.scope path with
          | value when within_opaque value ty = `Hidden ->
              build (Constant (Opaque (Ty.to_string ty)))
          | Binding binding ->
              let id =
                define t env location binding
                  {
                    Type_lowering.scope = env.scope;
                    expression = source.exp_type;
                  }
              in
              build (invoke t id [])
          | Standard _ when Ty.equal ty Float ->
              build (Constant (Opaque (Ty.to_string ty)))
          | Standard "Map.Make.empty" -> build (Constant (Map []))
          | Standard "Set.Make.empty" -> build (Constant (Set []))
          | Standard name -> unsupported ("Stdlib." ^ name ^ " is")
          | Foreign { reason; _ } | Unresolved reason ->
              fail env location "unresolved_value"
                (Path.name path ^ ": " ^ reason)))
  | Texp_let (Recursive, bindings, body) ->
      let group = (fresh t "group").id in
      let rec inner =
        lazy
          (List.fold_left
             (fun reached (binding : Typedtree.value_binding) ->
               match
                 ( Pattern_name.of_pattern binding.vb_pat,
                   flatten binding.vb_expr )
               with
               | None, _ | _, ([], `Expression _) ->
                   fail env binding.vb_loc "recursion"
                     "only functions written with their parameters can be \
                      recursive"
               | Some id, _ ->
                   let closure =
                     {
                       definition = binding.vb_expr;
                       scheme = binding.vb_pat.pat_type;
                       captured = inner;
                       meaning = Recursive { name = Ident.name id; group };
                     }
                   in
                   {
                     reached with
                     closures =
                       Locals.add (Ident.unique_name id) closure
                         reached.closures;
                   })
             env bindings)
      in
      lower t (Lazy.force inner) body
  | Texp_let (Nonrecursive, bindings, body) -> (
      let lower_binding inner (binding : Typedtree.value_binding) =
        match
          ( Pattern_name.of_pattern binding.vb_pat,
            is_function env.scope binding.vb_expr )
        with
        | Some id, `Function ->
            let { before; callee; earlier } =
              partial t env location binding.vb_expr
            in
            let closure =
              {
                definition = callee;
                scheme = binding.vb_pat.pat_type;
                captured = lazy env;
                meaning = Expanded earlier;
              }
            in
            ( {
                inner with
                closures =
                  Locals.add (Ident.unique_name id) closure inner.closures;
              },
              before )
        | _ ->
            ignore (type_of binding.vb_expr);
            (match refutable binding.vb_pat with
            | `Irrefutable -> ()
            | `Refutable ->
                fail env binding.vb_pat.pat_loc "partial_match"
                  "this let pattern can fail");
            let value = descend binding.vb_expr in
            let inner, pattern = pattern t inner binding.vb_pat in
            (inner, [ (pattern, value) ])
      in
      let inner, bindings = List.fold_left_map lower_binding env bindings in
      let body = lower t inner body in
      match List.concat bindings with
      | [] -> body
      | bindings -> build (Let (bindings, body)))
  | Texp_ifthenelse (condition, yes, no) ->
      let otherwise () : Expr.t =
        { desc = Constant Unit; ty = Unit; span = Reject.span location }
      in
      build
        (If
           ( descend condition,
             descend yes,
             Option.fold ~none:otherwise ~some:(fun no () -> descend no) no ()
           ))
  | Texp_match (scrutinee, sources, [], partial) -> (
      let value = descend scrutinee in
      let halves (source : Typedtree.computation Typedtree.case) =
        let values, exceptions = Typedtree.split_pattern source.c_lhs in
        let half c_lhs : Typedtree.value Typedtree.case =
          { source with c_lhs }
        in
        (Option.map half values, Option.map half exceptions)
      in
      let values, exceptions = List.split (List.map halves sources) in
      let values = cases (List.filter_map Fun.id values) partial in
      match List.filter_map Fun.id exceptions with
      | [] -> build (Match (value, values))
      | exceptions ->
          let ty = type_of source in
          let settled : Ty.t = Result { ok = value.ty; error = ty } in
          let make ty desc : Expr.t = { desc; ty; span = value.span } in
          let settle name (content : Expr.t) =
            make settled
              (Construct
                 { type_name = Ty.result_name; name; arguments = [ content ] })
          in
          let wanted name pattern : Expr.pattern =
            Tagged { type_name = Ty.result_name; name; arguments = [ pattern ] }
          in
          let handled =
            List.map
              (fun source ->
                let ({ body; _ } as handler : Expr.case) = case t env source in
                { handler with body = settle "Error" body })
              exceptions
          in
          let answer = fresh t "answer" in
          build
            (Match
               ( make settled (Try (settle "Ok" value, handled)),
                 List.map
                   (fun (case : Expr.case) ->
                     { case with pattern = wanted "Ok" case.pattern })
                   values
                 @ [
                     {
                       pattern = wanted "Error" (Bind answer);
                       guard = None;
                       body = make ty (Variable answer);
                     };
                   ] )))
  | Texp_match (_, _, _ :: _, _) | Texp_try (_, _, _ :: _) ->
      unsupported "effect handlers are"
  | Texp_try (body, handlers, []) ->
      build (Try (descend body, List.map (case t env) handlers))
  | Texp_tuple _ -> (
      match Compat.tuple_expression source with
      | Some (Unlabeled components) ->
          build (Tuple (List.map descend components))
      | Some (Labeled _) | None -> unsupported "labeled tuples are")
  | Texp_construct (_, { cstr_name = name; cstr_tag; _ }, arguments) -> (
      let construct type_name =
        build
          (Construct { type_name; name; arguments = List.map descend arguments })
      in
      match (type_of source, cstr_tag) with
      | Unit, _ -> build (Constant Unit)
      | Bool, _ -> build (Constant (Bool (String.equal name "true")))
      | Variant { variant_name; _ }, _ ->
          build (Constant (Constructor { type_name = variant_name; name }))
      | Sum { sum_name; _ }, _ -> construct sum_name
      | Option _, _ -> construct Ty.option_name
      | Result _, _ -> construct Ty.result_name
      | List _, _ -> (
          match List.map descend arguments with
          | [] -> build (Constant (List []))
          | [ head; { desc = Constant (List []); _ } ] -> build (List [ head ])
          | [ head; { desc = List tail; _ } ] -> build (List (head :: tail))
          | [ head; tail ] ->
              build (Append ({ tail with desc = List [ head ] }, tail))
          | _ -> unsupported "this constructor is")
      | Opaque { opaque_name; _ }, _ ->
          unsupported ("building the opaque " ^ opaque_name ^ " is")
      | Exception, Cstr_extension (path, _) ->
          build
            (Construct
               {
                 type_name = Ty.exception_name;
                 name = exception_name env location path;
                 arguments = List.map descend arguments;
               })
      | ( ( Int | String | Float | Exception | Record _ | Row _ | Tuple _
          | Collection _ ),
          _ ) ->
          unsupported "this constructor is")
  | Texp_variant (tag, payload) ->
      build
        (Construct
           {
             type_name = Ty.row_name;
             name = (Ty.row_case tag []).case_name;
             arguments = List.map descend (Option.to_list payload);
           })
  | Texp_record _ -> (
      let write (name, value) = (name, descend value) in
      match (Compat.record_expression source, type_of source) with
      | _, Opaque { opaque_name; _ } ->
          unsupported ("building the opaque " ^ opaque_name ^ " is")
      | Some (written, None), _ -> build (Record (List.map write written))
      | Some (written, Some base), _ ->
          let written = List.map write written in
          build (Update (descend base, written))
      | None, _ -> unsupported "this record is")
  | Texp_field _ -> (
      match Compat.field_expression source with
      | Some (record, name) -> (
          match descend record with
          | { ty = Opaque { opaque_name; _ }; _ } ->
              unsupported ("looking inside the opaque " ^ opaque_name ^ " is")
          | record -> build (Field (record, name)))
      | None -> unsupported "this field is")
  | Texp_sequence (first, second) ->
      let first = descend first in
      build (Let ([ (Wildcard, first) ], descend second))
  | Texp_assert (condition, _) -> (
      (match (Program.scope_unit env.scope).assertions with
      | Enabled -> ()
      | Disabled ->
          fail env location "assertions_disabled"
            "this unit was compiled with -noassert, so the assertion never runs");
      let failure ty : Expr.t =
        let make ty desc : Expr.t = { desc; ty; span = Reject.span location } in
        let start = location.loc_start in
        let number n = make Ty.Int (Constant (Int (literal env location n))) in
        let place =
          make
            (Tuple [ String; Int; Int ])
            (Tuple
               [
                 make Ty.String (Constant (String start.pos_fname));
                 number start.pos_lnum;
                 number (start.pos_cnum - start.pos_bol);
               ])
        in
        make ty
          (Raise
             ( site t env Assertion location,
               make Ty.Exception
                 (Construct
                    {
                      type_name = Ty.exception_name;
                      name = "Assert_failure";
                      arguments = [ place ];
                    }) ))
      in
      match condition.exp_desc with
      | Texp_construct (_, { cstr_name = "false"; _ }, []) ->
          failure (polymorphic_result env source)
      | _ ->
          let condition = descend condition in
          build
            (If (condition, build (Constant Unit), failure (type_of source))))
  | Texp_apply _ -> (
      match Compat.application source with
      | Some (callee, arguments) -> apply t env source callee arguments
      | None -> unsupported "this call is")
  | Texp_function _ -> unsupported "functions as values are"
  | Texp_setfield _ -> unsupported "mutation is"
  | Texp_array _ -> unsupported "arrays are"
  | Texp_while _ | Texp_for _ -> unsupported "loops are"
  | Texp_lazy _ -> unsupported "lazy values are"
  | Texp_pack _ -> unsupported "first-class modules are"
  | Texp_letop { let_; ands; param; body; partial } ->
      let operator (used : Typedtree.binding_op) =
        {
          source with
          exp_desc =
            Texp_ident
              ( used.bop_op_path,
                { used.bop_op_name with txt = Lident used.bop_op_name.txt },
                used.bop_op_val );
          exp_type = used.bop_op_type;
          exp_loc = used.bop_loc;
          exp_extra = [];
        }
      in
      let joined first (used : Typedtree.binding_op) =
        let { result; _ } : Type_lowering.arrows =
          Type_lowering.arrows
            { scope = env.scope; expression = used.bop_op_type }
        in
        Lowered
          (call t env used.bop_loc
             (lower_type env used.bop_loc result.expression)
             (operator used)
             [ first; Source (env, used.bop_exp) ])
      in
      let continuation =
        {
          source with
          exp_desc =
            Texp_function
              ( [],
                Tfunction_cases
                  {
                    cases = [ body ];
                    partial;
                    param;
                    loc = body.c_rhs.exp_loc;
                    exp_extra = None;
                    attributes = [];
                  } );
          exp_type =
            Btype.newgenty
              (Tarrow
                 ( Nolabel,
                   body.c_lhs.pat_type,
                   body.c_rhs.exp_type,
                   Types.commu_ok ));
          exp_extra = [];
        }
      in
      call t env location (type_of source) (operator let_)
        [
          List.fold_left joined (Source (env, let_.bop_exp)) ands;
          Source (env, continuation);
        ]
  | _ -> (
      match Compat.local_open source with
      | Some ({ open_expr = { mod_desc = Tmod_ident _; _ }; _ }, body) ->
          descend body
      | Some _ | None -> unsupported "this expression is")

and case : type k. t -> env -> k Typedtree.case -> Expr.case =
 fun t env source ->
  let rec value_pattern : type k.
      env -> k Typedtree.general_pattern -> env * Expr.pattern =
   fun env source ->
    match source.pat_desc with
    | Tpat_value value -> pattern t env (value :> Typedtree.pattern)
    | Tpat_exception inner -> pattern t env inner
    | Tpat_or (first, second, _) ->
        let env, first = value_pattern env first in
        let env, second = value_pattern env second in
        (env, Either (first, second))
    | Tpat_any -> pattern t env { source with pat_desc = Tpat_any }
    | Tpat_var _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_alias _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_constant _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_tuple _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_construct _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_variant _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_record _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_array _ as pat_desc -> pattern t env { source with pat_desc }
    | Tpat_lazy _ as pat_desc -> pattern t env { source with pat_desc }
  in
  let inner, pattern = value_pattern env source.c_lhs in
  {
    pattern;
    guard = Option.map (lower t inner) source.c_guard;
    body = lower t inner source.c_rhs;
  }

and apply t env source callee arguments =
  let location = source.exp_loc in
  let arguments =
    List.map
      (fun ((label : Asttypes.arg_label), argument) ->
        match (label, argument) with
        | (Nolabel | Labelled _), Some argument -> Source (env, argument)
        | (Nolabel | Labelled _), None ->
            fail env location "unsupported_call"
              "partial application is not supported here"
        | Optional _, _ ->
            fail env location "unsupported_call"
              "optional arguments are not supported")
      arguments
  in
  let raises =
    match callee.exp_desc with
    | Texp_ident (path, _, _) -> (
        match Program.value env.scope path with
        | Standard ("raise" | "raise_notrace" | "failwith" | "invalid_arg") ->
            `Always
        | Standard _ | Binding _ | Foreign _ | Unresolved _ -> `Maybe)
    | _ -> `Maybe
  in
  let ty =
    match raises with
    | `Always -> polymorphic_result env source
    | `Maybe -> lower_type env location source.exp_type
  in
  call t env location ty callee arguments

and call t env location ty (callee : Typedtree.expression) arguments : Expr.t =
  let unsupported message = fail env location "unsupported_call" message in
  let value = function
    | Lowered value -> value
    | Source (written_in, source) -> lower t written_in source
  in
  let kind = function
    | Lowered _ -> `Data
    | Source (written_in, source) -> is_function written_in.scope source
  in
  let expand captured (definition : Typedtree.expression) arguments =
    let params, body = flatten definition in
    let expected = arity definition in
    let too_many =
      match body with
      | `Cases _ -> List.length arguments > expected
      | `Expression _ -> expected = 0
    in
    if too_many || List.length arguments < expected then
      unsupported
        (Printf.sprintf "this function needs exactly %d arguments here" expected);
    let bind inner ((param : Typedtree.function_param), argument) =
      match (param.fp_kind, param.fp_arg_label, param.fp_partial) with
      | _, _, Partial ->
          fail env param.fp_loc "partial_match"
            "this parameter pattern can fail"
      | Tparam_pat source, (Nolabel | Labelled _), Total -> (
          match (argument, kind argument) with
          | Source (written_in, given), `Function ->
              let { before; callee; earlier } =
                match given.exp_desc with
                | Texp_function _ | Texp_ident _ | Texp_apply _ ->
                    partial t written_in location given
                | _ ->
                    unsupported
                      "a computed function cannot be passed to this function; \
                       write fun ... -> ... here"
              in
              let closure =
                {
                  definition = callee;
                  scheme = given.exp_type;
                  captured = lazy written_in;
                  meaning = Expanded earlier;
                }
              in
              let named id =
                {
                  inner with
                  closures =
                    Locals.add (Ident.unique_name id) closure inner.closures;
                }
              in
              ( Option.fold ~none:inner ~some:named
                  (Pattern_name.of_pattern source),
                before )
          | (Source _ | Lowered _), _ ->
              let argument = value argument in
              let inner, pattern = pattern t inner source in
              (inner, [ (pattern, argument) ]))
      | _ ->
          fail env param.fp_loc "unsupported_parameter"
            "optional parameters are not supported"
    in
    let given, rest =
      let count = List.length params in
      ( List.filteri (fun i _ -> i < count) arguments,
        List.filteri (fun i _ -> i >= count) arguments )
    in
    let inner, bindings =
      List.fold_left_map bind captured (List.combine params given)
    in
    let body : Expr.t =
      match body with
      | `Expression body | `Cases (Typedtree.Tfunction_body body) -> (
          let evaluated argument =
            match kind argument with
            | `Function -> argument
            | `Data -> Lowered (value argument)
          in
          match List.map evaluated rest with
          | [] -> lower t inner body
          | rest -> call t inner location ty body rest)
      | `Cases (Tfunction_cases { cases; partial; loc; _ }) ->
          (match partial with
          | Total -> ()
          | Partial ->
              fail inner loc "partial_match"
                "this pattern match is not exhaustive");
          let scrutinee = value (List.hd rest) in
          let cases = List.map (case t inner) cases in
          { desc = Match (scrutinee, cases); ty; span = Reject.span loc }
    in
    match List.concat bindings with
    | [] -> body
    | bindings -> { body with desc = Let (bindings, body) }
  in
  let exactly name definition =
    let expected = arity definition in
    if List.compare_length_with arguments expected <> 0 then
      unsupported
        (Printf.sprintf "%s needs exactly %d arguments here" name expected)
  in
  match (callee.exp_desc, callee.exp_extra) with
  | Texp_function _, [] -> expand env callee arguments
  | Texp_apply _, [] -> (
      match Compat.application callee with
      | Some (callee, earlier) ->
          let earlier =
            List.map
              (function
                | (Asttypes.Nolabel | Labelled _), Some argument ->
                    Source (env, argument)
                | _ -> unsupported "this partial application is not supported")
              earlier
          in
          call t env location ty callee (earlier @ arguments)
      | None -> unsupported "this call is not supported")
  | Texp_ident (path, _, _), [] -> (
      let closure =
        match path with
        | Pident id -> Locals.find_opt (Ident.unique_name id) env.closures
        | _ -> None
      in
      let target () =
        match path with
        | Pident id when Locals.mem (Ident.unique_name id) env.locals ->
            unsupported "calls to function parameters are not supported"
        | _ -> (
            match Program.value env.scope path with
            | Binding binding -> callable binding
            | (Standard _ | Foreign _ | Unresolved _) as value -> value)
      in
      match closure with
      | Some ({ definition; scheme; captured; meaning } as closure) -> (
          let captured = Lazy.force captured in
          let instance =
            Type_lowering.instantiate ~outer:env.instance
              ~scheme:
                { Type_lowering.scope = captured.scope; expression = scheme }
              { scope = env.scope; expression = callee.exp_type }
          in
          let captured =
            { captured with instance = instance @ captured.instance }
          in
          match (meaning, definition.exp_desc, definition.exp_extra) with
          | Recursive { name; group }, _, _ ->
              if List.exists (fun given -> kind given = `Function) arguments
              then
                fail env location "recursion"
                  (name ^ " is recursive and takes a function");
              exactly name definition;
              let label = List.hd captured.chain ^ "." ^ name in
              let definition_key = Printf.sprintf "%d:%s" group name in
              let inner =
                activate
                  { captured with chain = env.chain; active = env.active }
                  ~label ~definition_key instance
              in
              let kept = captured_by closure in
              let id =
                record t inner location ~label
                  ~span:(Reject.span definition.exp_loc) (fun () ->
                    let params, body = signature t inner definition in
                    (List.map (fun { binder; _ } -> binder) kept @ params, body))
              in
              let keep { binder; holds } : Expr.t =
                {
                  desc = Variable binder;
                  ty = holds;
                  span = Reject.span location;
                }
              in
              {
                desc =
                  invoke t id (List.map keep kept @ List.map value arguments);
                ty;
                span = Reject.span location;
              }
          | Expanded earlier, Texp_ident _, [] ->
              call t captured location ty definition (earlier @ arguments)
          | Expanded earlier, _, _ ->
              expand captured definition (earlier @ arguments))
      | None -> (
          match target () with
          | Standard name -> standard t env location ty name arguments
          | found when within_opaque found ty = `Hidden ->
              unseen location ty (List.map value arguments)
          | Foreign { reason; _ } | Unresolved reason ->
              unsupported (Path.name path ^ ": " ^ reason)
          | Binding binding
            when List.exists
                   (fun argument -> kind argument = `Function)
                   arguments ->
              let inner =
                enter env binding
                  {
                    Type_lowering.scope = env.scope;
                    expression = callee.exp_type;
                  }
              in
              if List.mem (List.hd inner.active) env.active then
                Reject.fail ~location ~call_chain:(List.rev inner.chain)
                  "recursion"
                  (binding.qualified ^ " is recursive and takes a function");
              t.names <- binding.qualified :: t.names;
              expand inner binding.definition.vb_expr arguments
          | Binding binding ->
              let id =
                define t env location binding
                  {
                    Type_lowering.scope = env.scope;
                    expression = callee.exp_type;
                  }
              in
              exactly binding.qualified binding.definition.vb_expr;
              {
                desc = invoke t id (List.map value arguments);
                ty;
                span = Reject.span location;
              }))
  | _ -> unsupported "only direct calls to named functions are supported"

and partial t env location (source : Typedtree.expression) =
  match (Compat.application source, source.exp_extra) with
  | Some (callee, earlier), [] ->
      let once (label, argument) =
        match ((label : Asttypes.arg_label), argument) with
        | (Nolabel | Labelled _), Some source -> (
            match is_function env.scope source with
            | `Function -> (None, Source (env, source))
            | `Data ->
                let value = lower t env source in
                let binder = fresh t "given" in
                ( Some (Expr.Bind binder, value),
                  Lowered { value with desc = Variable binder } ))
        | _ ->
            fail env location "unsupported_call"
              "this partial application is not supported"
      in
      let before, earlier = List.split (List.map once earlier) in
      { before = List.filter_map Fun.id before; callee; earlier }
  | _ -> { before = []; callee = source; earlier = [] }

and standard t env location ty name arguments : Expr.t =
  let unsupported message = fail env location "unsupported_call" message in
  let make ty desc : Expr.t = { desc; ty; span = Reject.span location } in
  let build desc = make ty desc in
  let value = function
    | Lowered value -> value
    | Source (written_in, source) -> lower t written_in source
  in
  let several arguments body =
    let bindings, values =
      List.split
        (List.map
           (fun argument ->
             let value = value argument in
             match value.Expr.desc with
             | Constant _ | Variable _ -> (None, value)
             | _ ->
                 let binder = fresh t "given" in
                 ( Some (Expr.Bind binder, value),
                   { value with desc = Variable binder } ))
           arguments)
    in
    let body : Expr.t = body values in
    match List.filter_map Fun.id bindings with
    | [] -> body
    | bindings -> { body with desc = Let (bindings, body) }
  in
  let using ty argument body =
    match argument with
    | Lowered _ -> unsupported "this function argument is not supported"
    | Source (env, source) -> (
        let { before; callee; earlier } = partial t env location source in
        let given values =
          call t env location ty callee
            (earlier @ List.map (fun value -> Lowered value) values)
        in
        let body : Expr.t = body given in
        match before with
        | [] -> body
        | before -> { body with desc = Let (before, body) })
  in
  let result_of argument =
    match argument with
    | Lowered _ -> unsupported "this function argument is not supported"
    | Source (env, source) -> (
        let arrows =
          Type_lowering.arrows
            { scope = env.scope; expression = source.exp_type }
        in
        match Type_lowering.lower env.instance arrows.result with
        | Ok ty -> ty
        | Error reason -> fail env location "unsupported_type" reason)
  in
  let again name arguments = standard t env location ty name arguments in
  let element (list : Expr.t) =
    match list.ty with
    | List ty -> ty
    | _ -> unsupported "this list is not supported"
  in
  let content (option : Expr.t) =
    match option.ty with
    | Option ty -> ty
    | _ -> unsupported "this option is not supported"
  in
  let variable (binder : Expr.binder) ty = make ty (Variable binder) in
  let truth holds = make Ty.Bool (Constant (Bool holds)) in
  let none ty =
    make ty
      (Construct { type_name = Ty.option_name; name = "None"; arguments = [] })
  in
  let some value =
    make (Ty.Option value.Expr.ty)
      (Construct
         { type_name = Ty.option_name; name = "Some"; arguments = [ value ] })
  in
  let on_option (option : Expr.t) ~none ~some =
    let binder = fresh t "content" in
    let pattern name arguments =
      Expr.Tagged { type_name = Ty.option_name; name; arguments }
    in
    let some : Expr.t = some (variable binder (content option)) in
    make some.ty
      (Match
         ( option,
           [
             { pattern = pattern "None" []; guard = None; body = none };
             {
               pattern = pattern "Some" [ Bind binder ];
               guard = None;
               body = some;
             };
           ] ))
  in
  let on_result (result : Expr.t) ~ok ~error =
    match result.ty with
    | Result types ->
        let case name ty body : Expr.case =
          let binder = fresh t "content" in
          {
            pattern =
              Tagged
                {
                  type_name = Ty.result_name;
                  name;
                  arguments = [ Bind binder ];
                };
            guard = None;
            body = body (variable binder ty);
          }
        in
        let ok = case "Ok" types.ok ok in
        let error = case "Error" types.error error in
        make ok.body.ty (Match (result, [ ok; error ]))
    | _ -> unsupported "this result is not supported"
  in
  let outcome name content =
    build
      (Construct { type_name = Ty.result_name; name; arguments = [ content ] })
  in
  let fold ?(counted = `From_start) list initial step =
    let accumulator = fresh t "reached" and item = fresh t "item" in
    let ty = initial.Expr.ty in
    let step, chosen =
      choosing t (fun () ->
          step (variable accumulator ty) (variable item (element list)))
    in
    let per_item items =
      let decisions = Ty.Tuple (List.map (fun _ -> Ty.Bool) chosen) in
      let row index =
        let extent : Model.extent =
          match counted with
          | `From_start -> Item (index + 1)
          | `From_end -> Item_from_end (index + 1)
        in
        make decisions
          (Tuple
             (List.map
                (fun ({ text; span; _ } : Model.choice) ->
                  choose t text extent span)
                chosen))
      in
      let ahead = Ty.List decisions in
      let both = Ty.Tuple [ ahead; ty ] in
      let left = fresh t "left" and later = fresh t "later" in
      let paired = fresh t "paired" and result = fresh t "result" in
      let next =
        make both
          (Match
             ( variable left ahead,
               [
                 {
                   pattern =
                     Cons
                       ( Components
                           (List.map
                              (fun ({ binder; _ } : Model.choice) ->
                                Expr.Bind binder)
                              chosen),
                         Bind later );
                   guard = None;
                   body = make both (Tuple [ variable later ahead; step ]);
                 };
                 {
                   pattern = Wildcard;
                   guard = None;
                   body = make both (Fail (site t env Items location));
                 };
               ] ))
      in
      let folded =
        make both
          (Fold
             {
               list;
               initial =
                 make both
                   (Tuple [ make ahead (List (List.init items row)); initial ]);
               accumulator = paired;
               item;
               step =
                 make both
                   (Let
                      ( [
                          ( Components [ Bind left; Bind accumulator ],
                            variable paired both );
                        ],
                        next ));
             })
      in
      make ty
        (Let
           ( [ (Components [ Wildcard; Bind result ], folded) ],
             variable result ty ))
    in
    let widest items (choice : Model.choice) =
      match choice.extent with
      | Once choice -> max items choice.items
      | Item _ | Item_from_end _ ->
          unsupported
            "[@tla.either] is not supported in a list function inside another \
             list function"
    in
    match chosen with
    | [] -> make ty (Fold { list; initial; accumulator; item; step })
    | chosen -> per_item (List.fold_left widest 1 chosen)
  in
  let branch condition (yes : Expr.t) no =
    make yes.ty (If (condition, yes, no))
  in
  let append a b = make a.Expr.ty (Append (a, b)) in
  let empty ty = make ty (Constant (List [])) in
  let single (item : Expr.t) = make (Ty.List item.ty) (List [ item ]) in
  let pair (item : Expr.t) body =
    match item.ty with
    | Tuple [ a; b ] ->
        let first = fresh t "key" and second = fresh t "value" in
        let body : Expr.t = body (variable first a) (variable second b) in
        make body.ty
          (Let ([ (Components [ Bind first; Bind second ], item) ], body))
    | _ -> unsupported "this list is not supported"
  in
  let reversed list =
    fold list (empty list.Expr.ty) (fun reached item ->
        append (single item) reached)
  in
  let any holds list =
    fold list (truth false) (fun reached item ->
        make Ty.Bool (Or (reached, holds item)))
  in
  let search ty list found =
    fold list (none ty) (fun reached item ->
        on_option reached ~none:(found item) ~some:(fun _ -> reached))
  in
  let first list found = search ty list found in
  let compare comparison a b =
    let bare (side : Expr.t) =
      match side.desc with
      | Constant (List []) | Construct { arguments = []; _ } -> true
      | _ -> false
    in
    let refuse part explain =
      if not (List.exists bare [ a; b ]) then
        Option.iter
          (fun name ->
            unsupported
              (Printf.sprintf "this compares values containing type %s%s" name
                 explain))
          (part a.Expr.ty)
    in
    refuse Ty.hidden_part
      ", which the model does not know; add (...) [@tla.either] to try both \
       answers";
    refuse Ty.collection_part
      "; = depends on how a map or set was built, so compare its bindings or \
       elements";
    match ((comparison : Expr.comparison), a.Expr.ty) with
    | (Equal | Different), _ | _, (Ty.Int | String) ->
        build (Compare (comparison, a, b))
    | (Less | Less_equal | Greater | Greater_equal), _ ->
        unsupported "ordering is supported on int and string only"
  in
  let equal a b = { (compare Expr.Equal a b) with ty = Bool } in
  let extremum comparison a b =
    several [ a; b ] (function
      | [ { ty = Float; _ }; _ ] -> unseen location Ty.Float []
      | [ ({ ty = Int | String; _ } as a); b ] ->
          branch { (compare comparison a b) with ty = Bool } a b
      | _ -> unsupported "ordering is supported on int and string only")
  in
  let both a b body =
    let a = value a in
    let b = value b in
    body a b
  in
  let holds comparison a b = { (compare comparison a b) with ty = Bool } in
  let integer n = make Ty.Int (Constant (Int (literal env location n))) in
  let ordered a b =
    branch (holds Less a b) (integer (-1))
      (branch (equal a b) (integer 0) (integer 1))
  in
  let unit = make Ty.Unit (Constant Unit) in
  let negate condition = make Ty.Bool (Not condition) in
  let conjunction a b = make Ty.Bool (And (a, b)) in
  let kept keep list =
    fold list (empty list.Expr.ty) (fun reached item ->
        branch (keep item) (append reached (single item)) reached)
  in
  let numbered list initial step =
    let ticks = Ty.List Unit in
    pair
      (fold list
         (make
            (Ty.Tuple [ ticks; initial.Expr.ty ])
            (Tuple [ empty ticks; initial ]))
         (fun reached item ->
           pair reached (fun seen reached ->
               let next : Expr.t =
                 step (make Ty.Int (Length seen)) reached item
               in
               make
                 (Ty.Tuple [ ticks; next.ty ])
                 (Tuple [ append seen (single unit); next ]))))
      (fun _ reached -> reached)
  in
  let split keep list =
    let halves yes no = make ty (Tuple [ yes; no ]) in
    fold list
      (halves (empty list.Expr.ty) (empty list.ty))
      (fun reached item ->
        pair reached (fun yes no ->
            branch (keep item)
              (halves (append yes (single item)) no)
              (halves yes (append no (single item)))))
  in
  let sorted ~same by list =
    let insert reached item =
      let state = Ty.Tuple [ Bool; list.Expr.ty ] in
      let place placed kept = make state (Tuple [ placed; kept ]) in
      pair
        (fold reached
           (place (truth false) (empty list.ty))
           (fun state other ->
             pair state (fun placed kept ->
                 branch
                   (conjunction (negate placed)
                      (holds Greater (by [ other; item ]) (integer 0)))
                   (place (truth true)
                      (append (append kept (single item)) (single other)))
                   (place placed (append kept (single other))))))
        (fun placed kept -> branch placed kept (append kept (single item)))
    in
    fold list (empty list.ty) (fun reached item ->
        match same with
        | `Keep -> insert reached item
        | `Drop ->
            branch
              (any
                 (fun other -> equal (by [ other; item ]) (integer 0))
                 reached)
              reached (insert reached item))
  in
  let contents (collection : Expr.t) =
    match collection.ty with
    | Collection held -> make (Ty.List (Ty.item held)) (Items collection)
    | _ -> unsupported "this map or set is not supported"
  in
  let collect ty list = make ty (Collect list) in
  let key (item : Expr.t) =
    match item.ty with Tuple _ -> pair item (fun key _ -> key) | _ -> item
  in
  let where test collection =
    collect collection.Expr.ty (kept test (contents collection))
  in
  let without wanted collection =
    where (fun item -> negate (equal wanted (key item))) collection
  in
  let insert item collection =
    let beside comparison =
      kept
        (fun other -> holds comparison (key other) (key item))
        (contents collection)
    in
    collect collection.Expr.ty
      (append (append (beside Less) (single item)) (beside Greater))
  in
  let has wanted collection =
    any (fun item -> equal wanted (key item)) (contents collection)
  in
  let lookup wanted collection =
    let held =
      match collection.Expr.ty with
      | Collection { holds = Bindings held; _ } -> held
      | _ -> unsupported "this map is not supported"
    in
    search (Ty.Option held) (contents collection) (fun item ->
        pair item (fun key found ->
            branch (equal wanted key) (some found) (none (Ty.Option held))))
  in
  let binding key held =
    make (Ty.Tuple [ key.Expr.ty; held.Expr.ty ]) (Tuple [ key; held ])
  in
  let nothing ty =
    make ty
      (Constant
         (match ty with
         | Ty.Collection { holds = Bindings _; _ } -> Map []
         | _ -> Set []))
  in
  let gather ty list item =
    fold list (nothing ty) (fun reached given ->
        several
          [ Lowered (item given) ]
          (function
            | [ item ] -> insert item reached
            | _ -> unsupported "this call is not supported"))
  in
  let rebuilt collection item =
    collect ty
      (fold (contents collection)
         (empty
            (match ty with
            | Ty.Collection held -> Ty.List (Ty.item held)
            | _ -> unsupported "this map is not supported"))
         item)
  in
  let every test list =
    fold list (truth true) (fun reached item -> conjunction reached (test item))
  in
  let text content = make Ty.String (Constant (String content)) in
  let raising ty name arguments =
    make ty
      (Raise
         ( site t env Raise location,
           make Ty.Exception
             (Construct { type_name = Ty.exception_name; name; arguments }) ))
  in
  let divided division a b =
    several [ a; b ] (function
      | [ a; b ] -> (
          let divide = build (Divide (division, a, b)) in
          match b.desc with
          | Constant (Int n) when n <> Safe_int.zero -> divide
          | _ ->
              branch
                (equal b (integer 0))
                (raising ty "Division_by_zero" [])
                divide)
      | _ -> unsupported "this call is not supported")
  in
  let or_raise option ~otherwise:(name, messages) =
    on_option option
      ~none:(raising (content option) name (List.map text messages))
      ~some:Fun.id
  in
  let found total ~otherwise =
    or_raise (standard t env location (Ty.Option ty) total arguments) ~otherwise
  in
  match (name, arguments) with
  | ("+" | "Int.add"), [ a; b ] ->
      both a b (fun a b -> build (Add (site t env Range location, a, b)))
  | ("-" | "Int.sub"), [ a; b ] ->
      both a b (fun a b -> build (Subtract (site t env Range location, a, b)))
  | ("succ" | "Int.succ"), [ a ] -> again "+" [ a; Lowered (integer 1) ]
  | ("pred" | "Int.pred"), [ a ] -> again "-" [ a; Lowered (integer 1) ]
  | ("*" | "Int.mul"), [ a; b ] ->
      both a b (fun a b -> build (Multiply (site t env Range location, a, b)))
  | ("/" | "Int.div"), [ a; b ] -> divided Quotient a b
  | ("mod" | "Int.rem"), [ a; b ] -> divided Remainder a b
  | ("~-" | "Int.neg"), [ a ] -> build (Negate (value a))
  | ("not" | "Bool.not"), [ a ] -> build (Not (value a))
  | "&&", [ a; b ] -> both a b (fun a b -> build (And (a, b)))
  | "||", [ a; b ] -> both a b (fun a b -> build (Or (a, b)))
  | ("=" | "Int.equal" | "String.equal" | "Bool.equal"), [ a; b ] ->
      both a b (compare Equal)
  | "<>", [ a; b ] -> both a b (compare Different)
  | "<", [ a; b ] -> both a b (compare Less)
  | "<=", [ a; b ] -> both a b (compare Less_equal)
  | ">", [ a; b ] -> both a b (compare Greater)
  | ">=", [ a; b ] -> both a b (compare Greater_equal)
  | ("min" | "Int.min"), [ a; b ] -> extremum Less_equal a b
  | ("max" | "Int.max"), [ a; b ] -> extremum Greater_equal a b
  | "fst", [ a ] -> pair (value a) (fun first _ -> first)
  | "snd", [ a ] -> pair (value a) (fun _ second -> second)
  | "ignore", [ a ] ->
      build (Let ([ (Wildcard, value a) ], make Ty.Unit (Constant Unit)))
  | "|>", [ a; f ] | "@@", [ f; a ] ->
      several [ a ] (fun values -> using ty f (fun f -> f values))
  | ("@" | "List.append"), [ a; b ] -> both a b append
  | "List.length", [ list ] -> build (Length (value list))
  | "List.rev", [ list ] -> reversed (value list)
  | "List.cons", [ item; list ] ->
      both item list (fun item list -> append (single item) list)
  | ("String.compare" | "Int.compare" | "compare"), [ a; b ] ->
      several [ a; b ] (function
        | [ ({ ty = Int | String; _ } as a); b ] -> ordered a b
        | _ -> unsupported "compare is supported on int and string only")
  | "String.trim", [ a ] -> build (Spell (Trimmed, value a))
  | "String.lowercase_ascii", [ a ] -> build (Spell (Lowercase, value a))
  | "String.uppercase_ascii", [ a ] -> build (Spell (Uppercase, value a))
  | "String.capitalize_ascii", [ a ] -> build (Spell (Capitalized, value a))
  | "String.uncapitalize_ascii", [ a ] -> build (Spell (Uncapitalized, value a))
  | "List.find_map", [ f; list ] ->
      using ty f (fun f -> first (value list) (fun item -> f [ item ]))
  | "List.mapi", [ f; list ] ->
      using (result_of f) f (fun f ->
          numbered (value list) (empty ty) (fun index reached item ->
              append reached (single (f [ index; item ]))))
  | "List.filteri", [ f; list ] ->
      using Bool f (fun f ->
          let list = value list in
          numbered list (empty list.ty) (fun index reached item ->
              branch (f [ index; item ]) (append reached (single item)) reached))
  | ("List.concat" | "List.flatten"), [ lists ] ->
      fold (value lists) (empty ty) append
  | "List.rev_append", [ a; b ] -> both a b (fun a b -> append (reversed a) b)
  | "List.partition", [ f; list ] ->
      using Bool f (fun f ->
          several [ list ] (function
            | [ list ] -> split (fun item -> f [ item ]) list
            | _ -> unsupported "this call is not supported"))
  | "List.nth_opt", [ list; position ] ->
      several [ list; position ] (function
        | [ list; position ] ->
            let found =
              numbered list (none ty) (fun index reached item ->
                  branch (equal index position) (some item) reached)
            in
            branch
              (holds Less position (integer 0))
              (raising ty "Invalid_argument" [ text "List.nth" ])
              found
        | _ -> unsupported "this call is not supported")
  | "List.nth", _ -> found "List.nth_opt" ~otherwise:("Failure", [ "nth" ])
  | "List.find", _ -> found "List.find_opt" ~otherwise:("Not_found", [])
  | "List.assoc", _ -> found "List.assoc_opt" ~otherwise:("Not_found", [])
  | "Map.Make.find", _ -> found "Map.Make.find_opt" ~otherwise:("Not_found", [])
  | ("Map.Make.min_binding" | "Map.Make.max_binding"), _
  | ("Set.Make.min_elt" | "Set.Make.max_elt"), _ ->
      found (name ^ "_opt") ~otherwise:("Not_found", [])
  | "List.hd", [ list ] ->
      or_raise
        (search (Ty.Option ty) (value list) some)
        ~otherwise:("Failure", [ "hd" ])
  | "List.tl", [ list ] ->
      let rest = fresh t "rest" in
      build
        (Match
           ( value list,
             [
               {
                 pattern = Cons (Wildcard, Bind rest);
                 guard = None;
                 body = variable rest ty;
               };
               {
                 pattern = Wildcard;
                 guard = None;
                 body = raising ty "Failure" [ text "tl" ];
               };
             ] ))
  | "Option.get", [ option ] ->
      or_raise (value option)
        ~otherwise:("Invalid_argument", [ "option is None" ])
  | "Result.get_ok", [ result ] ->
      on_result (value result) ~ok:Fun.id ~error:(fun _ ->
          raising ty "Invalid_argument" [ text "result is Error _" ])
  | "Result.get_error", [ result ] ->
      on_result (value result)
        ~ok:(fun _ -> raising ty "Invalid_argument" [ text "result is Ok _" ])
        ~error:Fun.id
  | ("raise" | "raise_notrace"), [ raised ] ->
      build (Raise (site t env Raise location, value raised))
  | "failwith", [ message ] -> raising ty "Failure" [ value message ]
  | "invalid_arg", [ message ] ->
      raising ty "Invalid_argument" [ value message ]
  | "List.find_index", [ f; list ] ->
      using Bool f (fun f ->
          numbered (value list) (none ty) (fun index reached item ->
              on_option reached
                ~none:(branch (f [ item ]) (some index) (none ty))
                ~some:(fun _ -> reached)))
  | "List.iter", [ f; list ] ->
      using Unit f (fun f ->
          fold (value list) unit (fun reached item ->
              make Ty.Unit (Let ([ (Wildcard, reached) ], f [ item ]))))
  | ("List.sort" | "List.stable_sort" | "List.fast_sort"), [ f; list ] ->
      using Int f (fun f -> sorted ~same:`Keep f (value list))
  | "List.sort_uniq", [ f; list ] -> (
      match f with
      | Source ({ scope; _ }, { exp_desc = Texp_ident (path, _, _); _ })
        when match Program.value scope path with
             | Standard _ -> true
             | Binding _ | Foreign _ | Unresolved _ -> false ->
          using Int f (fun f -> sorted ~same:`Drop f (value list))
      | _ ->
          unsupported
            "List.sort_uniq needs a plain compare function here, since it does \
             not say which of two equal items it keeps")
  | "Map.Make.is_empty", [ map ] | "Set.Make.is_empty", [ map ] ->
      let items = contents (value map) in
      build (Compare (Equal, items, empty items.ty))
  | "Map.Make.cardinal", [ map ] | "Set.Make.cardinal", [ map ] ->
      build (Length (contents (value map)))
  | ("Map.Make.bindings" | "Map.Make.to_list"), [ map ]
  | ("Set.Make.elements" | "Set.Make.to_list"), [ map ] ->
      contents (value map)
  | "Map.Make.singleton", [ key; held ] ->
      both key held (fun key held -> collect ty (single (binding key held)))
  | "Set.Make.singleton", [ item ] -> collect ty (single (value item))
  | "Map.Make.of_list", [ list ] | "Set.Make.of_list", [ list ] ->
      gather ty (value list) Fun.id
  | "Map.Make.add", [ key; held; map ] ->
      several [ key; held; map ] (function
        | [ key; held; map ] -> insert (binding key held) map
        | _ -> unsupported "this call is not supported")
  | "Set.Make.add", [ item; set ] ->
      several [ item; set ] (function
        | [ item; set ] -> insert item set
        | _ -> unsupported "this call is not supported")
  | "Map.Make.remove", [ key; map ] | "Set.Make.remove", [ key; map ] ->
      several [ key; map ] (function
        | [ key; map ] -> without key map
        | _ -> unsupported "this call is not supported")
  | "Map.Make.mem", [ key; map ] | "Set.Make.mem", [ key; map ] ->
      several [ key; map ] (function
        | [ key; map ] -> has key map
        | _ -> unsupported "this call is not supported")
  | "Map.Make.find_opt", [ key; map ] ->
      several [ key; map ] (function
        | [ key; map ] -> lookup key map
        | _ -> unsupported "this call is not supported")
  | "Map.Make.update", [ key; f; map ] ->
      using (result_of f) f (fun f ->
          several [ key; map ] (function
            | [ key; map ] ->
                on_option
                  (f [ lookup key map ])
                  ~none:(without key map)
                  ~some:(fun held -> insert (binding key held) map)
            | _ -> unsupported "this call is not supported"))
  | "Map.Make.map", [ f; map ] ->
      using (result_of f) f (fun f ->
          rebuilt (value map) (fun reached item ->
              pair item (fun key held ->
                  append reached (single (binding key (f [ held ]))))))
  | "Map.Make.mapi", [ f; map ] ->
      using (result_of f) f (fun f ->
          rebuilt (value map) (fun reached item ->
              pair item (fun key held ->
                  append reached (single (binding key (f [ key; held ]))))))
  | "Map.Make.filter_map", [ f; map ] ->
      using (result_of f) f (fun f ->
          rebuilt (value map) (fun reached item ->
              pair item (fun key held ->
                  on_option
                    (f [ key; held ])
                    ~none:reached
                    ~some:(fun held ->
                      append reached (single (binding key held))))))
  | "Map.Make.filter", [ f; map ] ->
      using Bool f (fun f ->
          where
            (fun item -> pair item (fun key held -> f [ key; held ]))
            (value map))
  | "Set.Make.filter", [ f; set ] ->
      using Bool f (fun f -> where (fun item -> f [ item ]) (value set))
  | "Set.Make.map", [ f; set ] ->
      using (result_of f) f (fun f ->
          gather ty (contents (value set)) (fun item -> f [ item ]))
  | "Map.Make.exists", [ f; map ] ->
      using Bool f (fun f ->
          any
            (fun item -> pair item (fun key held -> f [ key; held ]))
            (contents (value map)))
  | "Set.Make.exists", [ f; set ] ->
      using Bool f (fun f ->
          any (fun item -> f [ item ]) (contents (value set)))
  | "Map.Make.for_all", [ f; map ] ->
      using Bool f (fun f ->
          every
            (fun item -> pair item (fun key held -> f [ key; held ]))
            (contents (value map)))
  | "Set.Make.for_all", [ f; set ] ->
      using Bool f (fun f ->
          every (fun item -> f [ item ]) (contents (value set)))
  | "Map.Make.fold", [ f; map; initial ] ->
      using ty f (fun f ->
          both map initial (fun map initial ->
              fold (contents map) initial (fun reached item ->
                  pair item (fun key held -> f [ key; held; reached ]))))
  | "Set.Make.fold", [ f; set; initial ] ->
      using ty f (fun f ->
          both set initial (fun set initial ->
              fold (contents set) initial (fun reached item ->
                  f [ item; reached ])))
  | "Map.Make.min_binding_opt", [ map ] | "Set.Make.min_elt_opt", [ map ] ->
      first (contents (value map)) some
  | "Map.Make.max_binding_opt", [ map ] | "Set.Make.max_elt_opt", [ map ] ->
      fold (contents (value map)) (none ty) (fun _ item -> some item)
  | "Map.Make.union", [ f; a; b ] ->
      using (result_of f) f (fun f ->
          both a b (fun a b ->
              fold (contents b) a (fun reached item ->
                  pair item (fun key theirs ->
                      on_option (lookup key reached)
                        ~none:(insert (binding key theirs) reached)
                        ~some:(fun ours ->
                          on_option
                            (f [ key; ours; theirs ])
                            ~none:(without key reached)
                            ~some:(fun held ->
                              insert (binding key held) reached))))))
  | "Set.Make.union", [ a; b ] ->
      both a b (fun a b ->
          fold (contents b) a (fun reached item -> insert item reached))
  | ( (( "Set.Make.inter" | "Set.Make.diff" | "Set.Make.subset"
       | "Set.Make.disjoint" | "Set.Make.equal" ) as name),
      [ a; b ] ) ->
      several [ a; b ] (function
        | [ a; b ] -> (
            match name with
            | "Set.Make.inter" -> where (fun item -> has item b) a
            | "Set.Make.diff" -> where (fun item -> negate (has item b)) a
            | "Set.Make.subset" -> every (fun item -> has item b) (contents a)
            | "Set.Make.disjoint" ->
                every (fun item -> negate (has item b)) (contents a)
            | _ -> equal (contents a) (contents b))
        | _ -> unsupported "this call is not supported")
  | "List.init", [ count; f ] ->
      several [ count ] (function
        | [ count ] ->
            let made =
              using
                (match ty with
                | List ty -> ty
                | _ -> unsupported "this list is not supported")
                f
                (fun f ->
                  fold (make (Ty.List Int) (Indices count)) (empty ty)
                    (fun reached index -> append reached (single (f [ index ]))))
            in
            branch
              (holds Less count (integer 0))
              (raising ty "Invalid_argument" [ text name ])
              made
        | _ -> unsupported "this call is not supported")
  | ("List.take" | "List.drop"), [ count; list ] ->
      several [ count; list ] (function
        | [ count; list ] -> (
            let early, late =
              match name with
              | "List.take" ->
                  ( (fun reached item -> append reached (single item)),
                    fun reached _ -> reached )
              | _ ->
                  ( (fun reached _ -> reached),
                    fun reached item -> append reached (single item) )
            in
            let kept =
              numbered list (empty ty) (fun index reached item ->
                  branch (holds Less index count) (early reached item)
                    (late reached item))
            in
            match Compat.negative_count with
            | `Counts_as_zero -> kept
            | `Raises ->
                branch
                  (holds Less count (integer 0))
                  (raising ty "Invalid_argument" [ text name ])
                  kept)
        | _ -> unsupported "this call is not supported")
  | ("List.take_while" | "List.drop_while"), [ f; list ] ->
      using Bool f (fun f ->
          let list = value list in
          let state holding kept =
            make (Ty.Tuple [ Bool; list.ty ]) (Tuple [ holding; kept ])
          in
          pair
            (fold list
               (state (truth true) (empty list.ty))
               (fun reached item ->
                 pair reached (fun holding kept ->
                     let more = append kept (single item) in
                     let early, late =
                       match name with
                       | "List.take_while" -> (more, kept)
                       | _ -> (kept, more)
                     in
                     branch
                       (conjunction holding (f [ item ]))
                       (state (truth true) early)
                       (state (truth false) late))))
            (fun _ kept -> kept))
  | ("abs" | "Int.abs"), [ a ] ->
      several [ a ] (function
        | [ a ] -> branch (holds Less a (integer 0)) (build (Negate a)) a
        | _ -> unsupported "this call is not supported")
  | "List.is_empty", [ list ] ->
      let list = value list in
      build (Compare (Equal, list, empty list.ty))
  | "List.map", [ f; list ] ->
      using (result_of f) f (fun f ->
          fold (value list) (empty ty) (fun reached item ->
              append reached (single (f [ item ]))))
  | ("List.filter" | "List.find_all"), [ f; list ] ->
      using Bool f (fun f ->
          fold (value list) (empty ty) (fun reached item ->
              branch (f [ item ]) (append reached (single item)) reached))
  | "List.filter_map", [ f; list ] ->
      using (result_of f) f (fun f ->
          fold (value list) (empty ty) (fun reached item ->
              on_option (f [ item ]) ~none:reached ~some:(fun kept ->
                  append reached (single kept))))
  | "List.concat_map", [ f; list ] ->
      using ty f (fun f ->
          fold (value list) (empty ty) (fun reached item ->
              append reached (f [ item ])))
  | "List.exists", [ f; list ] ->
      using Bool f (fun f -> any (fun item -> f [ item ]) (value list))
  | "List.for_all", [ f; list ] ->
      using Bool f (fun f ->
          fold (value list) (truth true) (fun reached item ->
              make Ty.Bool (And (reached, f [ item ]))))
  | "List.mem", [ item; list ] ->
      several [ item; list ] (function
        | [ wanted; list ] -> any (equal wanted) list
        | _ -> unsupported "this call is not supported")
  | "List.mem_assoc", [ key; list ] ->
      several [ key; list ] (function
        | [ wanted; list ] ->
            any (fun item -> pair item (fun key _ -> equal wanted key)) list
        | _ -> unsupported "this call is not supported")
  | "List.find_opt", [ f; list ] ->
      using Bool f (fun f ->
          first (value list) (fun item ->
              branch (f [ item ]) (some item) (none ty)))
  | "List.assoc_opt", [ key; list ] ->
      several [ key; list ] (function
        | [ wanted; list ] ->
            first list (fun item ->
                pair item (fun key found ->
                    branch (equal wanted key) (some found) (none ty)))
        | _ -> unsupported "this call is not supported")
  | "List.remove_assoc", [ key; list ] ->
      several [ key; list ] (function
        | [ wanted; list ] ->
            let state = Ty.Tuple [ Bool; list.ty ] in
            let keep removed kept = make state (Tuple [ removed; kept ]) in
            pair
              (fold list
                 (keep (truth false) (empty list.ty))
                 (fun reached item ->
                   pair reached (fun removed kept ->
                       branch
                         (make Ty.Bool
                            (And
                               ( make Ty.Bool (Not removed),
                                 pair item (fun key _ -> equal wanted key) )))
                         (keep (truth true) kept)
                         (keep removed (append kept (single item))))))
              (fun _ kept -> kept)
        | _ -> unsupported "this call is not supported")
  | "List.fold_left", [ f; initial; list ] ->
      using ty f (fun f ->
          both initial list (fun initial list ->
              fold list initial (fun reached item -> f [ reached; item ])))
  | "List.fold_right", [ f; list; initial ] ->
      using ty f (fun f ->
          both list initial (fun list initial ->
              fold ~counted:`From_end (reversed list) initial
                (fun reached item -> f [ item; reached ])))
  | "Option.some", [ a ] -> some (value a)
  | "Option.is_some", [ option ] ->
      on_option (value option) ~none:(truth false) ~some:(fun _ -> truth true)
  | "Option.is_none", [ option ] ->
      on_option (value option) ~none:(truth true) ~some:(fun _ -> truth false)
  | "Option.value", [ option; default ] ->
      several [ option; default ] (function
        | [ option; default ] -> on_option option ~none:default ~some:Fun.id
        | _ -> unsupported "this call is not supported")
  | "Option.map", [ f; option ] ->
      using (result_of f) f (fun f ->
          on_option (value option) ~none:(none ty) ~some:(fun content ->
              some (f [ content ])))
  | "Option.bind", [ option; f ] ->
      using ty f (fun f ->
          on_option (value option) ~none:(none ty) ~some:(fun content ->
              f [ content ]))
  | "Option.fold", [ default; f; option ] ->
      using ty f (fun f ->
          several [ default; option ] (function
            | [ default; option ] ->
                on_option option ~none:default ~some:(fun content ->
                    f [ content ])
            | _ -> unsupported "this call is not supported"))
  | "Option.join", [ option ] ->
      on_option (value option) ~none:(none ty) ~some:Fun.id
  | "Option.iter", [ f; option ] ->
      using Unit f (fun f ->
          on_option (value option) ~none:unit ~some:(fun content ->
              f [ content ]))
  | "Option.to_list", [ option ] ->
      on_option (value option) ~none:(empty ty) ~some:single
  | "Option.to_result", [ missing; option ] ->
      several [ missing; option ] (function
        | [ missing; option ] ->
            on_option option ~none:(outcome "Error" missing)
              ~some:(outcome "Ok")
        | _ -> unsupported "this call is not supported")
  | ("Option.product" | "Result.product"), [ first; second ] ->
      let both first second = [ first; second ] in
      several (both first second) (function
        | [ first; second ] -> (
            let tuple a b =
              make (Ty.Tuple [ a.Expr.ty; b.Expr.ty ]) (Tuple (both a b))
            in
            match first.ty with
            | Option _ ->
                on_option first ~none:(none ty) ~some:(fun a ->
                    on_option second ~none:(none ty) ~some:(fun b ->
                        some (tuple a b)))
            | _ ->
                on_result first ~error:(outcome "Error") ~ok:(fun a ->
                    on_result second ~error:(outcome "Error") ~ok:(fun b ->
                        outcome "Ok" (tuple a b))))
        | _ -> unsupported "this call is not supported")
  | "Option.Syntax.let*", arguments -> again "Option.bind" arguments
  | "Option.Syntax.let+", [ option; f ] -> again "Option.map" [ f; option ]
  | "Option.Syntax.and*", arguments | "Option.Syntax.and+", arguments ->
      again "Option.product" arguments
  | "Result.Syntax.let*", arguments -> again "Result.bind" arguments
  | "Result.Syntax.let+", [ result; f ] -> again "Result.map" [ f; result ]
  | "Result.Syntax.and*", arguments | "Result.Syntax.and+", arguments ->
      again "Result.product" arguments
  | "Result.ok", [ a ] -> outcome "Ok" (value a)
  | "Result.error", [ a ] -> outcome "Error" (value a)
  | "Result.is_ok", [ result ] ->
      on_result (value result)
        ~ok:(fun _ -> truth true)
        ~error:(fun _ -> truth false)
  | "Result.is_error", [ result ] ->
      on_result (value result)
        ~ok:(fun _ -> truth false)
        ~error:(fun _ -> truth true)
  | "Result.to_option", [ result ] ->
      on_result (value result) ~ok:some ~error:(fun _ -> none ty)
  | "Result.value", [ result; default ] ->
      several [ result; default ] (function
        | [ result; default ] ->
            on_result result ~ok:Fun.id ~error:(fun _ -> default)
        | _ -> unsupported "this call is not supported")
  | "Result.map", [ f; result ] ->
      using (result_of f) f (fun f ->
          on_result (value result)
            ~ok:(fun content -> outcome "Ok" (f [ content ]))
            ~error:(outcome "Error"))
  | "Result.map_error", [ f; result ] ->
      using (result_of f) f (fun f ->
          on_result (value result) ~ok:(outcome "Ok") ~error:(fun content ->
              outcome "Error" (f [ content ])))
  | "Result.bind", [ result; f ] ->
      using ty f (fun f ->
          on_result (value result)
            ~ok:(fun content -> f [ content ])
            ~error:(outcome "Error"))
  | "Result.fold", [ ok; error; result ] ->
      using ty ok (fun ok ->
          using ty error (fun error ->
              on_result (value result)
                ~ok:(fun content -> ok [ content ])
                ~error:(fun content -> error [ content ])))
  | ( ( "+." | "-." | "*." | "/." | "**" | "~-." | "~+." | "float_of_int"
      | "float" | "sqrt" | "exp" | "log" | "floor" | "ceil" | "abs_float"
      | "Float.of_int" | "Float.add" | "Float.sub" | "Float.mul" | "Float.div"
      | "Float.pow" | "Float.neg" | "Float.abs" | "Float.min" | "Float.max"
      | "Float.round" | "Float.floor" | "Float.ceil" | "Float.trunc"
      | "Float.sqrt" | "Float.exp" | "Float.log" | "Float.rem" ),
      arguments ) ->
      unseen location ty (List.map value arguments)
  | name, _ ->
      unsupported
        (if String.contains name '.' then
           Printf.sprintf "Stdlib.%s is not supported here" name
         else Printf.sprintf "Stdlib.(%s) is not supported here" name)

and enter env (binding : Program.binding) instance_type =
  let instance =
    Type_lowering.instantiate ~outer:env.instance
      ~scheme:
        {
          Type_lowering.scope = Program.inside binding.owner;
          expression = binding.definition.vb_pat.pat_type;
        }
      instance_type
  in
  activate
    {
      scope = Program.inside binding.owner;
      instance = [];
      locals = Locals.empty;
      closures = Locals.empty;
      chain = env.chain;
      active = env.active;
    }
    ~label:binding.qualified ~definition_key:binding.key instance

and activate env ~label ~definition_key instance =
  let key =
    let type_key (id, ty) = Printf.sprintf "%d:%s" id (Ty.key ty) in
    String.concat "|" (definition_key :: List.map type_key instance)
  in
  {
    env with
    instance = instance @ env.instance;
    chain = label :: env.chain;
    active = key :: env.active;
  }

and captured_by closure =
  let closures = ref [] and locals = ref [] in
  let keep local =
    if
      not (List.exists (fun other -> other.binder.id = local.binder.id) !locals)
    then locals := local :: !locals
  in
  let rec visit closure =
    if not (List.memq closure !closures) then (
      closures := closure :: !closures;
      visit_expression (Lazy.force closure.captured) closure.definition;
      match closure.meaning with
      | Recursive _ -> ()
      | Expanded earlier ->
          List.iter
            (function
              | Source (env, source) -> visit_expression env source
              | Lowered { desc = Variable binder; ty; _ } ->
                  keep { binder; holds = ty }
              | Lowered _ -> ())
            earlier)
  and visit_expression env source =
    let used = function
      | Path.Pident id ->
          let name = Ident.unique_name id in
          Option.iter keep (Locals.find_opt name env.locals);
          Option.iter visit (Locals.find_opt name env.closures)
      | _ -> ()
    in
    let iterator =
      {
        Tast_iterator.default_iterator with
        expr =
          (fun self source ->
            (match source.exp_desc with
            | Texp_ident (path, _, _) -> used path
            | _ -> ());
            Tast_iterator.default_iterator.expr self source);
        binding_op =
          (fun self source ->
            used source.bop_op_path;
            Tast_iterator.default_iterator.binding_op self source);
      }
    in
    iterator.expr iterator source
  in
  visit closure;
  List.rev !locals

and signature t inner definition =
  let params, body = flatten definition in
  let parameter env (param : Typedtree.function_param) =
    match (param.fp_kind, param.fp_arg_label, param.fp_partial) with
    | _, _, Partial ->
        fail env param.fp_loc "partial_match" "this parameter pattern can fail"
    | Tparam_pat source, (Nolabel | Labelled _), Total -> (
        let env, lowered = pattern t env source in
        match lowered with
        | Bind binder -> (env, (binder, None))
        | Wildcard | Boolean _ | Integer _ | Text _ | Empty_list | Cons _
        | Nullary _ | Named _ | Either _ | Tagged _ | Components _ | Fields _ ->
            let binder = fresh t "argument" in
            let ty = lower_type env source.pat_loc source.pat_type in
            let value : Expr.t =
              { desc = Variable binder; ty; span = Reject.span source.pat_loc }
            in
            (env, (binder, Some (lowered, value))))
    | _ ->
        fail env param.fp_loc "unsupported_parameter"
          "optional parameters are not supported"
  in
  let inner, lowered = List.fold_left_map parameter inner params in
  let binders, body =
    match body with
    | `Expression body -> (List.map fst lowered, lower t inner body)
    | `Cases (Typedtree.Tfunction_cases { cases; partial; loc; _ }) ->
        (match partial with
        | Total -> ()
        | Partial ->
            fail inner loc "partial_match"
              "this pattern match is not exhaustive");
        let binder = fresh t "argument" in
        let cases_type =
          match cases with
          | first :: _ -> lower_type inner loc first.c_lhs.pat_type
          | [] -> fail inner loc "partial_match" "this function has no cases"
        in
        let cases = List.map (case t inner) cases in
        let scrutinee : Expr.t =
          { desc = Variable binder; ty = cases_type; span = Reject.span loc }
        in
        let ty = (List.hd cases).body.ty in
        ( List.map fst lowered @ [ binder ],
          { desc = Match (scrutinee, cases); ty; span = Reject.span loc } )
    | `Cases (Tfunction_body body) -> (List.map fst lowered, lower t inner body)
  in
  let body : Expr.t =
    match List.filter_map snd lowered with
    | [] -> body
    | destructured -> { body with desc = Let (destructured, body) }
  in
  (binders, body)

and record t inner location ~label ~span work =
  let key = List.hd inner.active in
  let translate () =
    let rec unique n =
      let id = if n = 1 then label else Printf.sprintf "%s#%d" label n in
      if
        Locals.exists (fun _ taken -> String.equal taken id) t.known
        || Option.is_some (translated t id)
      then unique (n + 1)
      else id
    in
    let id = unique 1 in
    let known = t.known and functions = t.functions and caller = t.caller in
    t.known <- Locals.add key id known;
    t.caller <- Some id;
    let (params, body), choices =
      match
        match choosing t work with
        | _, { text; _ } :: _ when List.mem_assoc id t.circles ->
            fail inner location "unsupported_expression"
              (Printf.sprintf
                 "(%s) [@tla.either] is not supported in the recursive %s" text
                 id)
        | result -> result
      with
      | result ->
          t.caller <- caller;
          result
      | exception failure ->
          t.known <- known;
          t.functions <- functions;
          t.caller <- caller;
          raise failure
    in
    let func : Model.func = { id; params; choices; cycle = None; body; span } in
    t.functions <- func :: t.functions;
    id
  in
  match Locals.find_opt key t.known with
  | None -> translate ()
  | Some id ->
      if Option.is_none (translated t id) && not (List.mem_assoc id t.circles)
      then
        t.circles <-
          (id, site t { inner with chain = [ id ] } Depth location) :: t.circles;
      id

and define t env location (binding : Program.binding) instance_type =
  let inner = enter env binding instance_type in
  let id =
    record t inner location ~label:binding.qualified
      ~span:(Reject.span binding.definition.vb_loc) (fun () ->
        signature t inner binding.definition.vb_expr)
  in
  t.names <- binding.qualified :: t.names;
  id

let empty scope chain =
  {
    scope;
    instance = [];
    locals = Locals.empty;
    closures = Locals.empty;
    chain;
    active = [];
  }

let entry_function t (binding : Program.binding) (used_at : Type_lowering.t) =
  let location = binding.definition.vb_loc in
  let translate body =
    define t (empty used_at.scope []) location body used_at
  in
  match callable binding with
  | Binding body -> translate body
  | Standard name ->
      Reject.fail ~location "unsupported_call"
        (Printf.sprintf "%s is the primitive Stdlib.(%s)" binding.qualified name)
  | Foreign { reason; _ } | Unresolved reason ->
      Reject.fail ~location "unresolved_value"
        (binding.qualified ^ ": " ^ reason)

let settled ~location name = function
  | result, [] -> result
  | _, ({ text; _ } : Model.choice) :: _ ->
      Reject.fail ~location "choice_outside_action"
        (Printf.sprintf "%s depends on (%s) [@tla.either]; only an action may"
           name text)

let entry t (binding : Program.binding) used_at =
  let id = entry_function t binding used_at in
  settled ~location:binding.definition.vb_loc binding.qualified
    (id, choices t id)

let transition t (binding : Program.binding) used_at (successor : Successor.t) =
  let called = entry_function t binding used_at in
  let id = called ^ "#next" in
  let span = Reject.span binding.definition.vb_loc in
  let make ty desc : Expr.t = { desc; ty; span } in
  let typed name type_ =
    let ty =
      lower_type
        (empty type_.Type_lowering.scope [ binding.qualified ])
        binding.definition.vb_loc type_.expression
    in
    let binder = fresh t name in
    (binder, make ty (Variable binder))
  in
  let define () =
    let ({ arguments; result } : Type_lowering.arrows) =
      Type_lowering.arrows used_at
    in
    let params, values =
      List.split (List.map (fun (_, ty) -> typed "argument" ty) arguments)
    in
    let kept = List.hd values in
    let returned, reached = typed "returned" result in
    let rec next (reached : Expr.t) (successor : Successor.t) =
      let unless_failed ~type_name ~name ~failure ty holds =
        let binder = fresh t "content" in
        let case pattern body : Expr.case = { pattern; guard = None; body } in
        make kept.ty
          (Match
             ( reached,
               [
                 case
                   (Tagged { type_name; name; arguments = [ Bind binder ] })
                   (next (make ty (Variable binder)) holds);
                 case
                   (Tagged
                      {
                        type_name;
                        name = failure.Ty.case_name;
                        arguments =
                          List.map (fun _ -> Expr.Wildcard) failure.payload;
                      })
                   kept;
               ] ))
      in
      match (successor, reached.ty) with
      | Whole, _ -> reached
      | Component { position; holds }, Tuple types ->
          let binder = fresh t "component" in
          let pattern index _ =
            if index = position then Expr.Bind binder else Wildcard
          in
          make kept.ty
            (Let
               ( [ (Components (List.mapi pattern types), reached) ],
                 next (make (List.nth types position) (Variable binder)) holds
               ))
      | Some_of holds, Option ty ->
          unless_failed ~type_name:Ty.option_name ~name:"Some"
            ~failure:{ case_name = "None"; payload = [] }
            ty holds
      | Ok_of holds, Result { ok; error } ->
          unless_failed ~type_name:Ty.result_name ~name:"Ok"
            ~failure:{ case_name = "Error"; payload = [ error ] }
            ok holds
      | (Component _ | Some_of _ | Ok_of _), _ ->
          Reject.fail ~location:binding.definition.vb_loc "unsupported_type"
            (binding.qualified ^ " does not return the state")
    in
    let body, choices =
      choosing t (fun () ->
          make kept.ty
            (Let
               ( [ (Bind returned, make reached.ty (invoke t called values)) ],
                 next reached successor )))
    in
    t.functions <-
      { id; params; choices; cycle = None; body; span } :: t.functions;
    id
  in
  match successor with
  | Whole -> called
  | Component _ | Some_of _ | Ok_of _ ->
      if Option.is_some (translated t id) then id else define ()

let expression t scope owner (source : Typedtree.expression) =
  settled ~location:source.exp_loc owner
    (choosing t (fun () -> lower t (empty scope [ owner ]) source))
