open Ocaml_tla_core
module Locals = Map.Make (String)

type t = {
  known : (string, string) Hashtbl.t;
  mutable functions : Model.func list;
  mutable sites : Site.t list;
  mutable names : string list;
  mutable binders : int;
}

type env = {
  scope : Program.scope;
  instance : Type_lowering.instance;
  locals : Expr.binder Locals.t;
  chain : string list;
  active : string list;  (** Keys of the definitions being translated. *)
}

let create () =
  {
    known = Hashtbl.create 16;
    functions = [];
    sites = [];
    names = [];
    binders = 0;
  }

let functions t = List.rev t.functions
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
      | (Standard _ | Unresolved _) as value -> value)
  | _ -> Binding binding

let rec flatten (expression : Typedtree.expression) =
  match (expression.exp_desc, expression.exp_extra) with
  | Texp_function (params, Tfunction_body body), [] ->
      let inner, rest = flatten body in
      (params @ inner, rest)
  | Texp_function (params, (Tfunction_cases _ as cases)), [] ->
      (params, `Cases cases)
  | _ -> ([], `Expression expression)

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

let site t env kind location : Site.t =
  let label =
    match (kind : Site.kind) with Assertion -> "assert" | Range -> "range"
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

let rec pattern t env (source : Typedtree.pattern) : env * Expr.pattern =
  let unsupported what =
    fail env source.pat_loc "unsupported_pattern"
      (what ^ " patterns are not supported")
  in
  let several env patterns = List.fold_left_map (pattern t) env patterns in
  let name env id =
    let key = Ident.unique_name id in
    let binder =
      match Locals.find_opt key env.locals with
      | Some bound_by_the_other_side -> bound_by_the_other_side
      | None -> fresh t (Ident.name id)
    in
    ({ env with locals = Locals.add key binder env.locals }, binder)
  in
  let tagged type_name name patterns =
    let env, arguments = several env patterns in
    (env, Expr.Tagged { type_name; name; arguments })
  in
  List.iter
    (fun ((extra : Typedtree.pat_extra), _, _) ->
      match extra with
      | Tpat_constraint _ | Tpat_open _ -> ()
      | _ -> unsupported "type and module")
    source.pat_extra;
  let ty = lower_type env source.pat_loc source.pat_type in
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
  | _ -> unsupported "these"

let rec lower t env (source : Typedtree.expression) : Expr.t =
  let location = source.exp_loc in
  let unsupported what =
    fail env location "unsupported_expression" (what ^ " not supported")
  in
  List.iter
    (fun ((extra : Typedtree.exp_extra), _, _) ->
      match extra with
      | Texp_constraint _ -> ()
      | Texp_coerce _ -> unsupported "type coercions are"
      | Texp_poly _ | Texp_newtype _ -> unsupported "explicit polymorphism is")
    source.exp_extra;
  let type_of (expression : Typedtree.expression) =
    match is_function env.scope expression with
    | `Data -> lower_type env expression.exp_loc expression.exp_type
    | `Function ->
        fail env expression.exp_loc "unsupported_expression"
          "functions as values, local functions and partial applications are \
           not supported"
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
  | Texp_constant _ ->
      unsupported "only integer literals are supported; this one is"
  | Texp_ident (path, _, _) -> (
      let ty = type_of source in
      let local =
        match path with
        | Pident id -> Locals.find_opt (Ident.unique_name id) env.locals
        | _ -> None
      in
      match local with
      | Some binder -> build (Variable binder)
      | None -> (
          match Program.value env.scope path with
          | Binding binding ->
              ignore ty;
              let id =
                define t env location binding
                  {
                    Type_lowering.scope = env.scope;
                    expression = source.exp_type;
                  }
              in
              build (Call (id, []))
          | Standard name -> unsupported ("Stdlib." ^ name ^ " is")
          | Unresolved reason ->
              fail env location "unresolved_value"
                (Path.name path ^ ": " ^ reason)))
  | Texp_let (Recursive, _, _) -> unsupported "local recursive definitions are"
  | Texp_let (Nonrecursive, bindings, body) ->
      let lower_binding inner (binding : Typedtree.value_binding) =
        ignore (type_of binding.vb_expr);
        (match refutable binding.vb_pat with
        | `Irrefutable -> ()
        | `Refutable ->
            fail env binding.vb_pat.pat_loc "partial_match"
              "this let pattern can fail");
        let value = descend binding.vb_expr in
        let inner, pattern = pattern t inner binding.vb_pat in
        (inner, (pattern, value))
      in
      let inner, bindings = List.fold_left_map lower_binding env bindings in
      build (Let (bindings, lower t inner body))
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
  | Texp_match (scrutinee, sources, [], partial) ->
      let scrutinee = descend scrutinee in
      build (Match (scrutinee, cases sources partial))
  | Texp_match (_, _, _ :: _, _) -> unsupported "effect handlers are"
  | Texp_tuple _ -> (
      match Compat.tuple_expression source with
      | Some (Unlabeled components) ->
          build (Tuple (List.map descend components))
      | Some (Labeled _) | None -> unsupported "labeled tuples are")
  | Texp_construct (_, { cstr_name = name; _ }, arguments) -> (
      let construct type_name =
        build
          (Construct { type_name; name; arguments = List.map descend arguments })
      in
      match type_of source with
      | Unit -> build (Constant Unit)
      | Bool -> build (Constant (Bool (String.equal name "true")))
      | Variant { variant_name; _ } ->
          build (Constant (Constructor { type_name = variant_name; name }))
      | Sum { sum_name; _ } -> construct sum_name
      | Option _ -> construct Ty.option_name
      | Int | Record _ | Tuple _ -> unsupported "this constructor is")
  | Texp_record _ -> (
      let write (name, value) = (name, descend value) in
      match Compat.record_expression source with
      | Some (written, None) -> build (Record (List.map write written))
      | Some (written, Some base) ->
          let written = List.map write written in
          build (Update (descend base, written))
      | None -> unsupported "this record is")
  | Texp_field _ -> (
      match Compat.field_expression source with
      | Some (record, name) -> build (Field (descend record, name))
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
      match condition.exp_desc with
      | Texp_construct (_, { cstr_name = "false"; _ }, []) ->
          {
            desc = Fail (site t env Assertion location);
            ty =
              Result.value ~default:Ty.Unit
                (Type_lowering.lower env.instance
                   { scope = env.scope; expression = source.exp_type });
            span = Reject.span location;
          }
      | _ ->
          let condition = descend condition in
          build (Assert (site t env Assertion location, condition)))
  | Texp_apply _ -> (
      match Compat.application source with
      | Some (callee, arguments) -> apply t env source callee arguments
      | None -> unsupported "this call is")
  | Texp_function _ -> unsupported "functions as values are"
  | Texp_setfield _ -> unsupported "mutation is"
  | Texp_array _ -> unsupported "arrays are"
  | Texp_while _ | Texp_for _ -> unsupported "loops are"
  | Texp_try _ -> unsupported "exception handlers are"
  | Texp_lazy _ -> unsupported "lazy values are"
  | Texp_pack _ -> unsupported "first-class modules are"
  | Texp_variant _ -> unsupported "polymorphic variants are"
  | Texp_letop _ -> unsupported "binding operators are"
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
    | Tpat_exception _ ->
        fail env source.pat_loc "unsupported_pattern"
          "exception patterns are not supported"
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
  let unsupported message = fail env location "unsupported_call" message in
  let path =
    match (callee.exp_desc, callee.exp_extra) with
    | Texp_ident (path, _, _), [] -> path
    | _ -> unsupported "only direct calls to named functions are supported"
  in
  (match path with
  | Pident id when Locals.mem (Ident.unique_name id) env.locals ->
      unsupported "calls to local functions are not supported"
  | _ -> ());
  let sources =
    List.map
      (fun ((label : Asttypes.arg_label), argument) ->
        match (label, argument) with
        | Nolabel, Some argument -> argument
        | Nolabel, None | (Labelled _ | Optional _), _ ->
            unsupported "labeled and optional arguments are not supported")
      arguments
  in
  let target =
    match Program.value env.scope path with
    | Binding binding -> callable binding
    | (Standard _ | Unresolved _) as value -> value
  in
  let build desc : Expr.t =
    {
      desc;
      ty = lower_type env location source.exp_type;
      span = Reject.span location;
    }
  in
  let operands () = List.map (lower t env) sources in
  let compare comparison =
    match (comparison, operands ()) with
    | (Expr.Equal | Different), [ a; b ] -> build (Compare (comparison, a, b))
    | ( (Less | Less_equal | Greater | Greater_equal),
        [ ({ ty = Int; _ } as a); b ] ) ->
        build (Compare (comparison, a, b))
    | _, [ _; _ ] -> unsupported "ordering is supported on int only"
    | _ -> unsupported "partial application is not supported"
  in
  match target with
  | Standard name -> (
      let unary make =
        match operands () with
        | [ a ] -> build (make a)
        | _ -> unsupported "partial application is not supported"
      and binary make =
        match operands () with
        | [ a; b ] -> build (make a b)
        | _ -> unsupported "partial application is not supported"
      in
      match name with
      | "+" -> binary (fun a b -> Add (site t env Range location, a, b))
      | "-" -> binary (fun a b -> Subtract (site t env Range location, a, b))
      | "~-" -> unary (fun a -> Negate a)
      | "not" -> unary (fun a -> Not a)
      | "&&" -> binary (fun a b -> And (a, b))
      | "||" -> binary (fun a b -> Or (a, b))
      | "=" -> compare Equal
      | "<>" -> compare Different
      | "<" -> compare Less
      | "<=" -> compare Less_equal
      | ">" -> compare Greater
      | ">=" -> compare Greater_equal
      | name -> unsupported (Printf.sprintf "Stdlib.(%s) is not supported" name)
      )
  | Unresolved reason -> unsupported (Path.name path ^ ": " ^ reason)
  | Binding binding ->
      let id =
        define t env location binding
          { Type_lowering.scope = env.scope; expression = callee.exp_type }
      in
      let func =
        List.find (fun (f : Model.func) -> String.equal f.id id) t.functions
      in
      if List.compare_lengths func.params sources <> 0 then
        unsupported
          (Printf.sprintf "%s needs exactly %d arguments here" binding.qualified
             (List.length func.params));
      let arguments = operands () in
      build (Call (id, arguments))

and define t env location (binding : Program.binding) instance_type =
  let instance =
    Type_lowering.instantiate ~outer:env.instance
      ~scheme:
        {
          Type_lowering.scope = Program.inside binding.owner;
          expression = binding.definition.vb_pat.pat_type;
        }
      instance_type
  in
  let key =
    let type_key (id, ty) = Printf.sprintf "%d:%s" id (Ty.key ty) in
    String.concat "|" (binding.key :: List.map type_key instance)
  in
  let chain = binding.qualified :: env.chain in
  let translate () =
    let inner =
      {
        scope = Program.inside binding.owner;
        instance;
        locals = Locals.empty;
        chain;
        active = key :: env.active;
      }
    in
    let params, body = flatten binding.definition.vb_expr in
    let parameter env (param : Typedtree.function_param) =
      match (param.fp_kind, param.fp_arg_label, param.fp_partial) with
      | _, _, Partial ->
          fail env param.fp_loc "partial_match"
            "this parameter pattern can fail"
      | Tparam_pat source, Nolabel, Total -> (
          let env, lowered = pattern t env source in
          match lowered with
          | Bind binder -> (env, (binder, None))
          | Wildcard | Boolean _ | Integer _ | Nullary _ | Named _ | Either _
          | Tagged _ | Components _ | Fields _ ->
              let binder = fresh t "argument" in
              let ty = lower_type env source.pat_loc source.pat_type in
              let value : Expr.t =
                {
                  desc = Variable binder;
                  ty;
                  span = Reject.span source.pat_loc;
                }
              in
              (env, (binder, Some (lowered, value))))
      | _ ->
          fail env param.fp_loc "unsupported_parameter"
            "labeled and optional parameters are not supported"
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
      | `Cases (Tfunction_body body) ->
          (List.map fst lowered, lower t inner body)
    in
    let body : Expr.t =
      match List.filter_map snd lowered with
      | [] -> body
      | destructured -> { body with desc = Let (destructured, body) }
    in
    let taken id =
      List.exists (fun (f : Model.func) -> String.equal f.id id) t.functions
    in
    let rec unique n =
      let id =
        if n = 1 then binding.qualified
        else Printf.sprintf "%s#%d" binding.qualified n
      in
      if taken id then unique (n + 1) else id
    in
    let id = unique 1 in
    let func : Model.func =
      {
        id;
        params = binders;
        body;
        span = Reject.span binding.definition.vb_loc;
      }
    in
    t.functions <- func :: t.functions;
    t.names <- binding.qualified :: t.names;
    Hashtbl.replace t.known key id;
    id
  in
  if List.mem key env.active then
    Reject.fail ~location ~call_chain:(List.rev chain) "recursion"
      (binding.qualified ^ " is recursive");
  match Hashtbl.find_opt t.known key with Some id -> id | None -> translate ()

let empty scope chain =
  { scope; instance = []; locals = Locals.empty; chain; active = [] }

let entry t (binding : Program.binding) (used_at : Type_lowering.t) =
  let location = binding.definition.vb_loc in
  let translate body =
    define t (empty used_at.scope []) location body used_at
  in
  match callable binding with
  | Binding body -> translate body
  | Standard name ->
      Reject.fail ~location "unsupported_call"
        (Printf.sprintf "%s is the primitive Stdlib.(%s)" binding.qualified name)
  | Unresolved reason ->
      Reject.fail ~location "unresolved_value"
        (binding.qualified ^ ": " ^ reason)

let expression t scope owner source = lower t (empty scope [ owner ]) source
