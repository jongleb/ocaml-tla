open Ocaml_tla_core

type verdict =
  | Harmless
  | Unproven of { location : Location.t; reason : string }

exception Unsafe of { location : Location.t; reason : string }

let check world ~(init : Program.binding option) (unit : Compiled_unit.t) =
  let indexed = Program.index world unit in
  let scope = Program.inside indexed in
  let unsafe location reason = raise (Unsafe { location; reason }) in
  let evaluate (expression : Typedtree.expression) =
    let lowering = Lowering.create () in
    match Lowering.expression lowering scope unit.display_name expression with
    | exception Reject.Rejected { message; _ } ->
        unsafe expression.exp_loc message
    | body -> (
        let id = "startup" in
        let func : Model.func =
          {
            id;
            params = [];
            choices = [];
            cycle = None;
            body;
            span = body.span;
          }
        in
        match Eval.call (func :: Lowering.functions lowering) id [] with
        | Ok _ | Error (At _) -> ()
        | Error (Raised { site = { kind = Assertion; _ }; _ }) ->
            unsafe expression.exp_loc "an assertion fails"
        | Error (Raised { exception_; _ }) ->
            unsafe expression.exp_loc ("it raises " ^ Value.to_ocaml exception_)
        | Error (Unordered _) ->
            unsafe expression.exp_loc
              "it fails in a way that depends on evaluation order")
  in
  let rec expression (source : Typedtree.expression) =
    match source.exp_desc with
    | Texp_function _ | Texp_constant _ | Texp_ident _ | Texp_lazy _ -> ()
    | Texp_tuple _ ->
        Option.iter
          (fun tuple -> List.iter expression (Compat.components tuple))
          (Compat.tuple_expression source)
    | Texp_construct (_, _, parts) -> List.iter expression parts
    | Texp_variant (_, argument) -> Option.iter expression argument
    | Texp_record _ -> (
        match Compat.record_expression source with
        | Some (written, None) ->
            List.iter (fun (_, value) -> expression value) written
        | Some (_, Some _) | None -> evaluate source)
    | _ -> (
        match Compat.local_open source with
        | Some ({ open_expr = { mod_desc = Tmod_ident _; _ }; _ }, body) ->
            expression body
        | Some _ | None -> evaluate source)
  in
  let binding (source : Typedtree.value_binding) =
    let models_init =
      Option.fold ~none:false
        ~some:(fun (init : Program.binding) -> init.definition == source)
        init
    in
    if not models_init then (
      (match Lowering.refutable source.vb_pat with
      | `Irrefutable -> ()
      | `Refutable -> unsafe source.vb_loc "this pattern can fail");
      expression source.vb_expr)
  in
  let rec module_expression (source : Typedtree.module_expr) =
    match source.mod_desc with
    | Tmod_ident _ | Tmod_functor _ -> ()
    | Tmod_structure structure -> List.iter item structure.str_items
    | Tmod_constraint (inner, _, _, _) -> module_expression inner
    | Tmod_apply (_, argument, _) ->
        Result.iter_error
          (fun reason -> unsafe source.mod_loc (reason ^ " is not supported"))
          (Program.application indexed source);
        module_expression argument
    | Tmod_apply_unit _ ->
        unsafe source.mod_loc "functor applications are not supported"
    | Tmod_unpack _ ->
        unsafe source.mod_loc "first-class modules are not supported"
  and item (source : Typedtree.structure_item) =
    match source.str_desc with
    | Tstr_eval (source, _) -> expression source
    | Tstr_value (_, bindings) -> List.iter binding bindings
    | Tstr_module { mb_expr; _ } -> module_expression mb_expr
    | Tstr_recmodule _ ->
        unsafe source.str_loc "recursive modules are not supported"
    | Tstr_include { incl_mod; _ } -> module_expression incl_mod
    | Tstr_open { open_expr; _ } -> module_expression open_expr
    | Tstr_class _ -> unsafe source.str_loc "classes are not supported"
    | Tstr_primitive _ | Tstr_type _ | Tstr_typext _ | Tstr_exception _
    | Tstr_modtype _ | Tstr_class_type _ | Tstr_attribute _ ->
        ()
  in
  match List.iter item unit.structure.str_items with
  | () -> Harmless
  | exception Unsafe { location; reason } -> Unproven { location; reason }
