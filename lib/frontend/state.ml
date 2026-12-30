open Ocaml_tla_core

type t = { ty : Ty.t; identity : string option }
(** The state type together with how users of the module see it. *)

let select (view : Program.view) =
  let name =
    match Program.marked_types view with
    | [ name ] -> name
    | [] -> "t"
    | names ->
        Reject.fail "ambiguous_state"
          ("several types are marked [@tla.state]: " ^ String.concat ", " names)
  in
  let visible ty =
    Option.fold ~none:(Ok ty)
      ~some:(fun name -> Error ("it holds a value of type " ^ name))
      (Ty.exception_part ty)
  in
  match
    Result.bind
      (Type_lowering.target (Program.implementation_type view name))
      visible
  with
  | Ok ty -> { ty; identity = Program.exported_identity view name }
  | Error reason ->
      Reject.fail "unsupported_state"
        (Printf.sprintf
           "%s has no usable state type %s: %s; declare type t or mark one \
            with [@tla.state]"
           view.label name reason)

let init (view : Program.view) state bindings exports =
  let is_state (binding : Program.binding) used_at =
    match Type_lowering.denotes ~state:state.ty used_at with
    | Same -> (binding, used_at)
    | Other ->
        Reject.fail ~location:binding.definition.vb_loc "invalid_init"
          (Printf.sprintf "%s has type %s, not the state type %s"
             binding.qualified
             (Type_lowering.print used_at)
             (Ty.to_string state.ty))
  in
  match
    List.filter
      (fun binding ->
        (Annotation.binding binding.Program.definition.vb_attributes).role
        = Annotation.Init)
      bindings
  with
  | [ binding ] -> is_state binding (Type_lowering.of_binding binding)
  | _ :: second :: _ ->
      Reject.fail ~location:second.definition.vb_loc "conflicting_attributes"
        "several values are marked [@tla.init]"
  | [] -> (
      let exported =
        Option.map
          (fun used_at -> (Program.exported_value view "init", used_at))
          (List.assoc_opt "init" exports)
      in
      match exported with
      | Some (Binding binding, used_at) -> is_state binding used_at
      | Some ((Standard _ | Foreign _ | Unresolved _), _) | None ->
          Reject.fail "missing_init"
            (Printf.sprintf
               "%s exports no init : %s; add one or mark a value with \
                [@tla.init]"
               view.label (Ty.to_string state.ty)))
