(** How one exported value takes part in the model. *)
type t =
  | Transition of {
      binding : Program.binding;
      used_at : Type_lowering.t;
      arrows : Type_lowering.arrows;
      successor : Successor.t;
    }
  | Not_a_transition of string
  | Overlooked of string  (** Leaves out behavior the user may expect. *)
  | Suspicious of string  (** Not a transition, but looks close to one. *)

let all (view : Program.view) =
  List.filter_map
    (fun (item : Types.signature_item) ->
      match item with
      | Sig_value (id, description, _) ->
          Some
            ( Ident.name id,
              {
                Type_lowering.scope = view.scope;
                expression = description.val_type;
              } )
      | _ -> None)
    view.signature

let classify (state : State.t) (role : Annotation.role) (target : Program.value)
    used_at =
  let compare =
    Type_lowering.compare_state ~state:state.ty ~identity:state.identity
  in
  let ({ arguments; result } : Type_lowering.arrows) =
    Type_lowering.arrows used_at
  in
  let from_state =
    match arguments with
    | (_, first) :: _ -> compare first
    | [] -> Type_lowering.Other
  in
  let takes_state =
    List.exists (fun (_, argument) -> compare argument = Same) arguments
  in
  let transition successor =
    match target with
    | Binding binding ->
        Transition
          { binding; used_at; arrows = { arguments; result }; successor }
    | Standard name -> Suspicious ("it is the primitive Stdlib." ^ name)
    | Foreign { reason; _ } | Unresolved reason -> Suspicious reason
  in
  let mentions_state =
    Type_lowering.state_occurrences ~state:state.ty ~identity:state.identity
      result
    <> []
  in
  let variables =
    if
      List.exists
        (fun (_, argument) ->
          Type_lowering.variables ~rows:`Exact argument = `Polymorphic)
        arguments
    then `Polymorphic
    else Type_lowering.variables ~rows:`Open result
  in
  match (role, arguments, variables) with
  | Ignored, _, _ -> Not_a_transition "ignored by [@tla.ignore]"
  | Property Every_state, _, _ -> Not_a_transition "an invariant"
  | Property Every_step, _, _ -> Not_a_transition "a property of steps"
  | Property (Eventually | Leads_to), _, _ ->
      Not_a_transition "a temporal property"
  | Init, _, _ -> Not_a_transition "the initial state"
  | _, [], _ -> Not_a_transition "a constant"
  | _, _, `Polymorphic ->
      Overlooked "polymorphic; annotate its types to make it an action"
  | _ -> (
      match (from_state, Successor.find state result) with
      | Same, Some Whole -> transition Whole
      | Same, Some successor ->
          Result.fold
            ~ok:(fun _ -> transition successor)
            ~error:(fun reason ->
              Overlooked
                (Printf.sprintf
                   "returns the state with something unsupported (%s); add a \
                    wrapper returning just the state to check it"
                   reason))
            (Type_lowering.lower [] result)
      | Other, Some Whole when takes_state ->
          Suspicious
            "it returns the state but does not take it first; add a wrapper or \
             mark it [@tla.ignore]"
      | Other, Some Whole ->
          Not_a_transition "creates a state without taking one"
      | (Same | Other), (None | Some _) when takes_state && mentions_state ->
          Overlooked
            "returns the state inside another type; add a wrapper returning \
             just the state to check it"
      | (Same | Other), (None | Some _) when takes_state ->
          Not_a_transition "a query"
      | (Same | Other), (None | Some _) ->
          Not_a_transition "does not use the state")
