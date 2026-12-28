(** How one exported value takes part in the model. *)
type t =
  | Transition of Program.binding * Type_lowering.t * Type_lowering.arrows
  | Not_a_transition of string
  | Overlooked of string  (** Leaves out behavior the user may expect. *)
  | Suspicious of string  (** Not a transition, but looks close to one. *)

val all : Program.view -> (string * Type_lowering.t) list

val classify :
  State.t -> Annotation.role -> Program.value -> Type_lowering.t -> t
