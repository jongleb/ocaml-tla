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

val all : Program.view -> (string * Type_lowering.t) list

val classify :
  State.t -> Annotation.role -> Program.value -> Type_lowering.t -> t
