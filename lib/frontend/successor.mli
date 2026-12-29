(** Where the result of an action holds the next state. *)

type t =
  | Whole
  | Component of { position : int; holds : t }  (** Of a tuple. *)
  | Some_of of t  (** [None] keeps the state. *)
  | Ok_of of t  (** [Error] keeps the state. *)

val find : State.t -> Type_lowering.t -> t option
