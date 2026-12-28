(** Runs lowered functions directly, one call at a time. *)

exception Ill_typed of string
(** The model breaks a typing rule that lowering guarantees. *)

val call :
  Model.func list -> string -> Value.t list -> (Value.t, Fault.t) result
