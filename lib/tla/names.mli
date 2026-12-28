type t
(** Legal, distinct TLA+ identifiers. *)

val create : unit -> t
val fresh : t -> string -> string
val sanitize : string -> string
