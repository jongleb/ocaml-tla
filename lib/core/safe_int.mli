type t = private int
(** An integer inside the checked range. *)

val minimum : int
val maximum : int
val zero : t
val of_int : int -> t option
val add : t -> t -> t option
val subtract : t -> t -> t option
val multiply : t -> t -> t option
val quotient : t -> t -> t option
val remainder : t -> t -> t option
val negate : t -> t
