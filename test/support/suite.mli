(** A minimal parallel test runner. *)

type test

val test : string -> (unit -> unit) -> test
val fail : ('a, unit, string, 'b) format4 -> 'a
val equal : string -> expected:string -> string -> unit
val contains : string -> part:string -> unit
val run : jobs:int -> test list -> unit
