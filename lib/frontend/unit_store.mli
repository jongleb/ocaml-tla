type t
(** Finds compilation units by name and keeps the ones already read. *)

val create : string list -> t
val add : t -> Compiled_unit.t -> unit
val find : t -> from:Compiled_unit.t option -> string -> Compiled_unit.t option
val exists : t -> string -> [ `Present | `Absent ]
val loaded : t -> Compiled_unit.t list
