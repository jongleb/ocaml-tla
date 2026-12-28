(** What running a unit at program start does. *)

val check :
  Program.world -> init:Program.binding option -> Compiled_unit.t -> unit
