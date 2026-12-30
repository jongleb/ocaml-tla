(** What running a unit at program start does. *)

type verdict =
  | Harmless
  | Unproven of { location : Location.t; reason : string }

val check :
  Program.world -> init:Program.binding option -> Compiled_unit.t -> verdict
