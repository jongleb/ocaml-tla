(** The same exploration, run on the translated model. *)

val load :
  artifact:string -> ?policy:string -> string option -> Ocaml_tla_core.Model.t

val explore : Ocaml_tla_core.Model.t -> Native.exploration
