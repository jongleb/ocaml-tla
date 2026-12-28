(** Finds and builds compiled artifacts of a trusted Dune workspace. *)

type t

val locate_unit : t -> string -> (string, string) result
val directories : t -> string list

val prepare :
  source:string ->
  extra:string list ->
  (t * string, Ocaml_tla_core.Diagnostic.t) result
