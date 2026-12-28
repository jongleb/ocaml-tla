(** The [tla.*] attributes of one declaration. *)

type literal = Number of int | Text of string
type role = Automatic | Action | Invariant | Init | Ignored

type domain = {
  parameter : string;
  values : Ocaml_tla_core.Value.t list;  (** Never empty, no duplicates. *)
  location : Location.t option;  (** [None] for the command line. *)
}

type binding = { role : role; domains : domain list }
type mark = Marked | Unmarked

val binding : Parsetree.attributes -> binding
val state : Parsetree.attributes -> mark
val model : Parsetree.attributes -> mark

val checked_values :
  ?location:Location.t -> string -> literal list -> Ocaml_tla_core.Value.t list

val reject_misplaced : Compiled_unit.t -> unit
