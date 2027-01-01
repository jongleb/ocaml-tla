(** The [tla.*] attributes of one declaration. *)

type literal = Number of int | Text of string

type role =
  | Automatic
  | Action
  | Property of Ocaml_tla_core.Model.scope
  | Init
  | Ignored

type domain = {
  parameter : string;
  values : Ocaml_tla_core.Value.t list;  (** Never empty, no duplicates. *)
  location : Location.t option;  (** [None] for the command line. *)
}

type fairness = {
  strength : Ocaml_tla_core.Model.fairness;
  marked_at : Location.t;
}

type binding = {
  role : role;
  domains : domain list;
  fairness : fairness option;
}

type mark = Marked | Unmarked

type opaque = { type_name : string; declared_at : Location.t }
(** One [[@@@tla.opaque: Module.type]]. *)

(** How it is known that starting the units a model uses is harmless. *)
type startup = Proven | Trusted  (** [[@@@tla.trust_startup]]. *)

val binding : Parsetree.attributes -> binding
val state : Parsetree.attributes -> mark
val model : Parsetree.attributes -> mark

type decision =
  | Decided
  | Either of { items : int }
      (** Taken as true and as false, in lists for up to so many items. *)

val either : Typedtree.expression -> decision
val opaques : Compiled_unit.t -> opaque list
val startup : Compiled_unit.t -> startup

val checked_values :
  ?location:Location.t -> string -> literal list -> Ocaml_tla_core.Value.t list

val reject_misplaced : Compiled_unit.t -> unit
