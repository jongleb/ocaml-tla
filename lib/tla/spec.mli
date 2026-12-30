(** A complete TLA+ specification with its mapping back to OCaml. *)

open Ocaml_tla_core

(** What a violated TLC invariant or action property means. *)
type check =
  | Holds of Model.property
  | Evaluates of Model.property  (** The predicate itself does not fail. *)
  | No_fault  (** No action or init has failed. *)

(** Whether states carry the diagnostic variable. *)
type fault_variable = Tracked | Absent

type t = private {
  model : Model.t;
  tla : string;
  cfg : string;
  map : Yojson.Safe.t;
  actions : (string * Model.action) list;  (** By TLA+ operator. *)
  checks : (string * check) list;  (** By TLA+ operator. *)
  fault_variable : fault_variable;
}

val no_fault : string
val of_model : Model.t -> t
