(** Decides temporal properties on the explicit graph, without TLC. *)

open Ocaml_tla_core

val unfulfilled : Model.t -> (Model.property list, Fault.t) result
