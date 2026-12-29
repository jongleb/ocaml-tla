(** What a command found. *)

open Ocaml_tla_core

type status =
  | Ok
  | Violation
  | Invalid_model
  | Tool_error
  | Inconclusive
  | Inspected
  | Emitted

type input = Source | Artifact

type t = {
  status : status;
  input : input;
  analysis : Ocaml_tla_frontend.Analysis.t option;
  diagnostics : Diagnostic.t list;
  run : Ocaml_tla_tlc.Checker.run option;
  witness : Ocaml_tla_tlc.Replay.witness option;
}

type assumption = {
  kind : string;
  description : string;
  details : (string * Yojson.Safe.t) list;
}
(** One fact the result depends on. *)

val exit_code : status -> int
val values_text : Value.t list -> string
val assumptions : t -> assumption list
val fault_text : Fault.t -> string
val extent_text : Model.extent -> string option
val call_text : Ocaml_tla_tlc.Replay.call -> string
