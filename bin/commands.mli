(** The commands: each prints a report and returns the exit code. *)

open Ocaml_tla_frontend
open Ocaml_tla_tlc

type format = Text | Json

type selection = {
  file : string;
  module_path : string list;
  includes : string list;
  policies : Analysis.policy list;
  overrides : Analysis.override list;
  assumed_fair : Analysis.assumed_fair list;
  format : format;
}
(** The options shared by every command. *)

type backend = {
  timeout : float;
  jar : string option;
  retention : Checker.retention;
}

val inspect : selection -> int
val emit : selection -> string option -> int
val check : selection -> backend -> int
