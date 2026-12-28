open Ocaml_tla_core

type t = { ty : Ty.t; identity : string option }
(** The state type together with how users of the module see it. *)

val select : Program.view -> t

val init :
  Program.view ->
  t ->
  Program.binding list ->
  (string * Type_lowering.t) list ->
  Program.binding * Type_lowering.t
