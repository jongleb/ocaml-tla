(** How OCaml values look in TLA+ and in TLC's JSON traces. *)

open Ocaml_tla_core

val field_names : string list -> (string * string) list
val tag : type_name:string -> string -> string
val value : Value.t -> Syntax.t
val of_json : Ty.t -> Yojson.Safe.t -> (Value.t, string) result
