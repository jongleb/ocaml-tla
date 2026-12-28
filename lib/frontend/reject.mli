exception Rejected of Ocaml_tla_core.Diagnostic.t
(** The input cannot be modeled. Never escapes this library's entry points. *)

val fail :
  ?location:Location.t -> ?call_chain:string list -> string -> string -> 'a

val span : Location.t -> Ocaml_tla_core.Span.t
val relative : string -> string
