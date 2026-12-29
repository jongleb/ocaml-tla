(** Translates typed definitions into model functions. *)

open Ocaml_tla_core

type t

val create : unit -> t
val callable : Program.binding -> Program.value
val parameter_names : Program.binding -> string option list
val entry : t -> Program.binding -> Type_lowering.t -> string

val transition :
  t -> Program.binding -> Type_lowering.t -> Successor.t -> string

val expression : t -> Program.scope -> string -> Typedtree.expression -> Expr.t

val choices : t -> string -> Model.choice list
(** Of the function with this id. *)

val functions : t -> Model.func list
val sites : t -> Site.t list
val source_names : t -> string list
val refutable : Typedtree.pattern -> [ `Irrefutable | `Refutable ]
