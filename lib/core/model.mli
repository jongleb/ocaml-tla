type choice = { binder : Expr.binder; text : string; span : Span.t }
(** A boolean the model is free to pick, in place of the expression [text]. *)

type func = {
  id : string;
  params : Expr.binder list;
  choices : choice list;  (** Passed after the parameters. *)
  body : Expr.t;
  span : Span.t;
}

type parameter = {
  name : string;
  ty : Ty.t;
  domain : Value.t list;  (** Never empty, without duplicates. *)
}

type action = {
  name : string;
  func : string;
  parameters : parameter list;
  span : Span.t;
}

type property = { name : string; func : string; span : Span.t }

type t = {
  root : string;
  state : Ty.t;
  init : string;  (** A function without parameters. *)
  init_span : Span.t;
  actions : action list;
  properties : property list;
  functions : func list;  (** Callees come before callers. *)
  sites : Site.t list;
}

type input = { arguments : Value.t list; decisions : bool list }
(** One way to take an action; decisions are in the order of its choices. *)

val choices : t -> action -> choice list
val inputs : t -> action -> input list
val values : input -> Value.t list
