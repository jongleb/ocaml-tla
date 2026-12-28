type func = {
  id : string;
  params : Expr.binder list;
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

val arguments : action -> Value.t list list
