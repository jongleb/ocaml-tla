(** Which evaluations of the expression a choice stands for. *)
type extent =
  | Once of { items : int }
      (** Inside a list function, for up to so many items. *)
  | Item of int  (** Counted from 1. *)
  | Item_from_end of int

type choice = {
  binder : Expr.binder;
  text : string;
  extent : extent;
  span : Span.t;
}
(** A boolean the model is free to pick, in place of the expression [text]. *)

type func = {
  id : string;
  params : Expr.binder list;
  choices : choice list;  (** Passed after the parameters. *)
  cycle : Site.t option;
      (** Shared by the functions that call each other in a circle; fails when
          the calls between them nest too deep. *)
  body : Expr.t;
  span : Span.t;
}

val deepest : int
(** How many calls within a circle may be waiting for the last one. *)

type parameter = {
  name : string;
  ty : Ty.t;
  domain : Value.t list;  (** Never empty, without duplicates. *)
}

(** What is assumed about calls to an action that can change the state. *)
type fairness =
  | Weak  (** They come, unless at some point they can no longer change it. *)
  | Strong  (** They come, if they can change it again and again. *)

type action = {
  name : string;
  func : string;
  parameters : parameter list;
  fairness : fairness option;
  span : Span.t;
}

(** What a property is asked about. *)
type scope =
  | Every_state
  | Every_step  (** A call that changes the state; the state before is first. *)
  | Eventually  (** Some state from [init] on. *)
  | Leads_to  (** Two answers: after the first holds, the second will. *)

type property = { name : string; func : string; scope : scope; span : Span.t }

type t = {
  root : string;
  state : Ty.t;
  init : string;  (** A function without parameters. *)
  init_span : Span.t;
  actions : action list;
  properties : property list;
  functions : func list;
      (** Callees come before callers, except in a circle. *)
  sites : Site.t list;
}

val scope_name : scope -> string
val temporal : property list -> property list

type input = { arguments : Value.t list; decisions : bool list }
(** One way to take an action; decisions are in the order of its choices. *)

val choices : t -> action -> choice list
val inputs : t -> action -> input list
val values : input -> Value.t list
