(** The TLA+ expressions the emitter needs, printed fully parenthesized. *)
type t =
  | Name of string
  | Integer of int
  | Text of string
  | Truth of bool
  | Let of (string * t) list * t
  | If of t * t * t
  | Infix of string * t * t
  | Prefix of string * t
  | Apply of string * t list
  | Sequence of t list
  | Record of (string * t) list
  | Except of t * (string * t) list
  | Member of t * string
  | Item of t * int  (** Counted from 1. *)
  | At of t * t
  | Iterate of { name : string; index : string; last : t; body : t }
      (** The value at [last] of a function defined by recursion from 0. *)
  | Set of t list
  | Function of { index : string; domain : t; body : t }
  | Exists of (string * t) list * t
  | Always of { action : t; unless_same : t }
      (** Holds for every step that changes the variables. *)
  | Fair of {
      strength : Ocaml_tla_core.Model.fairness;
      action : t;
      unless_same : t;
    }

val print : Format.formatter -> t -> unit
