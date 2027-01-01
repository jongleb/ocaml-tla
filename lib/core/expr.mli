type binder = { name : string; id : int  (** Unique within a model. *) }

type pattern =
  | Wildcard
  | Bind of binder
  | Boolean of bool
  | Integer of Safe_int.t
  | Text of string
  | Empty_list
  | Cons of pattern * pattern
  | Nullary of { type_name : string; name : string }
  | Tagged of { type_name : string; name : string; arguments : pattern list }
  | Components of pattern list
  | Fields of Ty.record * (string * pattern) list
  | Named of pattern * binder
  | Either of pattern * pattern  (** Both bind the same variables. *)

type comparison =
  | Less
  | Less_equal
  | Greater
  | Greater_equal
  | Equal
  | Different

type spelling = Trimmed | Lowercase | Uppercase | Capitalized | Uncapitalized

(** Both round toward zero. The divisor is never zero. *)
type division = Quotient | Remainder

type t = { desc : desc; ty : Ty.t; span : Span.t }

and desc =
  | Constant of Value.t
  | Variable of binder
  | Let of (pattern * t) list * t  (** Simultaneous, irrefutable bindings. *)
  | If of t * t * t
  | Match of t * case list  (** Total, tried in order. *)
  | Construct of { type_name : string; name : string; arguments : t list }
  | List of t list
  | Append of t * t
  | Length of t
  | Indices of t  (** The list [0; 1; ...] of this many integers. *)
  | Fold of {
      list : t;
      initial : t;
      accumulator : binder;
      item : binder;
      step : t;
    }
  | Items of t  (** The contents of a map or set, in order. *)
  | Collect of t  (** Builds one from a sorted list without repeated keys. *)
  | Tuple of t list
  | Record of (string * t) list
  | Update of t * (string * t) list
  | Field of t * string
  | Add of Site.t * t * t
  | Subtract of Site.t * t * t
  | Multiply of Site.t * t * t
  | Divide of division * t * t
  | Negate of t
  | Spell of spelling * t  (** The text written another way. *)
  | Compare of comparison * t * t
  | Not of t
  | And of t * t
  | Or of t * t
  | Call of string * t list
  | Raise of Site.t * t
  | Try of t * case list  (** Raises again what no case matches. *)
  | Fail of Site.t  (** Reaches a limit of the model. *)

and case = { pattern : pattern; guard : t option; body : t }

val spell : spelling -> string -> string
