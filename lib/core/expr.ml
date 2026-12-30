type binder = { name : string; id : int }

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
  | Either of pattern * pattern

type comparison =
  | Less
  | Less_equal
  | Greater
  | Greater_equal
  | Equal
  | Different

type t = { desc : desc; ty : Ty.t; span : Span.t }

and desc =
  | Constant of Value.t
  | Variable of binder
  | Let of (pattern * t) list * t
  | If of t * t * t
  | Match of t * case list
  | Construct of { type_name : string; name : string; arguments : t list }
  | List of t list
  | Append of t * t
  | Length of t
  | Indices of t
  | Fold of {
      list : t;
      initial : t;
      accumulator : binder;
      item : binder;
      step : t;
    }
  | Items of t
  | Collect of t
  | Tuple of t list
  | Record of (string * t) list
  | Update of t * (string * t) list
  | Field of t * string
  | Add of Site.t * t * t
  | Subtract of Site.t * t * t
  | Negate of t
  | Compare of comparison * t * t
  | Not of t
  | And of t * t
  | Or of t * t
  | Call of string * t list
  | Raise of Site.t * t
  | Try of t * case list
  | Fail of Site.t

and case = { pattern : pattern; guard : t option; body : t }
