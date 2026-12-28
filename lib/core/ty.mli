type t =
  | Unit
  | Bool
  | Int
  | Variant of variant
  | Record of record
  | Tuple of t list

and variant = {
  variant_key : string;  (** Identity of the declaration. *)
  variant_name : string;
  constructors : string * string list;  (** Never empty. *)
}

and record = {
  record_key : string;  (** Identity of the declaration. *)
  record_name : string;
  fields : (string * t) list;
}

(** How many values a type has. *)
type cardinality =
  | Finite of int  (** Saturates at [max_int]. *)
  | Needs_domain  (** The type contains an [int]. *)

val equal : t -> t -> bool
val to_string : t -> string
val multiply : int -> int -> int
val cardinality : t -> cardinality
val enumerate : t -> Value.t list
