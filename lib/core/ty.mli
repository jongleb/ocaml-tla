type t =
  | Unit
  | Bool
  | Int
  | Variant of variant  (** Every constructor is constant. *)
  | Sum of sum
  | Option of t
  | Record of record
  | Tuple of t list

and variant = {
  variant_key : string;  (** Identity of the declaration. *)
  variant_name : string;
  constructors : string * string list;  (** Never empty. *)
}

and sum = {
  sum_key : string;  (** Identity of the declaration. *)
  sum_name : string;
  cases : case * case list;  (** Never empty. *)
}
(** A variant in which some constructor carries data. *)

and case = { case_name : string; payload : t list }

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
val key : t -> string
val option_name : string
val option_cases : t -> case list
val to_string : t -> string
val multiply : int -> int -> int
val cardinality : integers:cardinality -> t -> cardinality
val enumerate : integers:Value.t list -> t -> Value.t list
