type t =
  | Unit
  | Bool
  | Int
  | String  (** Opaque: compared only. *)
  | Float  (** Opaque: never looked at. *)
  | Exception  (** Open: any module can add constructors. *)
  | Opaque of opaque
  | List of t
  | Variant of variant  (** Every constructor is constant. *)
  | Sum of sum
  | Option of t
  | Result of { ok : t; error : t }
  | Row of case * case list  (** A polymorphic variant, sorted by tag. *)
  | Record of record
  | Tuple of t list
  | Collection of collection

and opaque = {
  opaque_key : string;  (** Identity of the declaration. *)
  opaque_name : string;
  opaque_unit : string;  (** The unit that declares it. *)
}
(** A type whose values are stored and passed on, but never looked at. *)

and variant = {
  variant_key : string;  (** Identity of the declaration. *)
  variant_name : string;
  constructors : string * string list;  (** Never empty. *)
}

and sum = {
  sum_key : string;  (** Identity of the declaration. *)
  sum_name : string;
  cases : (case * case list) Lazy.t;
      (** Never empty. May lead back to this type. *)
}
(** A variant in which some constructor carries data. *)

and case = { case_name : string; payload : t list }

and record = {
  record_key : string;  (** Identity of the declaration. *)
  record_name : string;
  fields : (string * t) list Lazy.t;  (** May lead back to this type. *)
}

and collection = {
  collection_key : string;  (** Identity of the functor application. *)
  collection_name : string;
  keys : keys;
  holds : holds;
}
(** A map or a set of the standard library. *)

and keys = Integer_keys | String_keys
and holds = Elements | Bindings of t

(** What gives a type more values than can be listed. *)
type source = Integers | Strings | Lists | Recursion | Hidden

val equal : t -> t -> bool
val key : t -> string
val exception_name : string
val option_name : string
val option_cases : t -> case list
val row_name : string
val row_case : string -> t list -> case
val result_name : string
val result_cases : ok:t -> error:t -> case list
val to_string : t -> string
val multiply : int -> int -> int

val sources : t -> source list
(** Without duplicates; empty when every value can be listed. *)

val size : count:(source -> int) -> t -> int
(** Saturates at [max_int]. Endless when [sources] has [Recursion]. *)

val enumerate : values:(source -> Value.t list) -> t -> Value.t list
(** Endless when [sources] has [Recursion]. *)

val hidden_part : t -> string option
(** The first [Float], [Exception] or [Opaque] type inside, by name. *)

val exception_part : t -> string option

val collection_part : t -> string option
(** The first map or set inside, by name. *)

val key_type : keys -> t

val item : collection -> t
(** An element, or a pair of a key and its value. *)
