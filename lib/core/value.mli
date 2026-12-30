type t =
  | Unit
  | Bool of bool
  | Int of Safe_int.t
  | String of string
  | Opaque of string  (** Any value of the type with this name. *)
  | List of t list
  | Constructor of { type_name : string; name : string }
      (** Of a type with only constant constructors. *)
  | Tagged of { type_name : string; name : string; arguments : t list }
      (** Of a type in which some constructor carries data. *)
  | Tuple of t list
  | Record of (string * t) list  (** Fields in declaration order. *)
  | Set of t list  (** Sorted, without duplicates. *)
  | Map of (t * t) list  (** Sorted by key, without duplicate keys. *)

val to_ocaml : t -> string
val to_argument : t -> string
val to_json : t -> Yojson.Safe.t

val strings : t -> string list
(** Every string inside. *)
