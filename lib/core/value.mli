type t =
  | Unit
  | Bool of bool
  | Int of Safe_int.t
  | Constructor of { type_name : string; name : string }
  | Tuple of t list
  | Record of (string * t) list  (** Fields in declaration order. *)

val to_ocaml : t -> string
val to_argument : t -> string
val to_json : t -> Yojson.Safe.t
