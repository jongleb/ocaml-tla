type t = {
  file : string;
  start_line : int;
  start_column : int;
  end_line : int;
  end_column : int;
}
(** A source range: lines count from 1, columns count bytes from 0. *)

val to_string : t -> string
val to_json : t -> Yojson.Safe.t
