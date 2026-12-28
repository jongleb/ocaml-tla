type severity = Error | Warning

type t = {
  severity : severity;
  code : string;  (** Stable machine-readable identifier. *)
  message : string;
  span : Span.t option;
  call_chain : string list;  (** From the entry point to the offending code. *)
}

val error : ?span:Span.t -> ?call_chain:string list -> string -> string -> t
val warning : ?span:Span.t -> string -> string -> t
val to_string : t -> string
val to_json : t -> Yojson.Safe.t
