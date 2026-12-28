(** Temporary projects and runs of the real executable. *)

type result = { code : int; stdout : string; stderr : string }

val executable : string
val within : (string -> 'a) -> 'a
val write : string -> string -> string -> unit
val compile : ?flags:string list -> string -> (string * string) list -> unit

val command :
  ?environment:(string * string) list ->
  directory:string ->
  string list ->
  result

val run :
  ?environment:(string * string) list ->
  directory:string ->
  string list ->
  result

val json : result -> string -> Yojson.Safe.t
