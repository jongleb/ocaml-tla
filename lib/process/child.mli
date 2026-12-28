(** Supervised child processes, started from an argv array. *)

type output = { stdout : string; stderr : string }

type outcome =
  | Exited of int * output
  | Signaled of output
  | Timed_out of output
  | Output_limit of output  (** The child was stopped for writing too much. *)
  | Not_started of string

val run :
  ?environment:string array ->
  directory:string ->
  timeout:float ->
  string list ->
  outcome
