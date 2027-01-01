(** The structured output of [tlc2.TLC -tool]. *)

type severity = Information | Error | Tool_bug | Warning | State
type message = { code : int; severity : severity; body : string }
type statistics = { generated : int; distinct : int; queued : int }

(** How the run ended, read from message codes and the exit status. *)
type ending =
  | Completed of statistics
  | Violated of {
      checks : string * string list;
          (** The TLA+ operators; TLC may blame several temporal ones. *)
      statistics : statistics option;
    }
  | Exhausted of string
  | Broken of string

val parse : string -> (message list, string) result
val version : message list -> string option
val depth : message list -> int option
val ending : exit_code:int -> message list -> ending
