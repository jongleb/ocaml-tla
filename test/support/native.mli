(** Explores real OCaml functions without the translator. *)

type 's subject = {
  init : 's;
  actions : (string * ('s -> 's)) list;  (** Named as the CLI prints calls. *)
  properties : (string * ('s -> bool)) list;
  steps : (string * ('s -> 's -> bool)) list;
  show : 's -> string;
}

type packed = Subject : string * 's subject -> packed

(** How exploration ended. *)
type ending =
  | Safe
  | Broken_property of { depth : int; names : string list }
  | Broken_assertion of { depth : int }

type exploration = {
  states : string list;  (** Sorted. *)
  edges : (string * string * string) list;  (** Sorted (from, call, to). *)
  ending : ending;  (** The earliest failure. *)
}

val explore : 's subject -> exploration
