(** The output of [dune describe workspace --lang 0.1 --with-deps]. *)

type source_module = {
  name : string;
  implementation : string option;
  artifact : string option;  (** Relative to the workspace root. *)
  dependencies : string list;
}

type stanza = {
  uid : string option;
  requires : string list;
  modules : source_module list;
  include_directories : string list;
}

val parse : string -> stanza list
