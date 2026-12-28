(** Runs TLC on a specification in a private directory. *)

type retention = Keep | Remove

type settings = {
  jar : string;
  timeout : float;  (** Seconds. *)
  retention : retention;
}

type run = {
  version : string option;
  statistics : Messages.statistics option;
  depth : int option;
  kept : string option;  (** The directory, with {!Keep}. *)
}

type verdict =
  | Completed
  | Found of Replay.witness
  | Timed_out
  | Exhausted of string
  | Broken of string

val check : settings -> Ocaml_tla_emit.Spec.t -> verdict * run
