(** Checks TLC's counterexample against the lowered model and names its calls.
*)

open Ocaml_tla_core

(** Whether other calls lead to the same result. *)
type certainty = Only_call | One_of of int

type call =
  | Init
  | Action of {
      action : Model.action;
      arguments : Value.t list;
      decisions : (Model.choice * bool) list;  (** Those that matter. *)
      certainty : certainty;
    }

type outcome = Reached of Value.t | Failed of Fault.t
type step = { call : call; outcome : outcome }

type finding =
  | Property_violated of Model.property
  | Evaluation_failed of Fault.t

type witness = { finding : finding; steps : step list }

val run :
  Ocaml_tla_emit.Spec.t ->
  invariant:string ->
  Yojson.Safe.t ->
  (witness, string) result
