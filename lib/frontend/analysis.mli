(** Selects a model in compiled code and translates it. *)

open Ocaml_tla_core

type override = {
  action : string;
  parameter : string;
  values : Annotation.literal list;
}

type policy = { path : string list; scope : Model.scope }
(** A property named from outside; the path starts with the unit. *)

type assumed_fair = { action : string; strength : Model.fairness }
(** An action that is fair by request, not by attribute. *)

type request = {
  unit : Compiled_unit.t;
  store : Unit_store.t;
  module_path : string list;  (** Empty when no module was requested. *)
  policies : policy list;
  overrides : override list;
  assumed_fair : assumed_fair list;
  locate_unit : string -> (string, string) result;
      (** From the name in the source to the compiled unit's name. *)
}

type domain = Values of Value.t list | Missing of string
type parameter = { name : string; type_name : string; domain : domain }

type action = {
  action_name : string;
  parameters : parameter list;
  fairness : Model.fairness option;
  action_span : Span.t;
}

type exclusion = { export : string; reason : string }

type startup = { started : string; reason : string }
(** A unit whose start is trusted, and why it is not shown to be harmless. *)

type artifact = { unit_name : string; path : string }

type t = {
  root : string;
  artifacts : artifact list;
  state : Ty.t option;
  init : (string * Span.t) option;
  actions : action list;
  properties : Model.property list;
  excluded : exclusion list;
  dependencies : string list;  (** Private definitions the model relies on. *)
  opaque : string list;  (** Types taken as opaque, by name. *)
  trusted : startup list;
  diagnostics : Diagnostic.t list;
  assertions : Site.t list;
  choices : Model.choice list;  (** One for each place in the source. *)
  model : Model.t option;  (** Absent when any diagnostic is an error. *)
}

val run : request -> (t, Diagnostic.t) result
val checkable : t -> (Model.t, Diagnostic.t list) result
