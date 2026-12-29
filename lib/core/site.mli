type kind =
  | Assertion
  | Range  (** An integer beyond what the model counts. *)
  | Items  (** A list with more items than the model has choices for. *)

type t = {
  tag : string;  (** Unique and stable within a model. *)
  kind : kind;
  owner : string;  (** The function containing the site. *)
  span : Span.t;
}
(** A source position whose evaluation can fail. *)
