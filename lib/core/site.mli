type kind = Assertion | Range

type t = {
  tag : string;  (** Unique and stable within a model. *)
  kind : kind;
  owner : string;  (** The function containing the site. *)
  span : Span.t;
}
(** A source position whose evaluation can fail. *)
