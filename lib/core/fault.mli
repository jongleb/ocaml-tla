type t =
  | At of Site.t
  | Unordered of Site.t * Site.t
      (** Siblings fail differently and OCaml leaves their order open. *)

val unordered_tag : string
val tag : t -> string
val merge : t -> t -> t
