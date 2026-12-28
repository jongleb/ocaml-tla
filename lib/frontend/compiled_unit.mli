type t = private {
  name : string;
  display_name : string;  (** [Lib.Mod] for [Lib__Mod]. *)
  artifact : string;
  structure : Typedtree.structure;
  public : Types.signature;  (** What the unit's interface exports. *)
  interface_digest : Digest.t;
  imports : (string * Digest.t) list;
  assertions : assertions;
}
(** One compilation unit read from its implementation [.cmt]. *)

and assertions = Enabled | Disabled

val load : string -> t
