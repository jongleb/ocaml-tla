(** Every module that is checked against its own native behavior. *)

type t = {
  artifact : string;  (** Relative to the build context. *)
  module_name : string option;
  policy : string option;
  native : Test_support.Native.packed;
}

val all : t list
