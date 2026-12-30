(** Links names in typed trees to their implementations across units. *)

type world
(** Every unit of one analysis. *)

type t
(** One indexed unit. *)

type module_

type binding = private {
  owner : t;
  key : string;  (** Identity of the binding. *)
  qualified : string;
  definition : Typedtree.value_binding;
}

type value =
  | Binding of binding
  | Standard of string  (** A name exported by [Stdlib]. *)
  | Foreign of { unit_name : string; reason : string }
      (** Of a unit without an artifact. *)
  | Unresolved of string  (** Why there is no body to read. *)

type scope
(** Where a type expression or path is read from. *)

type declared_type = private {
  type_key : string;
  type_name : string;
  declaration : Types.type_declaration;
  declared_in : scope;
}

type collection_name = {
  application : string;  (** Identity of the functor application. *)
  label : string;
}

type collection = {
  made : collection_name;
  shape : shape;
  keys : Ocaml_tla_core.Ty.keys;
}
(** [Map.Make] or [Set.Make] applied to keys in their usual order. *)

and shape = Sets | Maps

type hidden = private {
  hidden_key : string;
  hidden_name : string;
  hidden_unit : string;  (** The unit that declares it. *)
}
(** One of the world's opaque types. *)

type type_target =
  | Declared of declared_type
  | Hidden of hidden
  | Predefined of string
  | Collected of collection
  | Unknown_type of string

type exception_ = private {
  exception_name : string;  (** Different for every exception of the world. *)
  inline : (Types.label_declaration list * scope) option;
      (** Its inline record. *)
}

type view = private {
  label : string;
  signature : Types.signature;
  scope : scope;
  self : module_;
}
(** A module as its users see it. *)

val world : Unit_store.t -> opaque:string list -> world
val opaque_met : world -> string list
val index : world -> Compiled_unit.t -> t
val unit_of : t -> Compiled_unit.t
val inside : t -> scope
val opaque_declared : scope -> string list
val scope_unit : scope -> Compiled_unit.t
val unit_view : t -> view
val submodule : view -> string -> view option
val marked_modules : t -> string list list
val value : scope -> Path.t -> value
val exception_ : scope -> Path.t -> (exception_, string) result
val exported_value : view -> string -> value
val type_ : scope -> Path.t -> type_target
val implementation_type : view -> string -> type_target
val exported_identity : view -> string -> string option
val hidden_identity : scope -> Path.t -> string option
val implementation_bindings : view -> binding list
val marked_types : view -> string list

val application : t -> Typedtree.module_expr -> (collection, string) result
(** What a functor application of the unit makes, or why it is unknown. *)
