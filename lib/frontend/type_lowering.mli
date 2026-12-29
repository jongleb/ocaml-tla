open Ocaml_tla_core

type t = { scope : Program.scope; expression : Types.type_expr }
(** A type expression with the scope its paths belong to. *)

type instance = (int * Ty.t) list
(** What the type variables of a polymorphic definition stand for. *)

type arrows = { arguments : (Asttypes.arg_label * t) list; result : t }

val of_binding : Program.binding -> t
val lower : instance -> t -> (Ty.t, string) result
val target : Program.type_target -> (Ty.t, string) result
val arrows : t -> arrows
val instantiate : scheme:t -> outer:instance -> t -> instance
val state_occurrences : state:Ty.t -> identity:string option -> t -> t list

type match_ = Same | Other

val denotes : state:Ty.t -> t -> match_
val compare_state : state:Ty.t -> identity:string option -> t -> match_

(** What a returned type wraps, when it is one of the usual wrappers. *)
type carried =
  | Nothing
  | Product of t list
  | Maybe of t  (** An [option]. *)
  | Either of { ok : t; error : t }  (** A [result]. *)

val carried : t -> carried
val variables : rows:[ `Exact | `Open ] -> t -> [ `Monomorphic | `Polymorphic ]
val print : t -> string
