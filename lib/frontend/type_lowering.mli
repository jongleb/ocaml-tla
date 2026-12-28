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

val compare_state : state:Ty.t -> identity:string option -> t -> match_
val variables : t -> [ `Monomorphic | `Polymorphic ]
val print : t -> string
