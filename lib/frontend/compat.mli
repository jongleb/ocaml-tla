(** Everything that depends on the compiler version. Each supported version has
    one implementation of this interface in [compat/]. *)

(** Tuples with labels exist since 5.4 and are outside the subset. *)
type 'a tuple = Unlabeled of 'a list | Labeled of 'a list

val components : 'a tuple -> 'a list
val tuple_type : Types.type_expr -> Types.type_expr tuple option
val tuple_pattern : Typedtree.pattern -> Typedtree.pattern tuple option
val tuple_expression : Typedtree.expression -> Typedtree.expression tuple option
val tuple_syntax : Parsetree.expression -> Parsetree.expression tuple option
val alias_pattern : Typedtree.pattern -> (Typedtree.pattern * Ident.t) option

val record_pattern :
  Typedtree.pattern -> (string * Typedtree.pattern) list option

val record_expression :
  Typedtree.expression ->
  ((string * Typedtree.expression) list * Typedtree.expression option) option

val field_expression :
  Typedtree.expression -> (Typedtree.expression * string) option

val application :
  Typedtree.expression ->
  (Typedtree.expression
  * (Asttypes.arg_label * Typedtree.expression option) list)
  option

val local_open :
  Typedtree.expression ->
  (Typedtree.open_declaration * Typedtree.expression) option

val file_digest : string -> string

val negative_count : [ `Raises | `Counts_as_zero ]
(** What [List.take] and [List.drop] do with one. *)
