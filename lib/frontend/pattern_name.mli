(** The variable a pattern consists of; [(x : t)] counts as [x]. *)

val of_pattern : 'k Typedtree.general_pattern -> Ident.t option
