type t
type amount = Ten | Twenty | Fifty

val init : t
val balance : t -> int
val is_frozen : t -> bool
val withdraw : t -> amount -> t
val freeze : t -> t
val unfreeze : t -> t
