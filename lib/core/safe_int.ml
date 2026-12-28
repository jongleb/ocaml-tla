type t = int

let minimum = -1_000_000
let maximum = 1_000_000
let zero = 0
let of_int n = if n < minimum || n > maximum then None else Some n
let add a b = of_int (a + b)
let subtract a b = of_int (a - b)
let negate a = -a
