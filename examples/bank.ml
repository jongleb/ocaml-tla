type t = { balance : int; frozen : bool }
type amount = Ten | Twenty | Fifty

let init = { balance = 100; frozen = false }
let balance s = s.balance
let is_frozen s = s.frozen

let value = function
  | Ten -> 10
  | Twenty -> 20
  | Fifty -> 50

let withdraw s amount =
  let n = value amount in
  if s.frozen || s.balance <= 0 then s
  else { s with balance = s.balance - n }

let freeze s = { s with frozen = true }
let unfreeze s = { s with frozen = false }
