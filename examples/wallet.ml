module Wallet = struct
  type t = { balance : int }
  let init = { balance = 100 }

  let withdraw s amount =
    if s.balance < amount then s
    else { balance = s.balance - amount }
  [@@tla.domain ("amount", [10; 20; 50])]

  let[@tla.invariant] non_negative s = s.balance >= 0
end
