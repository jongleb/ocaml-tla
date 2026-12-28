type t = { count : int }

let init = { count = 0 }

let increment s =
  if s.count < 3 then { count = s.count + 1 } else s

let[@tla.invariant] small s = s.count <= 3
