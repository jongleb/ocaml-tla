module Swap = struct
  type t = { left : int; right : int }

  let init = { left = 1; right = 2 }
  let swap s = { s with left = s.right; right = s.left }
  let rebuild { left; right } = { left = right; right = left }
  let[@tla.invariant] sum s = s.left + s.right = 3
end

module Shadow = struct
  type t = int

  let init : t = 0

  let step (x : t) : t =
    let x = x + 1 in
    let y = let x = x + 1 in x + 1 in
    let x = y - x in
    if x = 2 && y < 9 then y else 0

  let[@tla.invariant] small (x : t) = x < 9
end

module Operators = struct
  type t = { n : int }

  let ( + ) a b = a - b
  let init = { n = 3 }
  let decrease s = if s.n > 0 then { n = s.n + 1 } else s
  let[@tla.invariant] bounded s = s.n <= 3 && s.n >= 0
end

module Products = struct
  type color = Red | Green
  type cell = { color : color; on : bool }
  type t = { cell : cell; pair : bool * color; idle : unit }

  let init = { cell = { color = Red; on = false }; pair = (false, Green); idle = () }
  let paint s cell = { s with cell }
  let mix s (flag, color) = { s with pair = (flag, color) }

  let turn s =
    match (s.cell, s.pair) with
    | { on = true; color = Red }, (_, Green) -> init
    | { color; on = _ }, (true, other) ->
        { s with cell = { color = other; on = s.cell = { color; on = true } } }
    | _, (false, _) -> s

  let wait (s : t) () = s
  let[@tla.invariant] idle_forever s = s.idle = ()
end

module Lazy_branches = struct
  type t = { n : int }

  let init = { n = 1_000_000 }

  let skip s =
    if s.n = 0 || s.n < 1 then { n = s.n + 1 }
    else if s.n > 0 && not (s.n = 0) then { n = 0 }
    else s

  let[@tla.invariant] fits s = s.n >= 0
end

module Quiet = struct
  type t = bool

  let init : t = true
  let noop (s : t) : t = s
  let same (s : t) : t = if s then s else s
  let[@tla.invariant] always (_ : t) = true
end

module Guarded = struct
  type t = { n : int }

  let init = { n = 0 }

  let push s =
    assert (s.n < 2);
    { n = s.n + 1 }
end

module Safe_assert = struct
  type t = On | Off

  let init = On
  let flip = function On -> Off | Off -> On

  let check s =
    assert (s = On || s = Off);
    s
end

module False_start = struct
  type t = { n : int }

  let init = { n = 1 }
  let keep s = { n = s.n }
  let[@tla.invariant] fine s = s.n > 0
  let[@tla.invariant] zero s = s.n = 0
end

module Polymorphic_helper = struct
  type t = { a : int; b : bool }

  let first (x, _) = x
  let init = { a = 0; b = false }
  let next s = { a = first ((if s.b then 1 else 0), s); b = first (not s.b, 1) }
  let[@tla.invariant] small s = s.a < 2
end
