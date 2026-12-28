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

module Orders = struct
  type payment = Cash | Card of bool
  type status = Draft | Paid of payment * int | Refunded of int option
  type t = { status : status; previous : status option }

  let init = { status = Draft; previous = None }
  let[@tla.ignore] move s status = { status; previous = Some s.status }

  let pay s payment =
    match s with
    | { status = Draft; _ } -> move s (Paid (payment, 2))
    | { status = Paid (Card true, n); previous = Some Draft } ->
        move s (Paid (payment, n - 3))
    | _ -> s

  let refund s how =
    match (s.status, how) with
    | Paid (Cash, n), Some (Card _) -> move s (Refunded (Some n))
    | Paid (_, _), None -> move s (Refunded None)
    | _, _ -> s

  let[@tla.invariant] positive s =
    match s.status with Paid (_, n) -> n > 0 | _ -> true
end

module Mixed_payloads = struct
  type event = Number of int | Flag of bool | Pair of (int * bool) | Two of int * bool
  type t = { event : event; nested : bool option option }

  let init = { event = Number 1; nested = None }

  let step s =
    match s.event with
    | Number n -> { event = Flag (n = 1); nested = Some None }
    | Flag on -> { event = Pair (-1, on); nested = Some (Some on) }
    | Pair pair -> let n, on = pair in { s with event = Two (n, on) }
    | Two (n, on) -> if on then { s with event = Number (n + 1) } else init

  let[@tla.invariant] distinct s =
    s.event <> Flag false || s.event = Number 0 || s.nested = Some None
end

module Options = struct
  type box = Box of int
  type t = int option

  let get default = function Some x -> x | None -> default
  let init : t = None

  let next (s : t) : t =
    let (Box n) = Box (get 0 s) in
    if get false (Some (n < 3)) then Some (n + 1) else None

  let[@tla.invariant] small (s : t) = get 0 s < 3
end

module Alternatives = struct
  type side = Left of int * bool | Right of bool * int
  type t = Empty | One of side | Many of side * int option | Closed

  let init = Empty
  let amount (Left (n, _) | Right (_, n)) = n

  let next s =
    match s with
    | Empty | Many (_, (None | Some 0)) -> One (Left (2, true))
    | One (Left (n, true) | Right (true, n)) -> Many (Right (false, n), Some (n - 1))
    | One (Left (n, false)) -> Many (Left (n, false), None)
    | Many ((Left (n, on) | Right (on, n)), Some (1 | -1)) ->
        let (Left (m, _) | Right (_, m)) = Right (on, n + 1) in
        if on || m = 3 then One (Right (true, m - 3)) else Closed
    | Many (side, Some _) -> One (Left (amount side, false))
    | One _ | Closed -> s

  let close s = match s with One (Left (2, _)) | Closed -> Closed | _ -> s

  let[@tla.invariant] bounded = function
    | Empty | Closed -> true
    | One side | Many (side, _) -> amount side < 3
end

module Guards = struct
  type level = Low of int | High of int
  type t = { level : level; steps : int * int }
  type change = Up of int | Jump of (int * bool) option

  let fst_of (a, _) = a
  let init = { level = Low 0; steps = (0, 0) }

  let next s =
    match s with
    | { level = Low n as same; steps = (a, b) as steps } when n + 1 < a + b ->
        { level = (if n = 0 then High a else same); steps = (b, fst_of steps) }
    | { level = (Low n | High n) as level; steps = a, _ } when n < 2 && a < 3 ->
        { level = (match level with Low _ -> High (n + 1) | High _ -> Low (n + 1));
          steps = (a + 1, n) }
    | { level = High n; _ } when n = 2 -> { s with level = Low 0 }
    | _ -> s

  let[@tla.ignore] tight n = match n with n when 1_000_000 + n > 0 -> n | _ -> 0

  let change s (how : change) =
    match how with
    | Up n when n < 0 -> { s with level = High (tight n) }
    | Up n -> { s with level = Low n }
    | Jump (Some (n, true)) when n > 0 -> { s with steps = (n, 0) }
    | Jump _ -> s
  [@@tla.domain ("how", [ -1; 0; 2 ])]

  let[@tla.invariant] low s = match s.level with High n when n > 1 -> false | _ -> true
end
