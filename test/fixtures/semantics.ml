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

module Library = struct
  type item = Book of string | Film of string | Nothing
  type 'a loan = Out | Back of 'a
  type 'a shelf = Open of { visits : int; warned : bool; loans : (item * 'a loan) list } | Closed

  let opened = Open { visits = 0; warned = false; loans = [] }

  let borrow shelf item =
    match shelf with
    | Closed | Open { visits = 4; _ } -> Closed
    | Open shelf -> (
        let visits = shelf.visits + 1 in
        let warn loans = if shelf.warned then Closed else Open { visits; warned = true; loans } in
        match (item, List.assoc_opt item shelf.loans) with
        | Nothing, _ -> Open { shelf with visits }
        | Film "\"b\\%\n\xc3\xa9", None -> warn []
        | _, Some (Back _) -> warn (List.remove_assoc item shelf.loans)
        | _, Some Out -> Open { shelf with visits; loans = [] }
        | _, None -> Open { shelf with visits; loans = (item, Out) :: shelf.loans })

  type t = { shelf : bool shelf; last : bool loan option }

  let init = { shelf = opened; last = None }
  let take s item = { shelf = borrow s.shelf item; last = None }
  [@@tla.domain ("item", [ "a"; "\"b\\%\n\xc3\xa9" ])]

  let return s (damaged : bool) =
    match s.shelf with
    | Closed -> s
    | Open shelf ->
        let loans = List.map (fun (item, _) -> (item, Back damaged)) shelf.loans in
        { shelf = Open { shelf with loans }; last = Option.map snd (List.find_opt (fun (item, _) -> item <> Book "a") loans) }

  let[@tla.invariant] intact s = s.last <> Some (Back true)
end

module Queue = struct
  type t = { items : (int * string) list; note : string option; sum : int }

  let init = { items = []; note = None; sum = 0 }
  let push s name =
    if List.length s.items >= 3 then s
    else { s with items = s.items @ [ (1 + List.length s.items, name) ] }
  [@@tla.domain ("name", [ "x"; "y" ])]

  let drop s = match s.items with [] | [ _ ] -> { s with items = [] } | _ :: rest -> { s with items = rest }

  let measure s =
    let total ~from = List.fold_left (fun reached (n, _) -> reached + n) from in
    let named name = List.filter (fun (_, other) -> String.equal name other) s.items in
    let weight = total ~from:0 (named "x") - total ~from:0 (List.rev (named "y")) in
    { s with
      sum = max (-2) (min weight 3);
      note = Option.map (fun (_, name) -> name) (List.find_opt (fun (n, _) -> n > 1) s.items) }

  let shuffle s =
    let has key = List.mem_assoc key s.items in
    if has 1 && List.exists (fun (n, name) -> n = 2 && name = "y") s.items then
      { s with items = List.remove_assoc 1 (List.rev s.items) }
    else
      { s with
        items =
          List.filter_map
            (fun (n, name) -> if n < 3 then Some (n, name) else None)
            (List.fold_right (fun item rest -> item :: rest) s.items []);
        note = Some (Option.fold ~none:"none" ~some:(fun name -> name) s.note) }

  let checked s =
    let above limit (n, _) = assert (n < 4); n > limit in
    if List.for_all (above 0) s.items && not (List.exists (above 2) s.items) then s
    else { s with sum = Option.value (Option.bind s.note (fun name -> if name = "x" then Some 1 else None)) ~default:0;
           items = List.concat_map (fun (n, name) -> if n = 2 then [] else [ (n, name) ]) s.items }

  let[@tla.invariant] small s = s.sum < 3 || List.mem (2, "y") s.items || fst (s.sum, s.note) = 3
end

module Overflowing = struct
  type t = { items : int list }

  let init = { items = [ 0; 1 ] }
  let grow s = { items = List.map (fun n -> assert (n < 3); n + 1) s.items }
  let none s = { items = List.map (fun n -> assert (n > 5); n) (List.filter (fun n -> n > 5) s.items) }
end

module Arithmetic = struct
  type t = { a : int; b : int; quotient : int; rest : int; seen : string }

  let init = { a = -7; b = -3; quotient = 0; rest = 0; seen = "" }
  let wider s = { init with a = (if s.a = 7 then -7 else succ s.a); b = s.b }
  let other s = { init with a = s.a; b = (if s.b = 3 then -3 else Int.add s.b 1) }

  let divide s =
    match (s.a / s.b, s.a mod s.b) with
    | quotient, rest -> { s with quotient; rest; seen = "divided" }
    | exception Division_by_zero -> { s with seen = "zero" }

  let named s =
    try { s with quotient = Int.div (pred s.a) s.b; rest = Int.rem (Int.sub s.a 1) s.b; seen = "named" }
    with Division_by_zero -> { s with seen = "named zero" }

  let fixed s = { s with quotient = s.a * 1000 / -3; rest = -s.a mod 4; seen = "fixed" }
  let multiply s = { s with quotient = s.a * s.b; rest = Int.mul (s.a * 142_857) (-1); seen = "multiplied" }

  let first s =
    try { s with quotient = (if s.a > 0 then failwith "first" else s.a) / 0 } with
    | Failure seen -> { s with seen }
    | Division_by_zero -> { s with seen = "second" }

  let[@tla.invariant] whole s = s.seen <> "divided" || (s.b * s.quotient) + s.rest = s.a
  let[@tla.invariant] small s = s.seen <> "multiplied" || s.quotient < 22
end

module Backoff = struct
  type plan = { attempt : int; after : float }
  type t = { plans : plan list; last : float option }

  let init = { plans = []; last = None }
  let pause attempt = Float.min 10. (0.25 *. (2. ** float_of_int (max 0 (attempt - 1))))

  let retry s =
    let attempt = 1 + List.length s.plans in
    if attempt > 3 then s else { s with plans = s.plans @ [ { attempt; after = pause attempt } ] }

  let fire s =
    match s.plans with
    | [] -> { s with last = None }
    | { attempt; after } :: plans -> { plans; last = (if attempt = 2 then Some (max after infinity) else None) }

  let strict s = { s with last = Some (float_of_int (assert (List.length s.plans < 3); 1)) }
  let[@tla.invariant] short s = List.length s.plans < 3 || Option.is_none s.last
end

module Till = struct
  type coin = Small | Big
  type refusal = Short of int | Shut
  type t = { cash : int; shut : bool; last : (int, refusal) result }
  type toggled = t * bool

  let init = { cash = 0; shut = false; last = Ok 0 }
  let worth = function Small -> 1 | Big -> 2
  let add s coin = if s.shut || s.cash > 2 then None else Some { s with cash = s.cash + worth coin }

  let take s coin =
    match s with
    | { shut = true; _ } -> Error Shut
    | { cash; _ } when cash < worth coin -> Error (Short (worth coin - cash))
    | { cash; _ } -> Ok ({ s with cash = cash - worth coin }, worth coin)

  let toggle s : toggled = ({ s with shut = not s.shut }, s.shut)

  let remember s coin =
    let left = Result.map (fun (after, _) -> after.cash) (take s coin) in
    (left, { s with last = left })

  let settle s =
    let checked = Result.bind s.last (fun n -> if n = 1 then Error (Short 0) else Result.ok (n + 1)) in
    let known = Result.map_error (function Shut -> Short 1 | Short n -> Short n) checked in
    if Result.is_ok known && Option.is_some (Result.to_option s.last) then
      Some (Some { s with last = Option.to_result ~none:Shut (Some (min 2 (Result.value known ~default:0))) })
    else if Result.is_error s.last then None
    else Some (if Result.fold ~ok:(fun n -> n > 0) ~error:(fun _ -> false) s.last then Some { s with last = Result.error Shut } else None)

  let audit s = (s, assert (s.cash < 4))
  let[@tla.invariant] paid s = s.last <> Error (Short 2) || s.cash < 3
end

module Parcel = struct
  type place = [ `Depot | `Road of int | `Home ]
  type delay = [ `Late | `Lost of int ]
  type t = { place : place; tries : int; last : (int, [ delay | `Closed ]) result }

  let init = { place = `Depot; tries = 0; last = Ok 0 }
  let ( let* ) = Result.bind
  let ( let+ ) result f = match result with Ok value -> Ok (f value) | Error e -> Error e
  let ( and+ ) a b = match (a, b) with Ok a, Ok b -> Ok (a, b) | Error e, _ | _, Error e -> Error e
  let twice f x = f (f x)
  let on_road s = match s.place with `Road n -> Ok n | `Depot | `Home -> Error `Closed
  let early s = if s.tries > 2 then Error `Late else Ok s.tries

  let drive s far =
    let* n = on_road s in
    let* tries = early s in
    if n + far > 3 then Error (`Lost n) else Ok { s with place = `Road (n + far); tries = tries + 1 }
  [@@tla.domain ("far", [ 1; 2 ])]

  let leave s = match s.place with `Depot -> Some { s with place = `Road 0 } | #place -> None

  let arrive s =
    let+ n = on_road s and+ tries = early s in
    (`Arrived (n, tries), { s with place = (if n = 3 then `Home else s.place) })

  let note s =
    let ( let* ) result f = match result with Ok value -> f value | Error e -> Error e in
    let checked =
      let* n = on_road s in
      let* () = if n = 2 then Error `Late else Ok () in
      Ok (twice (fun n -> if n > 4 then n else n + 1) n)
    in
    { s with last = (match checked with Error #delay -> Error (`Lost 9) | Error `Closed as closed -> closed | Ok _ as ok -> ok) }

  let send s (way : [ `Back | `To of bool ]) =
    match way with
    | `Back -> { s with place = `Depot; tries = 0 }
    | `To home -> if home && s.place = `Road 3 then { s with place = `Home } else s

  let[@tla.invariant] known s = s.last <> Error (`Lost 9) || s.place <> `Home
end

module Light = struct
  type t = [ `Red | `Green of bool | `Off ]

  let init = `Red
  let next : t -> t = function `Red -> `Green false | `Green blink -> if blink then `Red else `Green true | `Off -> `Off
  let stop (s : t) = if s = `Off then assert false else `Off
  let[@tla.invariant] shines s = s <> `Green true
end

module Patience = struct
  type phase = Idle | Waiting of int | Lost
  type t = { phase : phase; waited : float; seen : bool }

  let init = { phase = Idle; waited = 0.; seen = false }
  let late s = (s.waited > 30.) [@tla.either]
  let ask s = match s.phase with Idle | Lost -> { s with phase = Waiting 0 } | Waiting _ -> s

  let tick s =
    match s.phase with
    | Waiting n when late s -> { s with phase = (if n < 2 then Waiting (n + 1) else Lost) }
    | Idle | Waiting _ | Lost -> s

  let[@tla.ignore] answer s ~loud = if late s && not loud then None else Some ({ s with phase = Idle; seen = loud }, loud)
  let reply s (loud : bool) = answer s ~loud
  let[@tla.invariant] fresh s = s.phase <> Lost || not s.seen
end

module Budget = struct
  type start = { id : int; since : float }
  type t = { starts : start list; tired : int }

  let init = { starts = []; tired = 0 }
  let recent start = (start.since < 600.) [@tla.either]
  let start s = if List.length s.starts > 2 then s else { s with starts = { id = List.length s.starts; since = 0. } :: s.starts }

  let sweep s =
    let starts = List.filter recent s.starts in
    { starts; tired = List.length s.starts - List.length starts }

  let weigh s =
    let weight { id; since } total = if (since > 60.) [@tla.either 3] && id < 2 then total + id else total in
    { s with tired = List.fold_right weight s.starts 0 }

  let[@tla.invariant] rested s = s.tired < 3 || List.is_empty s.starts
end

module Ticket = struct
  type phase = Open | Closed
  type t = { phase : phase; notes : int }

  let init = { phase = Open; notes = 0 }
  let note s = if s.phase = Open && s.notes < 2 then { s with notes = s.notes + 1 } else s
  let close s = { s with phase = Closed }
  let restore s = if s.notes = 2 then { s with phase = Open } else s
  let[@tla.step] keeps_notes before after = after.notes >= before.notes
  let[@tla.step] stays_closed before after = before.phase = Open || after.phase = Closed
end

module Version = struct
  type t = { number : int; dirty : bool }

  let init = { number = 0; dirty = false }
  let edit s = { s with dirty = true }
  let save s = if s.dirty && s.number < 3 then { number = s.number + 1; dirty = false } else s
  let next s = s.number + 1
  let[@tla.step] moves before after = after.number = next before || (after.number = before.number && after.dirty)
  let[@tla.invariant] small s = s.number <= 3
end

module Shelf = struct
  module Names = Map.Make (String)

  module Marks = Set.Make (struct
    type t = int

    let compare = Int.compare
  end)

  type box = { size : int; marks : Marks.t }
  type t = { boxes : box Names.t; log : string list }

  let init = { boxes = Names.empty; log = [] }
  let[@tla.ignore] note s text = { s with log = (if List.length s.log < 2 then text :: s.log else s.log) }

  let put s name size = { s with boxes = Names.add name { size; marks = Marks.singleton size } s.boxes }
  [@@tla.domain ("name", [ "b"; "a"; "c d" ])] [@@tla.domain ("size", [ 2; 1 ])]

  let drop s name = { s with boxes = Names.remove name s.boxes } [@@tla.domain ("name", [ "a"; "zz" ])]

  let mark s =
    let grow = function Some box -> Some { box with marks = Marks.add 3 (Marks.add 0 box.marks) } | None -> None in
    { s with boxes = Names.update "b" grow s.boxes }

  let swap s =
    match Names.find_opt "a" s.boxes with
    | Some { size = 2; _ } -> { s with boxes = Names.update "a" (fun _ -> None) s.boxes }
    | Some box -> { s with boxes = Names.update "b" (fun _ -> Some box) s.boxes }
    | None -> s

  let tell s = if Names.is_empty s.boxes then s else note s (Names.fold (fun name { size; _ } last -> if size = 1 then name else last) s.boxes "-")
  let[@tla.invariant] few s = Names.cardinal s.boxes <= 3
  let[@tla.invariant] first s = match Names.min_binding_opt s.boxes with Some (name, _) -> Names.for_all (fun other _ -> name <= other) s.boxes | None -> Names.bindings s.boxes = []
  let[@tla.invariant] marked s = Names.for_all (fun _ box -> Marks.mem box.size box.marks) s.boxes
end

module Tallies = struct
  module Counts = Map.Make (Int)
  module Seen = Set.Make (Int)

  type t = { counts : int Counts.t; seen : Seen.t; kept : (int * int) list; best : int option }

  let init = { counts = Counts.of_list [ (2, 5); (0, 1); (2, 0) ]; seen = Seen.of_list [ 3; 1; 3 ]; kept = []; best = None }

  let bump s = { s with counts = Counts.filter_map (fun key n -> if n > 2 then None else Some (n + key)) s.counts }
  let shift s = { s with counts = Counts.mapi (fun key n -> if key = 0 then 0 else n) (Counts.map (fun n -> min 3 (n + 1)) s.counts) }
  let refill s = { s with counts = Counts.add 1 1 (Counts.filter (fun key _ -> key <> 2) s.counts) }

  let mix s =
    let odd = Seen.filter (fun n -> n = 1 || n = 3) s.seen in
    let moved = Seen.map (fun n -> if n > 2 then 0 else n + 1) s.seen in
    { s with seen = Seen.union (Seen.diff s.seen odd) (Seen.inter moved (Seen.of_list [ 0; 1; 2; 3 ])) }

  let keep s = { s with kept = Counts.bindings s.counts; best = Option.map snd (Counts.max_binding_opt s.counts) }

  let clean s =
    if Seen.subset (Seen.singleton 0) s.seen && not (Seen.disjoint s.seen (Seen.singleton 2)) then { s with seen = Seen.remove 2 (Seen.add 1 s.seen); kept = [] }
    else if Seen.equal s.seen Seen.empty || Seen.exists (fun n -> n = 2) s.seen then { s with seen = Seen.add (Seen.cardinal s.seen) s.seen }
    else { s with best = Seen.fold (fun n sum -> Some (n + Option.value ~default:0 sum)) s.seen None }

  let[@tla.invariant] small s = Counts.for_all (fun _ n -> n < 9) s.counts && Seen.for_all (fun n -> n < 4) s.seen
end

module Ranking = struct
  type player = { name : string; score : int }
  type t = { players : player list; told : string list; place : int option }

  let init = { players = [ { name = "bo"; score = 1 }; { name = "al"; score = 0 }; { name = "cy"; score = 1 } ]; told = []; place = None }
  let by_score a b = Int.compare b.score a.score
  let sort s = { s with players = List.sort by_score s.players }
  let by_name s = { s with players = List.stable_sort (fun a b -> String.compare a.name b.name) s.players }
  let win s = { s with players = List.mapi (fun i p -> if i = 1 && p.score < 2 then { p with score = p.score + 1 } else p) s.players }
  let shuffle s = let high, low = List.partition (fun p -> p.score > 0 && p.name < "c") s.players in { s with players = low @ high }

  let tell s =
    let named wanted = List.find_map (fun p -> if p.score = wanted then Some p.name else None) s.players in
    let told = List.concat [ Option.to_list (named 2); Option.to_list (Option.join (Some (named 0))) ] in
    { s with told = List.sort_uniq String.compare ("bo" :: told) }

  let find s = { s with place = List.find_index (fun p -> p.name = "al") s.players }
  let trim s = { s with told = List.filteri (fun i _ -> i > 0) s.told; place = Option.map (fun p -> p.score) (List.nth_opt s.players 2) }
  let turn s = { s with told = List.rev_append s.told [] }

  let check s =
    List.iter (fun p -> assert (p.score < 3)) s.players;
    Option.iter (fun place -> assert (place < 3)) s.place;
    s

  let[@tla.invariant] three s = List.length s.players = 3 && min "b" "a" = "a"
end

module Merged = struct
  module Counts = Map.Make (Int)

  type t = { counts : int Counts.t }

  let init = { counts = Counts.singleton 2 1 }
  let both key ours theirs = if ours = theirs then None else Some (max 0 (min 3 (ours + theirs - key)))
  let left s = { counts = Counts.union both s.counts (Counts.of_list [ (3, 1); (0, 2); (1, 2) ]) }
  let right s = { counts = Counts.union (fun _ ours _ -> Some ours) (Counts.of_list [ (4, 0); (2, 3) ]) s.counts }
  let[@tla.invariant] known s = Counts.cardinal s.counts <= 5
end

module Loops = struct
  type job = { id : int; needs : int list }
  type t = { jobs : job list; ready : int list; total : int; even : bool }

  let init = { jobs = [ { id = 1; needs = [ 2; 3 ] }; { id = 2; needs = [ 3 ] }; { id = 3; needs = [] } ]; ready = []; total = 0; even = true }

  let rec sum = function [] -> 0 | n :: rest -> n + sum rest
  let rec same_length a b = match (a, b) with [], [] -> true | _ :: a, _ :: b -> same_length a b | [], _ :: _ | _ :: _, [] -> false
  let rec is_even n = n = 0 || is_odd (n - 1)
  and is_odd n = n <> 0 && is_even (n - 1)

  let without wanted list =
    let rec go kept = function
      | [] -> List.rev kept
      | item :: rest when item = wanted -> go kept rest
      | item :: rest -> go (item :: kept) rest
    in
    go [] list

  let first_such holds list =
    let rec look = function [] -> None | item :: rest -> if holds item then Some item else look rest in
    look list

  let count s = { s with total = sum s.ready; even = is_even (List.length s.ready) }

  let next s =
    match first_such (fun job -> job.needs = [] && not (List.mem job.id s.ready)) s.jobs with
    | None -> s
    | Some job ->
        let jobs = List.map (fun other -> { other with needs = without job.id other.needs }) s.jobs in
        { s with jobs; ready = job.id :: s.ready }

  let rec undo s = match s.ready with [] -> s | last :: rest -> if last = 2 then { s with ready = rest } else undo { s with ready = rest; total = max 0 (s.total - 1) }

  let zigzag s =
    let limit = List.length s.jobs in
    let rec up n = if n >= limit then n else if s.even then down (n + 1) else up (n + 2)
    and down n = if n >= limit then 0 - n else up (n + s.total - s.total) in
    { s with total = max 0 (up 0) + max 0 (down 1) }

  let twice s =
    let keep = first_such (fun n -> n > 1) s.ready and other = first_such (fun n -> n < 2) s.ready in
    match (keep, other) with
    | Some a, Some b -> { s with total = without a [ b; a; b ] |> sum }
    | _ -> { s with even = same_length s.ready [ 1; 2 ] && same_length [ s.even ] [ false ] }

  let bound s =
    let ( let* ) found next = if List.length s.ready > 2 then None else Option.bind found next in
    let rec climb n = if n > 2 then Some n else let* higher = Some (n + 1) in climb higher in
    { s with total = Option.value ~default:0 (climb 0) }

  let guarded s =
    let rec all = function [] -> () | n :: rest -> assert (n < 4); all rest in
    all s.ready;
    s

  let[@tla.invariant] distinct s =
    let rec go = function [] -> true | n :: rest -> (not (List.mem n rest)) && go rest in
    go s.ready

  let[@tla.step] near before after = sum after.ready < sum before.ready + 4
end

module Trees = struct
  type tree = Leaf | Node of { left : tree; key : int; right : tree }
  type 'a rose = Rose of 'a * 'a rose list
  type menu = { title : string; entries : entry list }
  and entry = Item of int | Submenu of menu
  type t = { tree : tree; files : bool rose; menu : menu; sum : int }

  let init = { tree = Leaf; files = Rose (true, [ Rose (false, []) ]); menu = { title = "top"; entries = [ Item 1 ] }; sum = 0 }

  let rec insert key = function
    | Leaf -> Node { left = Leaf; key; right = Leaf }
    | Node node as tree ->
        if key < node.key then Node { node with left = insert key node.left }
        else if key > node.key then Node { left = node.left; key = node.key; right = insert key node.right }
        else tree

  let rec keys = function Leaf -> [] | Node { left; key; right } -> keys left @ (key :: keys right)
  let rec smallest = function Leaf -> None | Node { left = Leaf; key; _ } -> Some key | Node { left; _ } -> smallest left

  let rec remove wanted = function
    | Leaf -> Leaf
    | Node { left; key; right } when key = wanted -> (
        match smallest right with None -> left | Some next -> Node { left; key = next; right = remove next right })
    | Node { left; key; right } -> Node { left = remove wanted left; key; right = remove wanted right }

  let rec flip (Rose (value, children)) = Rose (not value, List.map flip children)
  let rec items menu = List.fold_left (fun sum entry -> match entry with Item n -> sum + n | Submenu inner -> sum + items inner) 0 menu.entries
  let rec depth menu = List.fold_left (fun deepest entry -> match entry with Item _ -> deepest | Submenu inner -> max deepest (1 + depth inner)) 0 menu.entries

  let one s = { s with tree = insert 1 s.tree }
  let two s = { s with tree = insert 2 s.tree }
  let three s = { s with tree = insert 3 s.tree }
  let drop s = { s with tree = remove 2 s.tree }
  let turn s = { s with files = flip s.files }
  let nest s = if depth s.menu > 1 then s else { s with menu = { title = "sub"; entries = [ Submenu s.menu; Item 2 ] } }
  let total s = { s with sum = items s.menu }
  let reset s = if s.tree = Node { left = Leaf; key = 3; right = Leaf } then { s with tree = Leaf; menu = init.menu } else s

  let[@tla.invariant] sorted s =
    let rec go = function a :: (b :: _ as rest) -> a < b && go rest | [] | [ _ ] -> true in
    go (keys s.tree)
end

module Raising = struct
  module Counts = Map.Make (Int)

  module Other = struct
    exception Refused of int
    exception Empty
  end

  exception Refused of { at : int; why : string }
  exception Pair of int * string
  exception Empty
  exception Same = Other.Empty

  type t = { n : int; told : string; path : int list }

  let init = { n = 0; told = ""; path = [ 2; 1 ] }

  let check n =
    if n > 2 then raise (Pair (n, "big")) else if n < 0 then raise Empty else n

  let refuse _ = raise Other.Empty
  let guard n = if n = 2 then raise (Refused { at = n; why = "two" }) else n

  let guarded s =
    match guard s.n with
    | n -> { s with n; told = "open" }
    | exception Refused { at; why } when at = s.n -> { s with told = why }

  let up s =
    try { s with n = check (s.n + 1) } with
    | Pair (n, why) when n = 3 -> { s with n = 0; told = why }
    | Empty -> s

  let down s =
    match check (s.n - 1) with
    | 0 -> { s with n = 0; told = "zero" }
    | n -> { s with n }
    | exception (Empty | Not_found) -> { s with told = "empty" }

  let nested s =
    try try { s with n = check (s.n + 5) } with Empty -> s
    with Pair (_, told) -> (
      try refuse s with Same -> { s with told } | Empty -> s)

  let again s =
    try try refuse 1 with Other.Refused n -> { s with n } | e -> raise e
    with Other.Empty -> { s with told = "again" }

  let rec find wanted = function
    | [] -> raise Not_found
    | (key, value) :: rest -> if key = wanted then value else find wanted rest

  let lookup s =
    let known = [ (0, "none"); (1, "one") ] in
    {
      s with
      told = (try find s.n known with Not_found -> List.assoc 0 known);
    }

  let standard s =
    let safely f =
      try f ()
      with Failure why | Invalid_argument why ->
        if why = "hd" then 10 else if why = "nth" then 20 else 30
    in
    let n =
      match s.path with
      | [] -> safely (fun () -> List.hd s.path)
      | _ -> safely (fun () -> List.nth s.path (s.n - 1))
    in
    {
      s with
      told =
        (if n = 10 then "hd"
         else if n = 20 then "nth"
         else if n = 30 then "below"
         else "found");
    }

  let pop s =
    match List.tl s.path with
    | path -> { s with path }
    | exception Failure _ ->
        { s with path = [ List.find (fun n -> n > 0) [ 0; 2 ]; 1 ] }

  let asserted s =
    try
      assert (s.n < 2);
      { s with told = "low" }
    with Assert_failure _ -> { s with told = "high" }

  let bounded s =
    try
      List.iter (fun n -> if n > s.n then raise_notrace Exit) s.path;
      { s with told = "all" }
    with Exit -> { s with told = "some" }

  let maps s =
    let counts = Counts.of_list (List.map (fun n -> (n, n - 1)) s.path) in
    match Counts.find 2 counts with
    | n -> { s with n }
    | exception Not_found -> (
        match Option.get (Counts.find_opt 1 counts) with
        | n -> { s with n }
        | exception Invalid_argument told -> { s with told })

  let both s =
    try { s with n = check (s.n + 9) + check (s.n + 9) }
    with _ -> { s with told = "both" }

  let[@tla.invariant] small s = try check s.n < 3 with Pair _ | Empty -> false
end

module Partial = struct
  type t = { path : int list; note : int }

  let init = { path = []; note = 0 }
  let head change = function [] -> [] | first :: rest -> change first :: rest
  let[@tla.ignore] via change s = { s with path = change s.path }
  let[@tla.ignore] twice change s = via change (via change s)
  let within low high n = low <= n && n < high
  let push s = if List.length s.path > 2 then s else via (List.cons s.note) s
  let pop s = via (List.drop 1) s
  let trim s = via (List.drop_while (within 0 2)) s
  let lead s = via (List.take_while (within s.note 3)) s
  let raise_head s = twice (head (fun n -> min 2 (n + 1))) s
  let next s = { s with note = (if s.note = 3 then -1 else s.note + 1) }

  let ahead s =
    let shifted = List.map (( + ) s.note) in
    { s with path = List.filter (within 0 3) (shifted s.path) }

  let count s =
    {
      s with
      path = (try List.init s.note (min 1) with Invalid_argument _ -> []);
    }

  let some s =
    match List.take s.note s.path with
    | first -> { path = List.drop s.note s.path @ first; note = abs s.note }
    | exception Invalid_argument _ -> { s with note = 0 }

  let inner s =
    let low = within 0 (abs s.note) in
    let rec lows = function
      | [] -> 0
      | n :: rest -> (if low n then 1 else 0) + lows rest
    in
    { s with note = min 3 (lows s.path) }

  let[@tla.invariant] short s = List.length s.path < 4
end

module Spelled = struct
  module Shelf : sig
    type t

    val empty : t
    val add : string -> t -> t
    val texts : t -> string list
  end = struct
    type t = string list

    let empty = []
    let add text shelf = List.take 2 (text :: shelf)
    let texts shelf = shelf
  end

  type t = { text : string; shelf : Shelf.t }

  let init = { text = " aB\n"; shelf = Shelf.empty }
  let trim s = { s with text = String.trim s.text }
  let lower s = { s with text = String.lowercase_ascii s.text }
  let upper s = { s with text = String.uppercase_ascii s.text }
  let first s = { s with text = String.capitalize_ascii s.text }
  let small s = { s with text = String.uncapitalize_ascii s.text }

  let keep s =
    if String.compare (String.trim s.text) "a" > 0 then
      { s with shelf = Shelf.add s.text s.shelf }
    else s

  let back s = { init with shelf = s.shelf }

  let[@tla.invariant] known s =
    List.for_all
      (fun text -> String.lowercase_ascii (String.trim text) = "ab")
      (Shelf.texts s.shelf)
end
