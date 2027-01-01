open Test_support

type t = {
  artifact : string;
  module_name : string option;
  policy : string option;
  native : Native.packed;
}

let example = Printf.sprintf "examples/.ocaml_tla_examples.objs/byte/%s.cmt"
let fixture = Printf.sprintf "test/fixtures/.test_fixtures.objs/byte/%s.cmt"

let bank ~init ~balance ~is_frozen ~withdraw ~freeze ~unfreeze property =
  {
    Native.init;
    actions = withdraw @ [ ("freeze", freeze); ("unfreeze", unfreeze) ];
    steps = [];
    properties = [ property ];
    show =
      (fun s ->
        Printf.sprintf "{ balance = %d; frozen = %b }" (balance s) (is_frozen s));
  }

let buggy_bank property =
  let open Bank in
  bank ~init ~balance ~is_frozen ~freeze ~unfreeze property
    ~withdraw:
      [
        ("withdraw Ten", fun s -> withdraw s Ten);
        ("withdraw Twenty", fun s -> withdraw s Twenty);
        ("withdraw Fifty", fun s -> withdraw s Fifty);
      ]

let fixed_bank property =
  let open Bank_fixed in
  bank ~init ~balance ~is_frozen ~freeze ~unfreeze property
    ~withdraw:
      [
        ("withdraw Ten", fun s -> withdraw s Ten);
        ("withdraw Twenty", fun s -> withdraw s Twenty);
        ("withdraw Fifty", fun s -> withdraw s Fifty);
      ]

let semantics name native =
  {
    artifact = fixture "semantics";
    module_name = Some name;
    policy = None;
    native = Native.Subject (name, native);
  }

let property name = "Semantics." ^ name

let option show =
  Option.fold ~none:"None" ~some:(fun value -> "Some " ^ show value)

let orders =
  let open Semantics.Orders in
  let payment = function
    | Cash -> "Cash"
    | Card on -> Printf.sprintf "Card %b" on
  in
  let nested show value =
    let text = show value in
    if String.contains text ' ' then "(" ^ text ^ ")" else text
  in
  let integer n = if n < 0 then Printf.sprintf "(%d)" n else string_of_int n in
  let status = function
    | Draft -> "Draft"
    | Paid (p, n) -> Printf.sprintf "Paid (%s, %d)" (payment p) n
    | Refunded n -> "Refunded " ^ nested (option integer) n
  in
  let payments = [ Cash; Card false; Card true ] in
  semantics "Orders"
    {
      Native.init;
      actions =
        List.map
          (fun p -> ("pay " ^ nested payment p, fun s -> pay s p))
          payments
        @ List.map
            (fun how ->
              ( "refund " ^ nested (option (nested payment)) how,
                fun s -> refund s how ))
            (None :: List.map Option.some payments);
      steps = [];
      properties = [ (property "Orders.positive", positive) ];
      show =
        (fun s ->
          Printf.sprintf "{ status = %s; previous = %s }" (status s.status)
            (option (nested status) s.previous));
    }

let mixed_payloads =
  let open Semantics.Mixed_payloads in
  let event = function
    | Number n when n < 0 -> Printf.sprintf "Number (%d)" n
    | Number n -> Printf.sprintf "Number %d" n
    | Flag on -> Printf.sprintf "Flag %b" on
    | Pair (n, on) -> Printf.sprintf "Pair (%d, %b)" n on
    | Two (n, on) -> Printf.sprintf "Two (%d, %b)" n on
  in
  let nested = function
    | None -> "None"
    | Some None -> "Some None"
    | Some (Some on) -> Printf.sprintf "Some (Some %b)" on
  in
  semantics "Mixed_payloads"
    {
      Native.init;
      actions = [ ("step", step) ];
      steps = [];
      properties = [ (property "Mixed_payloads.distinct", distinct) ];
      show =
        (fun s ->
          Printf.sprintf "{ event = %s; nested = %s }" (event s.event)
            (nested s.nested));
    }

let alternatives =
  let open Semantics.Alternatives in
  let integer n = if n < 0 then Printf.sprintf "(%d)" n else string_of_int n in
  let side = function
    | Left (n, on) -> Printf.sprintf "Left (%d, %b)" n on
    | Right (on, n) -> Printf.sprintf "Right (%b, %d)" on n
  in
  semantics "Alternatives"
    {
      Native.init;
      actions = [ ("next", next); ("close", close) ];
      steps = [];
      properties = [ (property "Alternatives.bounded", bounded) ];
      show =
        (function
        | Empty -> "Empty"
        | Closed -> "Closed"
        | One s -> Printf.sprintf "One (%s)" (side s)
        | Many (s, n) ->
            Printf.sprintf "Many (%s, %s)" (side s) (option integer n));
    }

let guards =
  let open Semantics.Guards in
  let integer n = if n < 0 then Printf.sprintf "(%d)" n else string_of_int n in
  let level = function
    | Low n -> "Low " ^ integer n
    | High n -> "High " ^ integer n
  in
  let domain = [ -1; 0; 2 ] in
  let changed name how = ("change (" ^ name ^ ")", fun s -> change s how) in
  semantics "Guards"
    {
      Native.init;
      actions =
        ("next", next)
        :: changed "Jump None" (Jump None)
        :: List.concat_map
             (fun n ->
               changed ("Up " ^ integer n) (Up n)
               :: List.map
                    (fun on ->
                      changed
                        (Printf.sprintf "Jump (Some (%d, %b))" n on)
                        (Jump (Some (n, on))))
                    [ false; true ])
             domain;
      steps = [];
      properties = [ (property "Guards.low", low) ];
      show =
        (fun s ->
          Printf.sprintf "{ level = %s; steps = (%d, %d) }" (level s.level)
            (fst s.steps) (snd s.steps));
    }

let list show values = "[" ^ String.concat "; " (List.map show values) ^ "]"

let library =
  let open Semantics.Library in
  let escaped = "\"b\\%\n\xc3\xa9" in
  let item = function
    | Book text -> Printf.sprintf "Book %S" text
    | Film text -> Printf.sprintf "Film %S" text
    | Nothing -> "Nothing"
  in
  let nested text =
    if String.contains text ' ' then "(" ^ text ^ ")" else text
  in
  let loan = function
    | Out -> "Out"
    | Back damaged -> Printf.sprintf "Back %b" damaged
  in
  semantics "Library"
    {
      Native.init;
      actions =
        List.map
          (fun i -> ("take " ^ nested (item i), fun s -> take s i))
          [ Book "a"; Book escaped; Film "a"; Film escaped; Nothing ]
        @ List.map
            (fun damaged ->
              (Printf.sprintf "return %b" damaged, fun s -> return s damaged))
            [ false; true ];
      steps = [];
      properties = [ (property "Library.intact", intact) ];
      show =
        (fun s ->
          Printf.sprintf "{ shelf = %s; last = %s }"
            (match s.shelf with
            | Closed -> "Closed"
            | Open { visits; warned; loans } ->
                Printf.sprintf "Open { visits = %d; warned = %b; loans = %s }"
                  visits warned
                  (list
                     (fun (i, l) -> Printf.sprintf "(%s, %s)" (item i) (loan l))
                     loans))
            (option (fun l -> nested (loan l)) s.last));
    }

let queue =
  let open Semantics.Queue in
  semantics "Queue"
    {
      Native.init;
      actions =
        List.map
          (fun name -> (Printf.sprintf "push %S" name, fun s -> push s name))
          [ "x"; "y" ]
        @ [
            ("drop", drop);
            ("measure", measure);
            ("shuffle", shuffle);
            ("checked", checked);
          ];
      steps = [];
      properties = [ (property "Queue.small", small) ];
      show =
        (fun s ->
          Printf.sprintf "{ items = %s; note = %s; sum = %d }"
            (list (fun (n, name) -> Printf.sprintf "(%d, %S)" n name) s.items)
            (option (Printf.sprintf "%S") s.note)
            s.sum);
    }

let backoff =
  let open Semantics.Backoff in
  let hidden (_ : float) = "<float>" in
  semantics "Backoff"
    {
      Native.init;
      actions = [ ("fire", fire); ("retry", retry); ("strict", strict) ];
      steps = [];
      properties = [ (property "Backoff.short", short) ];
      show =
        (fun s ->
          Printf.sprintf "{ plans = %s; last = %s }"
            (list
               (fun { attempt; after } ->
                 Printf.sprintf "{ attempt = %d; after = %s }" attempt
                   (hidden after))
               s.plans)
            (option hidden s.last));
    }

let till =
  let open Semantics.Till in
  let coins = [ (Small, "Small"); (Big, "Big") ] in
  let each name act =
    List.map
      (fun (coin, shown) -> (name ^ " " ^ shown, fun s -> act s coin))
      coins
  in
  let refusal = function
    | Shut -> "Shut"
    | Short n -> Printf.sprintf "Short %d" n
  in
  semantics "Till"
    {
      Native.init;
      actions =
        each "add" (fun s coin -> Option.value ~default:s (add s coin))
        @ each "take" (fun s coin ->
            Result.fold ~ok:fst ~error:(fun _ -> s) (take s coin))
        @ each "remember" (fun s coin -> snd (remember s coin))
        @ [
            ("toggle", fun s -> fst (toggle s));
            ("settle", fun s -> Option.value ~default:s (Option.join (settle s)));
            ("audit", fun s -> fst (audit s));
          ];
      steps = [];
      properties = [ (property "Till.paid", paid) ];
      show =
        (fun s ->
          Printf.sprintf "{ cash = %d; shut = %b; last = %s }" s.cash s.shut
            (match s.last with
            | Ok n -> Printf.sprintf "Ok %d" n
            | Error (Shut as r) -> "Error " ^ refusal r
            | Error (Short _ as r) -> Printf.sprintf "Error (%s)" (refusal r)));
    }

let braces items = "{" ^ String.concat "; " items ^ "}"

let shelf =
  let open Semantics.Shelf in
  let marks set = braces (List.map string_of_int (Marks.elements set)) in
  semantics "Shelf"
    {
      Native.init;
      actions =
        List.concat_map
          (fun name ->
            List.map
              (fun size ->
                (Printf.sprintf "put %S %d" name size, fun s -> put s name size))
              [ 2; 1 ])
          [ "b"; "a"; "c d" ]
        @ List.map
            (fun name -> (Printf.sprintf "drop %S" name, fun s -> drop s name))
            [ "a"; "zz" ]
        @ [ ("mark", mark); ("swap", swap); ("tell", tell) ];
      steps = [];
      properties =
        [
          (property "Shelf.few", few);
          (property "Shelf.first", first);
          (property "Shelf.marked", marked);
        ];
      show =
        (fun s ->
          let box (name, { size; marks = held }) =
            Printf.sprintf "%S -> { size = %d; marks = %s }" name size
              (marks held)
          in
          Printf.sprintf "{ boxes = %s; log = %s }"
            (braces (List.map box (Names.bindings s.boxes)))
            (list (Printf.sprintf "%S") s.log));
    }

let tallies =
  let open Semantics.Tallies in
  semantics "Tallies"
    {
      Native.init;
      actions =
        [
          ("bump", bump);
          ("shift", shift);
          ("refill", refill);
          ("mix", mix);
          ("keep", keep);
          ("clean", clean);
        ];
      steps = [];
      properties = [ (property "Tallies.small", small) ];
      show =
        (fun s ->
          Printf.sprintf "{ counts = %s; seen = %s; kept = %s; best = %s }"
            (braces
               (List.map
                  (fun (key, n) -> Printf.sprintf "%d -> %d" key n)
                  (Counts.bindings s.counts)))
            (braces (List.map string_of_int (Seen.elements s.seen)))
            (list (fun (a, b) -> Printf.sprintf "(%d, %d)" a b) s.kept)
            (option string_of_int s.best));
    }

let ranking =
  let open Semantics.Ranking in
  semantics "Ranking"
    {
      Native.init;
      actions =
        [
          ("sort", sort);
          ("by_name", by_name);
          ("win", win);
          ("shuffle", shuffle);
          ("tell", tell);
          ("find", find);
          ("trim", trim);
          ("turn", turn);
          ("check", check);
        ];
      steps = [];
      properties = [ (property "Ranking.three", three) ];
      show =
        (fun s ->
          Printf.sprintf "{ players = %s; told = %s; place = %s }"
            (list
               (fun p ->
                 Printf.sprintf "{ name = %S; score = %d }" p.name p.score)
               s.players)
            (list (Printf.sprintf "%S") s.told)
            (option string_of_int s.place));
    }

let loops =
  let open Semantics.Loops in
  semantics "Loops"
    {
      Native.init;
      actions =
        [
          ("count", count);
          ("next", next);
          ("undo", undo);
          ("zigzag", zigzag);
          ("twice", twice);
          ("bound", bound);
          ("guarded", guarded);
        ];
      steps = [ (property "Loops.near", near) ];
      properties = [ (property "Loops.distinct", distinct) ];
      show =
        (fun s ->
          Printf.sprintf "{ jobs = %s; ready = %s; total = %d; even = %b }"
            (list
               (fun (job : job) ->
                 Printf.sprintf "{ id = %d; needs = %s }" job.id
                   (list string_of_int job.needs))
               s.jobs)
            (list string_of_int s.ready)
            s.total s.even);
    }

let trees =
  let open Semantics.Trees in
  let rec tree = function
    | Leaf -> "Leaf"
    | Node { left; key; right } ->
        Printf.sprintf "Node { left = %s; key = %d; right = %s }" (tree left)
          key (tree right)
  in
  let rec rose (Rose (value, children)) =
    Printf.sprintf "Rose (%b, %s)" value (list rose children)
  in
  let rec menu { title; entries } =
    Printf.sprintf "{ title = %S; entries = %s }" title (list entry entries)
  and entry = function
    | Item n -> Printf.sprintf "Item %d" n
    | Submenu inner -> "Submenu " ^ menu inner
  in
  semantics "Trees"
    {
      Native.init;
      actions =
        [
          ("one", one);
          ("two", two);
          ("three", three);
          ("drop", drop);
          ("turn", turn);
          ("nest", nest);
          ("total", total);
          ("reset", reset);
        ];
      steps = [];
      properties = [ (property "Trees.sorted", sorted) ];
      show =
        (fun s ->
          Printf.sprintf "{ tree = %s; files = %s; menu = %s; sum = %d }"
            (tree s.tree) (rose s.files) (menu s.menu) s.sum);
    }

let raising =
  let open Semantics.Raising in
  semantics "Raising"
    {
      Native.init;
      actions =
        [
          ("up", up);
          ("down", down);
          ("nested", nested);
          ("again", again);
          ("lookup", lookup);
          ("standard", standard);
          ("pop", pop);
          ("asserted", asserted);
          ("bounded", bounded);
          ("maps", maps);
          ("both", both);
          ("guarded", guarded);
        ];
      steps = [];
      properties = [ (property "Raising.small", small) ];
      show =
        (fun s ->
          Printf.sprintf "{ n = %d; told = %S; path = %s }" s.n s.told
            (list string_of_int s.path));
    }

let spelled =
  let open Semantics.Spelled in
  semantics "Spelled"
    {
      Native.init;
      actions =
        [
          ("trim", trim);
          ("lower", lower);
          ("upper", upper);
          ("first", first);
          ("small", small);
          ("keep", keep);
          ("back", back);
        ];
      steps = [];
      properties = [ (property "Spelled.known", known) ];
      show =
        (fun s ->
          Printf.sprintf "{ text = %S; shelf = %s }" s.text
            (list (Printf.sprintf "%S") (Shelf.texts s.shelf)));
    }

let partial =
  let open Semantics.Partial in
  semantics "Partial"
    {
      Native.init;
      actions =
        [
          ("push", push);
          ("pop", pop);
          ("trim", trim);
          ("lead", lead);
          ("raise_head", raise_head);
          ("next", next);
          ("ahead", ahead);
          ("count", count);
          ("some", some);
          ("inner", inner);
        ];
      steps = [];
      properties = [ (property "Partial.short", short) ];
      show =
        (fun s ->
          Printf.sprintf "{ path = %s; note = %d }"
            (list string_of_int s.path)
            s.note);
    }

let patience =
  let open Semantics.Patience in
  let either name act =
    List.map
      (fun waited ->
        (name, fun s -> { (act { s with waited }) with waited = s.waited }))
      [ 0.; 60. ]
  in
  semantics "Patience"
    {
      Native.init;
      actions =
        (("ask", ask) :: either "tick" tick)
        @ List.concat_map
            (fun loud ->
              either (Printf.sprintf "reply %b" loud) (fun s ->
                  Option.fold ~none:s ~some:fst (reply s loud)))
            [ false; true ];
      steps = [];
      properties = [ (property "Patience.fresh", fresh) ];
      show =
        (fun s ->
          Printf.sprintf "{ phase = %s; waited = <float>; seen = %b }"
            (match s.phase with
            | Idle -> "Idle"
            | Waiting n -> Printf.sprintf "Waiting %d" n
            | Lost -> "Lost")
            s.seen);
    }

let budget =
  let open Semantics.Budget in
  let settle s =
    {
      s with
      starts = List.map (fun start -> { start with since = 0. }) s.starts;
    }
  in
  let rec aged = function
    | [] -> [ [] ]
    | start :: rest ->
        List.concat_map
          (fun rest -> [ start :: rest; { start with since = 900. } :: rest ])
          (aged rest)
  in
  let either name act =
    List.init 8 (fun picked ->
        ( name,
          fun s ->
            let choices = aged s.starts in
            settle
              (act
                 {
                   s with
                   starts = List.nth choices (picked mod List.length choices);
                 }) ))
  in
  semantics "Budget"
    {
      Native.init;
      actions =
        (("start", start) :: either "sweep" sweep) @ either "weigh" weigh;
      steps = [];
      properties = [ (property "Budget.rested", rested) ];
      show =
        (fun s ->
          Printf.sprintf "{ starts = %s; tired = %d }"
            (list
               (fun { id; _ } ->
                 Printf.sprintf "{ id = %d; since = <float> }" id)
               s.starts)
            s.tired);
    }

let parcel =
  let open Semantics.Parcel in
  let kept s = function Ok next -> next | Error _ -> s in
  semantics "Parcel"
    {
      Native.init;
      actions =
        List.map
          (fun far ->
            (Printf.sprintf "drive %d" far, fun s -> kept s (drive s far)))
          [ 1; 2 ]
        @ List.map
            (fun (way, shown) -> ("send " ^ shown, fun s -> send s way))
            [
              (`Back, "`Back");
              (`To false, "(`To false)");
              (`To true, "(`To true)");
            ]
        @ [
            ("leave", fun s -> Option.value ~default:s (leave s));
            ("arrive", fun s -> kept s (Result.map snd (arrive s)));
            ("note", note);
          ];
      steps = [];
      properties = [ (property "Parcel.known", known) ];
      show =
        (fun s ->
          Printf.sprintf "{ place = %s; tries = %d; last = %s }"
            (match s.place with
            | `Depot -> "`Depot"
            | `Home -> "`Home"
            | `Road n -> Printf.sprintf "`Road %d" n)
            s.tries
            (match s.last with
            | Ok n -> Printf.sprintf "Ok %d" n
            | Error `Late -> "Error `Late"
            | Error `Closed -> "Error `Closed"
            | Error (`Lost n) -> Printf.sprintf "Error (`Lost %d)" n));
    }

let light =
  let open Semantics.Light in
  semantics "Light"
    {
      Native.init;
      actions = [ ("next", next); ("stop", stop) ];
      steps = [];
      properties = [ (property "Light.shines", shines) ];
      show =
        (function
        | `Red -> "`Red"
        | `Off -> "`Off"
        | `Green blink -> Printf.sprintf "`Green %b" blink);
    }

let products =
  let open Semantics.Products in
  let color = function Red -> "Red" | Green -> "Green" in
  let colors = [ Red; Green ] and flags = [ false; true ] in
  let both make =
    List.concat_map (fun c -> List.map (fun on -> make c on) flags) colors
  in
  let cell { color = c; on } =
    Printf.sprintf "{ color = %s; on = %b }" (color c) on
  in
  let pair (flag, c) = Printf.sprintf "(%b, %s)" flag (color c) in
  {
    Native.init;
    actions =
      both (fun color on ->
          let c = { color; on } in
          ("paint " ^ cell c, fun s -> paint s c))
      @ both (fun c flag -> ("mix " ^ pair (flag, c), fun s -> mix s (flag, c)))
      @ [ ("turn", turn); ("wait ()", fun s -> wait s ()) ];
    steps = [];
    properties = [ (property "Products.idle_forever", idle_forever) ];
    show =
      (fun s ->
        Printf.sprintf "{ cell = %s; pair = %s; idle = () }" (cell s.cell)
          (pair s.pair));
  }

let all =
  let counter artifact native =
    { artifact; module_name = None; policy = None; native }
  in
  [
    counter (example "counter")
      (Subject
         ( "counter",
           Counter.
             {
               init;
               actions = [ ("increment", increment) ];
               steps = [];
               properties = [ ("Counter.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    counter (fixture "counter_fixed")
      (Subject
         ( "fixed counter",
           Counter_fixed.
             {
               init;
               actions = [ ("increment", increment) ];
               steps = [];
               properties = [ ("Counter_fixed.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    counter (fixture "counter_five")
      (Subject
         ( "counter to five",
           Counter_five.
             {
               init;
               actions = [ ("increment", increment) ];
               steps = [];
               properties = [ ("Counter_five.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    {
      artifact = example "wallet";
      module_name = Some "Wallet";
      policy = None;
      native =
        Subject
          ( "wallet",
            Wallet.Wallet.
              {
                init;
                actions =
                  List.map
                    (fun n ->
                      (Printf.sprintf "withdraw %d" n, fun s -> withdraw s n))
                    [ 10; 20; 50 ];
                steps = [];
                properties = [ ("Wallet.Wallet.non_negative", non_negative) ];
                show = (fun s -> Printf.sprintf "{ balance = %d }" s.balance);
              } );
    };
    {
      artifact = example "bank_tla";
      module_name = None;
      policy = None;
      native =
        Subject
          ( "bank sidecar",
            buggy_bank
              ("Bank_tla.Model.non_negative", Bank_tla.Model.non_negative) );
    };
    {
      artifact = example "bank";
      module_name = None;
      policy = Some "Bank_policy.non_negative";
      native =
        Subject
          ( "bank policy",
            buggy_bank ("Bank_policy.non_negative", Bank_policy.non_negative) );
    };
    {
      artifact = fixture "bank_fixed_tla";
      module_name = None;
      policy = None;
      native =
        Subject
          ( "fixed bank sidecar",
            fixed_bank
              ( "Bank_fixed_tla.Model.non_negative",
                Bank_fixed_tla.Model.non_negative ) );
    };
    {
      artifact = fixture "bank_fixed";
      module_name = None;
      policy = Some "Bank_fixed_policy.non_negative";
      native =
        Subject
          ( "fixed bank policy",
            fixed_bank
              ("Bank_fixed_policy.non_negative", Bank_fixed_policy.non_negative)
          );
    };
    semantics "Swap"
      Semantics.Swap.
        {
          init;
          actions = [ ("swap", swap); ("rebuild", rebuild) ];
          steps = [];
          properties = [ (property "Swap.sum", sum) ];
          show =
            (fun s -> Printf.sprintf "{ left = %d; right = %d }" s.left s.right);
        };
    semantics "Shadow"
      Semantics.Shadow.
        {
          init;
          actions = [ ("step", step) ];
          steps = [];
          properties = [ (property "Shadow.small", small) ];
          show = string_of_int;
        };
    semantics "Operators"
      Semantics.Operators.
        {
          init;
          actions = [ ("decrease", decrease) ];
          steps = [];
          properties = [ (property "Operators.bounded", bounded) ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Products" products;
    semantics "Lazy_branches"
      Semantics.Lazy_branches.
        {
          init;
          actions = [ ("skip", skip) ];
          steps = [];
          properties = [ (property "Lazy_branches.fits", fits) ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Quiet"
      Semantics.Quiet.
        {
          init;
          actions = [ ("noop", noop); ("same", same) ];
          steps = [];
          properties = [ (property "Quiet.always", always) ];
          show = string_of_bool;
        };
    semantics "Guarded"
      Semantics.Guarded.
        {
          init;
          actions = [ ("push", push) ];
          steps = [];
          properties = [];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Safe_assert"
      Semantics.Safe_assert.
        {
          init;
          actions = [ ("flip", flip); ("check", check) ];
          steps = [];
          properties = [];
          show = (function On -> "On" | Off -> "Off");
        };
    semantics "False_start"
      Semantics.False_start.
        {
          init;
          actions = [ ("keep", keep) ];
          steps = [];
          properties =
            [
              (property "False_start.fine", fine);
              (property "False_start.zero", zero);
            ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Polymorphic_helper"
      Semantics.Polymorphic_helper.
        {
          init;
          actions = [ ("next", next) ];
          steps = [];
          properties = [ (property "Polymorphic_helper.small", small) ];
          show = (fun s -> Printf.sprintf "{ a = %d; b = %b }" s.a s.b);
        };
    orders;
    mixed_payloads;
    alternatives;
    guards;
    library;
    queue;
    backoff;
    till;
    patience;
    budget;
    parcel;
    light;
    semantics "Merged"
      Semantics.Merged.
        {
          init;
          actions = [ ("left", left); ("right", right) ];
          properties = [ (property "Merged.known", known) ];
          steps = [];
          show =
            (fun s ->
              Printf.sprintf "{ counts = %s }"
                (braces
                   (List.map
                      (fun (key, n) -> Printf.sprintf "%d -> %d" key n)
                      (Counts.bindings s.counts))));
        };
    shelf;
    tallies;
    ranking;
    loops;
    trees;
    raising;
    partial;
    spelled;
    semantics "Ticket"
      Semantics.Ticket.
        {
          init;
          actions = [ ("note", note); ("close", close); ("restore", restore) ];
          properties = [];
          steps =
            [
              (property "Ticket.keeps_notes", keeps_notes);
              (property "Ticket.stays_closed", stays_closed);
            ];
          show =
            (fun s ->
              Printf.sprintf "{ phase = %s; notes = %d }"
                (match s.phase with Open -> "Open" | Closed -> "Closed")
                s.notes);
        };
    semantics "Version"
      Semantics.Version.
        {
          init;
          actions = [ ("edit", edit); ("save", save) ];
          properties = [ (property "Version.small", small) ];
          steps = [ (property "Version.moves", moves) ];
          show =
            (fun s ->
              Printf.sprintf "{ number = %d; dirty = %b }" s.number s.dirty);
        };
    semantics "Overflowing"
      Semantics.Overflowing.
        {
          init;
          actions = [ ("grow", grow); ("none", none) ];
          steps = [];
          properties = [];
          show =
            (fun s ->
              Printf.sprintf "{ items = %s }" (list string_of_int s.items));
        };
    semantics "Arithmetic"
      Semantics.Arithmetic.
        {
          init;
          actions =
            [
              ("wider", wider);
              ("other", other);
              ("divide", divide);
              ("named", named);
              ("fixed", fixed);
              ("multiply", multiply);
              ("first", first);
            ];
          steps = [];
          properties =
            [
              (property "Arithmetic.whole", whole);
              (property "Arithmetic.small", small);
            ];
          show =
            (fun s ->
              Printf.sprintf
                "{ a = %d; b = %d; quotient = %d; rest = %d; seen = %S }" s.a
                s.b s.quotient s.rest s.seen);
        };
    semantics "Options"
      Semantics.Options.
        {
          init;
          actions = [ ("next", next) ];
          steps = [];
          properties = [ (property "Options.small", small) ];
          show = option string_of_int;
        };
  ]
  @ List.map
      (fun (Native.Subject (name, _) as native) ->
        {
          artifact = "test/generated/.generated.objs/byte/generated_models.cmt";
          module_name = Some name;
          policy = None;
          native;
        })
      Generated_harness.subjects
