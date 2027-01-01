open Test_support

let context = Unix.realpath Sys.argv.(2)

let lowered (s : Subjects.t) =
  let (Subject (name, native)) = s.native in
  Suite.test ("lowered transitions match native: " ^ name) (fun () ->
      let native = Native.explore native in
      let model =
        Lowered.load
          ~artifact:(Filename.concat context s.artifact)
          ?policy:s.policy s.module_name
      in
      let lowered = Lowered.explore model in
      let compare_edges kind edges others =
        List.iter
          (fun (from, call, target) ->
            if not (List.mem (from, call, target) others) then
              Suite.fail "%s transition %s --%s--> %s" kind from call target)
          edges
      in
      if native.edges <> lowered.edges then (
        compare_edges "missing" native.edges lowered.edges;
        compare_edges "extra" lowered.edges native.edges);
      if native.states <> lowered.states then
        Suite.fail "states differ: native %d, lowered %d"
          (List.length native.states)
          (List.length lowered.states);
      if native.ending <> lowered.ending then Suite.fail "endings differ")

type expectation = {
  files : (string * string) list;
  command : string list;
  code : int;
  says : string list;
}
(** Files compiled for one test and what one command must answer. *)

let answers title { files; command; code; says } =
  Suite.test title (fun () ->
      Cli.within (fun directory ->
          Cli.compile directory files;
          let result = Cli.run ~directory command in
          if result.code <> code then
            Suite.fail "expected exit %d, got %d\n%s%s" code result.code
              result.stdout result.stderr;
          List.iter (fun part -> Suite.contains result.stdout ~part) says))

let emit = [ "emit"; "m.cmt"; "--out-dir"; "out" ]

let rejects ?(command = emit) title source says =
  answers title
    {
      files = [ ("m.ml", source) ];
      command;
      code = 2;
      says = "INVALID MODEL" :: says;
    }

let accepts ?(command = emit) title source says =
  answers title { files = [ ("m.ml", source) ]; command; code = 0; says }

let start = "type t = { n : int }\nlet init = { n = 0 }\n"
let property = "\nlet[@tla.invariant] ok s = s.n >= 0\n"

(** A complete model around one action. *)
let around action = start ^ action ^ property

let wallet withdraw =
  Printf.sprintf
    "module Wallet = struct\n\
     type t = { balance : int }\n\
     let init = { balance = 100 }\n\
     let withdraw s amount = if s.balance < amount then s else { balance = \
     s.balance - amount }\n\
     %s\n\
     let[@tla.invariant] ok s = s.balance >= 0\n\
     end"
    withdraw

let emit_wallet = emit @ [ "--module"; "Wallet" ]

let domains =
  [
    rejects ~command:emit_wallet "T03 missing int domain" (wallet "")
      [ "[missing_domain]"; "Wallet.withdraw"; "amount" ];
    rejects ~command:emit_wallet "T03 empty domain"
      (wallet "[@@tla.domain (\"amount\", [])]")
      [ "[empty_domain]"; "amount" ];
    rejects ~command:emit_wallet "T03 unknown parameter"
      (wallet "[@@tla.domain (\"amuont\", [1])]")
      [ "[unknown_parameter]"; "amuont"; "it has amount" ];
    rejects ~command:emit_wallet "T03 malformed payload"
      (wallet "[@@tla.domain (\"amount\", [1 + 1])]")
      [ "[malformed_attribute]" ];
    rejects ~command:emit_wallet "T11 domain outside the range"
      (wallet "[@@tla.domain (\"amount\", [1_000_001])]")
      [ "[literal_out_of_range]"; "1000001" ];
    rejects
      ~command:(emit_wallet @ [ "--domain"; "withdraw.amount=5" ])
      "domain given twice"
      (wallet "[@@tla.domain (\"amount\", [1])]")
      [ "[conflicting_domains]" ];
    rejects
      ~command:
        (emit_wallet
        @ [ "--domain"; "withdraw.amount=5"; "--domain"; "deposit.x=1" ])
      "unused override" (wallet "")
      [ "[unused_domain]"; "deposit.x" ];
    accepts
      ~command:(emit_wallet @ [ "--domain"; "withdraw.amount=5,-3,5" ])
      "override from the command line, deduplicated" (wallet "")
      [ "amount:int in {5, -3}" ];
    rejects "T03 excessive product"
      (around
         "type f = { a : bool; b : bool; c : bool; d : bool; e : bool }\n\
          let set s (_ : f) (_ : f) (_ : f) : t = s")
      [ "[domain_too_large]"; "32 * 32 * 32 = 32768" ];
    rejects "int inside a product parameter"
      (around "let set (s : t) (p : int * bool) : t = let _ = p in s")
      [ "[missing_domain]"; "int * bool" ];
    accepts
      ~command:[ "inspect"; "m.cmt"; "--module"; "Wallet" ]
      "inspect shows a missing domain" (wallet "")
      [ "amount:int without a domain"; "[missing_domain]" ];
  ]

let discovery =
  [
    rejects "T10 no property"
      (start ^ "let keep s = { n = s.n }")
      [ "[no_properties]"; "--invariant" ];
    rejects "T10 no action" (start ^ property) [ "[no_actions]" ];
    accepts ~command:[ "inspect"; "m.cmt" ] "inspect works without properties"
      (start ^ "let keep s = { n = s.n }")
      [ "action     keep" ];
    accepts "T10 an assertion is enough"
      (start ^ "let keep s = assert (s.n = 0); s")
      [ "assertion  M.keep" ];
    rejects "T10 misspelled attribute"
      (start ^ "let keep s = { n = s.n }\nlet[@tla.invarient] ok s = s.n = 0")
      [ "[unsupported_attribute]"; "m.ml:4:"; "tla.invarient" ];
    rejects "T10 conflicting roles"
      (start ^ "let[@tla.invariant] [@tla.action] ok s = s.n = 0")
      [ "[conflicting_attributes]" ];
    rejects "T10 repeated role"
      (around "let[@tla.action] [@tla.action] keep s = { n = s.n }")
      [ "[conflicting_attributes]" ];
    rejects "attribute on an expression"
      (around "let keep s = { n = (s.n [@tla.ignore]) }")
      [ "[unsupported_attribute]" ];
    accepts "unrelated attributes are respected"
      (around "let[@inline] keep s = { n = s.n } [@@ocaml.doc \"text\"]")
      [];
    rejects "payload on a marker"
      (around "let[@tla.action 1] keep s = { n = s.n }")
      [ "[malformed_attribute]" ];
    rejects "marked action with the wrong type"
      (around "let[@tla.action] get s = s.n")
      [ "[invalid_action]"; "a query" ];
    rejects "state in second position"
      (around
         "let keep s = { n = s.n }\n\
          let add (k : int) (s : t) : t = let _ = k in s")
      [ "[ambiguous_action]"; "add"; "[@tla.ignore]" ];
    accepts "ignoring an ambiguous function"
      (around
         "let keep s = { n = s.n }\n\
          let[@tla.ignore] add (k : int) (s : t) : t = let _ = k in s")
      [ "excluded   add: ignored" ];
    accepts "states inside other types are reported"
      (around "let keep s = { n = s.n }\nlet all s = [ s ]")
      [ "[export_not_checked]"; "all" ];
    accepts "two returned states are ambiguous"
      (around "let keep s = { n = s.n }\nlet split s = (s, { n = s.n })")
      [ "[export_not_checked]"; "split" ];
    accepts "a state inside an error is not dropped"
      (around
         "let keep s = { n = s.n }\n\
          let undo (s : t) : (t, t * string) result = Error (s, \"no\")\n\
          let past (s : t) = (s, [ s ])")
      [ "undo is not an action"; "past is not an action" ];
    accepts "an open parameter is not enumerated"
      (around
         "let keep s = { n = s.n }\n\
          let mark (s : t) = function `Up -> { n = s.n } | _ -> s")
      [ "mark is not an action"; "polymorphic" ];
    accepts ~command:[ "inspect"; "m.cmt" ] "closed tags are all tried"
      (around
         "let mark (s : t) = function `Up -> { n = s.n } | `Down _on -> if _on \
          then s else s")
      [ "`Up"; "`Down false"; "`Down true" ];
    accepts "a state inside a tag of an error is not dropped"
      (around
         "let keep s = { n = s.n }\n\
          let undo (s : t) = if s.n = 0 then Ok s else Error (`Back s)")
      [ "undo is not an action" ];
    rejects "a recursive polymorphic variant"
      "type t = { n : ([ `End | `More of 'a ] as 'a) }\n\
       let init = { n = `End }\n\
       let[@tla.invariant] ok s = s.n = `End"
      [ "recursive polymorphic variant" ];
    rejects "a function that calls itself with a function"
      (around
         "let rec again f n = if n > 3 then f n else again (fun n -> f (n + \
          1)) n\n\
          let keep s = { n = again (fun n -> n) s.n }")
      [ "[recursion]"; "again" ];
    rejects "a computed function as an argument"
      (around
         "let add a b = a + b\n\
          let twice f x = f (f x)\n\
          let keep s = { n = twice (if s.n = 0 then add 1 else add 2) 1 }")
      [ "[unsupported_call]"; "computed function" ];
    rejects "a float behind an open tag cannot be compared"
      (around
         "let same a b = match a with `None -> true | _ -> a = b\n\
          let keep s = if same (`Some 1.5) (`Some 2.5) then s else { n = s.n }")
      [ "float" ];
    accepts "a state returned with a function is left out"
      (around "let keep s = { n = s.n }\nlet both s = (s, fun n -> n + s.n)")
      [ "[export_not_checked]"; "both"; "unsupported" ];
    accepts ~command:[ "inspect"; "m.cmt" ]
      "states in tuples, options and results"
      (around
         "let pop s = (s.n, s)\n\
          let push s = if s.n > 1 then None else Some { n = s.n + 1 }\n\
          let pull s = if s.n = 0 then Error `Empty else Ok s\n\
          let peek s = Some s.n\n\
          let undo (s : t) : (t * int, string) result = Error \"no\"")
      [
        "action     pop";
        "action     push";
        "action     undo";
        "excluded   peek: a query";
        "action     pull";
      ];
    rejects "labeled state parameter"
      (around "let keep ~s = { n = s.n }")
      [ "[unsupported_parameter]"; "wrapper" ];
    rejects "unsupported parameter"
      (around "let add s (x : float) = ignore x; { n = s.n }")
      [ "[unsupported_parameter]"; "float" ];
    accepts "explicit state and init"
      "type[@tla.state] state = { n : int }\n\
       type t = string\n\
       let[@tla.init] initial = { n = 0 }\n\
       let init s = { n = s.n }\n\
       let[@tla.invariant] ok s = s.n = 0"
      [ "state      M.state"; "init       M.initial"; "action     init" ];
    rejects "two marked states"
      "type[@tla.state] a = A\ntype[@tla.state] b = B\nlet init = A"
      [ "[ambiguous_state]"; "a, b" ];
    rejects "wrong init type" "type t = A\nlet init = 3\nlet keep A = A"
      [ "[invalid_init]" ];
    rejects "T05 an invariant with the wrong type"
      (around "let keep s = { n = s.n }\nlet[@tla.invariant] n s = s.n")
      [ "[invalid_invariant]"; "M.t -> bool" ];
    rejects "several marked roots"
      "module[@tla.model] A = struct end\nmodule[@tla.model] B = struct end"
      [ "[ambiguous_root]"; "A, B" ];
    rejects
      ~command:(emit @ [ "--module"; "Nope" ])
      "unknown module" start
      [ "[unknown_module]"; "Nope" ];
    accepts
      ~command:(emit @ [ "--module"; "A.B" ])
      "T06 a nested root"
      ("module A = struct let init = 1 module B = struct\n"
      ^ around "let keep s = { n = s.n }"
      ^ "end end\nmodule B = struct type t = string end")
      [ "EMITTED  M.A.B" ];
    accepts "invariants outside the root are reported"
      (around "let keep s = { n = s.n }"
      ^ "module Other = struct let[@tla.invariant] lost (s : t) = s.n = 1 end")
      [ "[invariant_not_checked]" ];
    accepts "a property of steps is enough"
      (start
     ^ "let keep s = { n = s.n }\n\
        let[@tla.step] same before after = before.n = after.n")
      [
        "step       M.same  (m.ml:4:0)"; "excluded   same: a property of steps";
      ];
    rejects "a property of steps over one state"
      (around "let keep s = { n = s.n }\nlet[@tla.step] one s = s.n = 0")
      [ "[invalid_step]"; "M.t -> M.t -> bool" ];
    rejects "an invariant over two states"
      (around
         "let keep s = { n = s.n }\nlet[@tla.invariant] two a b = a.n = b.n")
      [ "[invalid_invariant]"; "an invariant is M.t -> bool" ];
    rejects "an invariant that is also a property of steps"
      (around
         "let keep s = { n = s.n }\n\
          let[@tla.invariant] [@tla.step] two a b = a.n = b.n")
      [ "[conflicting_attributes]" ];
    accepts "temporal properties and fairness in the specification"
      (around
         "let[@tla.fair] keep s = { n = s.n }\n\
          let[@tla.strongly_fair] zero (_ : t) = { n = 0 }\n\
          let[@tla.eventually] done_ s = s.n = 0\n\
          let[@tla.leads_to] back s = (s.n = 1, s.n = 0)")
      [
        "keep, fair";
        "zero, strongly fair";
        "eventually M.done_";
        "leads to   M.back";
        "excluded   back: a temporal property";
      ];
    rejects "a cause without an effect"
      (around "let keep s = { n = s.n }\nlet[@tla.leads_to] one s = s.n = 0")
      [ "[invalid_leads_to]"; "M.t -> bool * bool" ];
    rejects "what eventually holds is a predicate"
      (around
         "let keep s = { n = s.n }\n\
          let[@tla.eventually] one s = (true, s.n = 0)")
      [ "[invalid_eventually]"; "M.t -> bool" ];
    rejects "a fair property"
      (around
         "let keep s = { n = s.n }\n\
          let[@tla.eventually] [@tla.fair] one s = s.n = 0")
      [ "[conflicting_attributes]"; "not an action" ];
    rejects "fair in two ways"
      (around "let[@tla.fair] [@tla.strongly_fair] keep s = { n = s.n }")
      [ "[conflicting_attributes]"; "earlier fairness" ];
    rejects "a fair query"
      (around "let keep s = { n = s.n }\nlet[@tla.fair] size s = s.n")
      [ "[invalid_fairness]"; "size is not an action" ];
    rejects
      ~command:(emit @ [ "--fair"; "nope" ])
      "an unknown fair action"
      (around "let keep s = { n = s.n }")
      [ "[unused_fairness]"; "--fair nope" ];
    accepts "fairness without temporal properties is reported"
      (around "let[@tla.fair] keep s = { n = s.n }")
      [ "[unused_fairness]"; "only temporal properties" ];
    accepts "temporal properties outside the root are reported"
      (around "let keep s = { n = s.n }"
      ^ "module Other = struct let[@tla.eventually] lost (a : t) = a.n = 0 end"
      )
      [ "[temporal_not_checked]" ];
    accepts "properties of steps outside the root are reported"
      (around "let keep s = { n = s.n }"
      ^ "module Other = struct let[@tla.step] lost (a : t) b = a = b end")
      [ "[step_not_checked]" ];
    accepts "T06 the last of repeated names wins"
      (around "let keep (s : t) = ignore s; 1\nlet keep s = { n = s.n }")
      [ "action     keep" ];
  ]

let unsupported =
  let case name code body =
    rejects ("T08 rejected: " ^ name) (around body) [ code ]
  in
  [
    accepts "T08 unreachable input and output is harmless"
      (around "let log () = print_endline \"x\"\nlet keep s = { n = s.n }")
      [];
    rejects "T08 reachable input and output, with its call chain"
      (around
         "let log n = print_int n; n\n\
          let twice n = log (log n)\n\
          let keep s = { n = twice s.n }")
      [ "print_int"; "call chain: M.keep -> M.twice -> M.log" ];
    rejects "T08 ignored code is still translated when called"
      (around "let[@tla.ignore] slow s = { n = s.n lsl 1 }\nlet keep s = slow s")
      [ "Stdlib.(lsl)"; "M.keep -> M.slow" ];
    accepts "local opens"
      (around
         "module K = struct let one = 1 end\n\
          let keep s = let open K in { n = K.(s.n + one) - one }")
      [ "uses       M.K.one" ];
    case "local recursion with a function" "[recursion]: go is recursive"
      "let keep s = let rec go f n = if n = 0 then f n else go f (n - 1) in { \
       n = go (fun n -> n) s.n }";
    case "recursive values" "[recursion]: only functions"
      "type 'a chain = Link of (unit -> 'a chain)\n\
       let keep s = let rec loop = Link (fun () -> loop) in ignore loop; { n = \
       s.n }";
    case "an either in recursion" "in the recursive M.late"
      "let rec late n = if (1. > 2.) [@tla.either] then n else late (n + 1)\n\
       let keep s = { n = late s.n }";
    case "an either in mutual recursion" "in the recursive M.early"
      "let rec early n = if n > 3 then n else late n\n\
       and late n = if (1. > 2.) [@tla.either] then n else early (n + 1)\n\
       let keep s = { n = early s.n }";
    case "a part of a failed recursion" "M.other -> M.b -> M.a"
      "let rec a n = if n = 0 then 0 else b n + (print_int n; 0) and b n = a \
       (n - 1)\n\
       let keep s = { n = a s.n }\n\
       let other s = { n = b s.n }";
    case "references" "[unsupported"
      "let keep s = let r = ref s.n in { n = !r }";
    case "partial match" "[partial_match]"
      "type k = X | Y\nlet keep s (k : k) = match k with X -> { n = s.n }";
    case "partial let" "[partial_match]"
      "let keep s = let true = s.n = 0 in { n = s.n }";
    case "constant patterns outside the range" "[literal_out_of_range]"
      "let keep s = match s.n with 1_000_001 -> s | _ -> s";
    case "partial let over alternatives" "[partial_match]"
      "type k = X of int | Y of int | Z\n\
       let keep s = let (X n | Y n) = X s.n in { n }";
    case "partial let over constants" "[partial_match]"
      "let keep s = let (0 | 1) = s.n in s";
    case "partial match over guards" "[partial_match]"
      "let keep s = match s.n = 0 with b when b -> s";
    case "unsupported code in a guard" "Stdlib.(lsl)"
      "let keep s = match s.n with n when n lsl 1 = 0 -> s | _ -> s";
    case "comparing floats" "compares values containing type float"
      "let keep s = if Some 1.5 = Some 2. then s else { n = s.n }";
    case "ordering floats" "compares values containing type float"
      "let keep s = if 1.5 < 2. then s else { n = s.n }";
    case "looking for floats" "compares values containing type float"
      "let keep s = if List.mem 1.5 [ 2. ] then s else { n = s.n }";
    case "an either on a number" "(a > b)"
      "let keep s = if s.n > (0 [@tla.either]) then s else { n = s.n }";
    case "an either inside two list functions" "inside another list function"
      "let late n = (float_of_int n > 1.5) [@tla.either]\n\
       let keep s = { n = List.length (List.filter (List.exists late) [ [ s.n \
       ] ]) }";
    case "an either for too many items" "the limit is 10"
      "let keep s = if (1.5 > 2.) [@tla.either 11] then s else { n = s.n }";
    case "an either with a payload" "[malformed_attribute]"
      "let keep s = if (1.5 > 2.) [@tla.either \"x\"] then s else { n = s.n }";
    case "too many choices" "14 [@tla.either]"
      "let c s = if (1. > 2.) [@tla.either] then s else { n = s.n }\n\
       let d s = c (c (c (c (c (c (c s))))))\n\
       let keep s = d (d s)";
    case "an either in a property" "[choice_outside_action]"
      "let keep s = { n = s.n }\n\
       let[@tla.invariant] young s = s.n = 0 || (1. > 2.) [@tla.either]";
    case "an either at startup" "[unsafe_initialization]"
      "let late = (1. > 2.) [@tla.either]\n\
       let keep s = if late then s else { n = s.n }";
    case "integers from floats" "Stdlib.Float.to_int"
      "let keep s = { n = s.n + Float.to_int 1.5 }";
    case "float patterns" "[unsupported_pattern]"
      "let keep s = match 1.5 with 2. -> s | _ -> { n = s.n }";
    case "characters" "[unsupported_type]"
      "let keep s = let _ = 'x' in { n = s.n }";
    case "string building" "Stdlib.(^)"
      "let keep s = if \"a\" ^ \"b\" = \"ab\" then s else { n = s.n }";
    case "a map with keys of another type" "keys are not int or string"
      "module Keys = Map.Make (struct type t = bool let compare = compare end)\n\
       let keep s = if Keys.is_empty Keys.empty then s else { n = s.n }";
    case "a set in an order of its own" "keys are not int or string"
      "module Down = Set.Make (struct type t = int let compare a b = compare b \
       a end)\n\
       let keep s = if Down.mem s.n Down.empty then s else { n = s.n }";
    case "equality of maps" "compare its bindings or elements"
      "module Keys = Map.Make (String)\n\
       let keep s = if Keys.singleton \"a\" 1 = Keys.empty then s else { n = \
       s.n }";
    case "dropping items that are only equal to some order"
      "List.sort_uniq needs a plain compare"
      "let compare (a, _) (b, _) = Int.compare a b\n\
       let keep s = { n = List.length (List.sort_uniq compare [ (s.n, 1) ]) }";
    case "other list functions" "Stdlib.List.combine"
      "let keep s = { n = List.length (List.combine [ s.n ] [ 0 ]) }";
    case "optional arguments" "optional"
      "let f ?(by = 1) n = n + by\nlet keep s = { n = f s.n }";
    case "functions in data" "[unsupported_"
      "let both = ((fun n -> n), 1)\nlet keep s = { n = fst both s.n }";
    case "ordering on variants" "ordering is supported on int and string only"
      "let keep s = if true < false then s else { n = s.n }";
    case "partial application in data" "[unsupported_"
      "let add a b = a + b\nlet keep s = let _ = (add 1, 1) in { n = s.n }";
    case "local functions as data" "[unsupported_"
      "let keep s = let f x = x in let _ = (f, 1) in { n = f s.n }";
    case "local exceptions" "[unsupported_expression]"
      "let keep s = let exception Stop in try raise Stop with Stop -> { n = \
       s.n }";
    case "comparing exceptions" "compares values containing type exn"
      "let same a b = a = b\n\
       let keep s = try { n = s.n } with e -> if same e (Failure \"x\") then s \
       else s";
    case "an exception at startup" "it raises Failure"
      "let late : int = List.hd []\nlet keep s = { n = s.n + late }";
    case "effect handlers" "effect handlers"
      "let keep s = match s.n with n -> { n } | effect _, _ -> s";
    rejects "a state that holds an exception"
      "type t = Fine | Failed of exn\nlet init = Fine"
      [ "[unsupported_state]"; "it holds a value of type exn" ];
    rejects "an exception as a parameter"
      (around "let keep s (_ : exn) = { n = s.n }")
      [ "[unsupported_parameter]"; "an exception" ];
    case "literals out of range" "[literal_out_of_range]"
      "let keep s = { n = s.n + 1_000_001 }";
    case "physical equality" "Stdlib.(==)"
      "let keep s = if s == s then s else { n = s.n }";
    rejects "T08 mutable state"
      "type t = { mutable n : int }\nlet init = { n = 0 }"
      [ "[unsupported_state]"; "M.t.n is mutable" ];
    rejects "T08 mutable inline records"
      "type t = A of { mutable n : int } | B\nlet init = B"
      [ "[unsupported_state]"; "M.t.A.n is mutable" ];
    rejects "T08 generalized constructors"
      "type t = A : int -> t | B : t\nlet init = B"
      [ "[unsupported_state]"; "constructor M.t.A: it has its own result type" ];
    rejects "T08 unsupported payloads" "type t = A of char | B\nlet init = B"
      [ "constructor M.t.A: char is outside" ];
    accepts "recursive types"
      "type t = Leaf | Node of t\n\
       let init = Leaf\n\
       let grow (s : t) = Node s\n\
       let[@tla.invariant] any (s : t) = s = s"
      [ "action     grow" ];
    accepts "types that lead to each other through abbreviations"
      "type t = forest\n\
       and forest = node list\n\
       and node = { size : int; below : t }\n\
       let init : t = []\n\
       let grow (s : t) : t = [ { size = 1; below = s } ]\n\
       let[@tla.invariant] any (s : t) = s = s"
      [ "action     grow" ];
    accepts "a type inside an instance of itself"
      "type 'a box = Empty | Box of 'a * 'a box\n\
       type t = T of t box | End\n\
       let init = End\n\
       let grow s = T (Box (s, Empty))\n\
       let[@tla.invariant] any (s : t) = s = s"
      [ "action     grow" ];
    rejects "recursion with other type arguments"
      "type 'a deep = Flat | Deep of ('a * 'a) deep\n\
       type t = int deep\n\
       let init : t = Flat"
      [ "[unsupported_state]"; "M.deep is recursive with other type arguments" ];
    rejects "unsupported data inside a recursive type"
      "type t = Leaf | Node of t * char\nlet init = Leaf"
      [ "[unsupported_state]"; "constructor M.t.Node: char is outside" ];
    rejects "a recursive parameter"
      "type t = Leaf | Node of t\n\
       type add = Stop | Add of add\n\
       let init = Leaf\n\
       let grow (s : t) (_ : add) = s"
      [ "[unsupported_parameter]"; "M.grow contains a recursive type" ];
    rejects "a hidden part of a recursive type is not compared"
      "type t = Leaf | Node of t * float\n\
       let init = Leaf\n\
       let grow (s : t) = Node (s, 1.)\n\
       let[@tla.invariant] bare s = s = Node (Leaf, 1.)"
      [ "compares values containing type float" ];
    rejects "a state type with a parameter"
      "type 'a t = Box of 'a\nlet init = Box 1"
      [ "[unsupported_state]"; "needs type arguments" ];
    accepts "recursion through a parameter"
      "type 'a box = Leaf | Box of 'a box\n\
       type t = int box\n\
       let init : t = Leaf\n\
       let grow (s : t) : t = Box s\n\
       let[@tla.invariant] any (s : t) = s = s"
      [ "action     grow" ];
    rejects "inline records over several parameters"
      "type ('a, 'b) two = Two of { a : 'a; b : 'b }\n\
       type t = (int, bool) two\n\
       let init : t = Two { a = 1; b = true }"
      [ "several type parameters" ];
    accepts "a user type named option"
      "type 'a option = No | Yes of 'a\n\
       type t = int option\n\
       let init : t = No\n\
       let set (s : t) : t = match s with No -> Yes 1 | Yes _ -> No\n\
       let[@tla.invariant] small (s : t) = s <> Yes 2"
      [ "action     set" ];
    accepts "strings and integers in one domain"
      (around
         "type key = Name of string | Number of int\n\
          let keep (s : t) (key : key) : t = if key = Name \"b\" then s else s\n\
          [@@tla.domain (\"key\", [ \"b\"; 7 ])]")
      [ "{Name \"b\", Number 7}" ];
    rejects "a string without a domain"
      (around
         "let keep (s : t) (name : string) : t = if name = \"\" then s else s")
      [ "[missing_domain]"; "name of M.keep is a string without a domain" ]
      ~command:[ "emit"; "m.cmt" ];
    rejects "floats as inputs"
      (around
         "let keep (s : t) (f : float option) : t = if f = None then s else s")
      [ "[unsupported_parameter]"; "contains a float" ];
    accepts "an either on anything that gives a bool"
      (around
         "module Clock = struct type t = int ref let late t = !t > 3 end\n\
          let keep s = if ((Clock.late (ref 1) : bool) [@tla.either]) then s \
          else { n = s.n }")
      [ "Clock.late (ref 1) at m.ml"; "may be true or false every time" ];
    accepts "an opaque type"
      (around
         "module Span = struct\n\
          type t = Ms of int\n\
          let of_seconds s = Ms (Float.to_int (s *. 1000.))\n\
          let zero = Ms 0\n\
          let to_ms (Ms n) = n\n\
          end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let pause n = snd (n, Span.of_seconds (0.5 *. float_of_int n))\n\
          let keep s = let _ = (pause s.n, Span.zero) in { n = s.n }")
      [ "action     keep"; "M.Span.t is opaque" ];
    rejects "looking inside an opaque type"
      (around
         "module Span = struct\n\
          type t = Ms of int\n\
          let of_seconds s = Ms (Float.to_int (s *. 1000.))\n\
          let zero = Ms 0\n\
          let to_ms (Ms n) = n\n\
          end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let keep s = { n = Span.to_ms Span.zero + s.n }")
      [ "[unsupported_pattern]"; "M.Span.t is opaque" ];
    rejects "building an opaque type"
      (around
         "module Span = struct\n\
          type t = Ms of int\n\
          let of_seconds s = Ms (Float.to_int (s *. 1000.))\n\
          let zero = Ms 0\n\
          let to_ms (Ms n) = n\n\
          end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let keep s = let _ = Some (Span.Ms 1) in { n = s.n }")
      [ "building the opaque M.Span.t" ];
    rejects "comparing an opaque type"
      (around
         "module Span = struct\n\
          type t = Ms of int\n\
          let of_seconds s = Ms (Float.to_int (s *. 1000.))\n\
          let zero = Ms 0\n\
          let to_ms (Ms n) = n\n\
          end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let keep s = if Span.zero = Span.zero then s else { n = s.n }")
      [ "compares values containing type M.Span.t" ];
    accepts "coercing a visible type next to an opaque type"
      (around
         "module Span = struct type t = Ms of int let zero = Ms 0 end\n\
          module Count : sig type t = private int val one : t end = struct \
          type t = int let one = 1 end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let keep s = let _ = Span.zero in { n = s.n - (Count.one :> int) + 1 \
          }")
      [ "action     keep"; "M.Span.t is opaque" ];
    rejects "coercing an opaque type"
      (around
         "module Span : sig type t = private int val zero : t end = struct \
          type t = int let zero = 0 end\n\
          [@@@tla.opaque: M.Span.t]\n\
          let keep s = { n = s.n + (Span.zero :> int) }")
      [ "type coercions next to opaque types" ];
    rejects "an opaque type the model has not"
      (around "[@@@tla.opaque: M.Spam.t]\nlet keep s = { n = s.n }")
      [ "[unused_opaque]"; "M.Spam.t" ];
    rejects "startup code of the model itself"
      (around
         "[@@@tla.trust_startup]\n\
          let table : (int, int) Hashtbl.t = Hashtbl.create 8\n\
          let keep s = { n = s.n }")
      [ "[unsafe_initialization]"; "starting M is harmless" ];
    rejects "an opaque type given as text"
      (around "[@@@tla.opaque \"M.t\"]\nlet keep s = { n = s.n }")
      [ "[malformed_attribute]" ];
    accepts "derived code at startup"
      (around
         "module Runtime = struct let compare = compare end\n\
          let order : int -> int -> int = let open! Runtime in fun a b -> \
          compare a b\n\
          let keep s = { n = s.n }")
      [ "action     keep" ];
    rejects "lists as inputs"
      (around "let keep (s : t) (l : bool list) : t = if l = [] then s else s")
      [ "[unsupported_parameter]"; "contains a list" ];
    rejects "optional integers as inputs"
      (around
         "let keep (s : t) (n : int option) : t = if n = None then s else s")
      [ "[missing_domain]"; "int option, which contains an int" ]
      ~command:[ "emit"; "m.cmt" ];
    rejects "a domain without integers"
      (around
         "let keep (s : t) (n : bool option) : t = if n = None then s else s\n\
          [@@tla.domain (\"n\", [ 1 ])]")
      [ "[invalid_domain]"; "does not contain all these values" ];
    rejects "too many nested integers"
      (around
         "let keep (s : t) (n : int * int * int * int * int) : t =\n\
          let _ = n in s\n\
          [@@tla.domain (\"n\", [ 1; 2; 3; 4; 5; 6; 7 ])]")
      [ "[domain_too_large]"; "16807" ];
    rejects "T08 eager output"
      (around "let keep s = { n = s.n }\nlet () = print_endline \"x\"")
      [ "[unsafe_initialization]"; "print_endline" ];
    rejects "T08 eager allocation of mutable state"
      (around "let keep s = { n = s.n }\nlet table = ref 0")
      [ "[unsafe_initialization]" ];
    rejects "T08 a failing assertion at startup"
      (around "let keep s = { n = s.n }\nlet () = assert (1 = 2)")
      [ "[unsafe_initialization]"; "an assertion fails" ];
    rejects "T08 functor application at startup"
      (around "let keep s = { n = s.n }\nmodule S = Hashtbl.Make (Int)")
      [ "[unsafe_initialization]"; "functor" ];
    accepts "harmless constants at startup"
      (around
         "let keep s = { n = s.n }\n\
          let name = \"x\"\n\
          let rates = [ 1.5; 2. ]\n\
          let limit = 3 + 4\n\
          let () = assert (limit = 7)")
      [];
    answers "disabled assertions"
      {
        files = [ ("m.ml", start ^ "let keep s = assert (s.n = 0); s") ];
        command = [ "emit"; "m.cmt" ];
        code = 0;
        says = [];
      };
    Suite.test "T10 assertions compiled away are rejected" (fun () ->
        Cli.within (fun directory ->
            Cli.compile ~flags:[ "-noassert" ] directory
              [ ("m.ml", start ^ "let keep s = assert (s.n = 0); s") ];
            let result = Cli.run ~directory emit in
            if result.code <> 2 then Suite.fail "exit %d" result.code;
            Suite.contains result.stdout ~part:"[assertions_disabled]"));
  ]

let since_5_4 =
  if Sys.ocaml_version < "5.4" then []
  else
    [
      rejects "labeled tuples in the state"
        "type t = x:int * y:int\n\
         let init = (~x:1, ~y:2)\n\
         let flip ((~x, ~y) : t) : t = (~x:y, ~y:x)"
        [ "[unsupported_state]"; "labeled tuple" ];
      accepts "the standard binding operators"
        (around
           "let keep s = let open Result.Syntax in\n\
            let* n = if s.n > 2 then Error `Full else Ok s.n in\n\
            let+ a = Ok (n + 1) and+ _ = Ok true in { n = a }")
        [ "action     keep" ];
      rejects "labeled tuples inside an action"
        (around "let keep s = let ~a, ~b = (~a:s.n, ~b:1) in { n = a - b }")
        [ "labeled tuple" ];
      rejects "labeled tuples in a domain"
        (wallet "[@@tla.domain (~amount:\"amount\", [1])]")
        [ "[malformed_attribute]" ]
        ~command:emit_wallet;
    ]

let bank_interface =
  "type t\n\
   val init : t\n\
   val balance : t -> int\n\
   val is_empty : t -> bool\n\
   val spend : t -> t\n"

let bank_source =
  "type t = { balance : int }\n\
   let init = { balance = 10 }\n\
   let balance s = s.balance\n\
   let is_empty s = s.balance = 0\n\
   let step = 5\n\
   let less s = { balance = s.balance - step }\n\
   let spend s = if s.balance > 0 then less s else s\n"

let bank_files = [ ("bank.mli", bank_interface); ("bank.ml", bank_source) ]

let units =
  let policy source = bank_files @ [ ("policy.ml", source) ] in
  let checked = [ "emit"; "bank.cmt"; "--invariant"; "Policy.ok" ] in
  let started trust =
    [
      ( "tables.ml",
        "let table : (int, int) Hashtbl.t = Hashtbl.create 8\nlet up n = n + 1"
      );
      ("m.ml", around (trust ^ "let keep s = { n = Tables.up s.n }"));
    ]
  in
  [
    answers "startup code that is not shown to be harmless"
      {
        files = started "";
        command = [ "emit"; "m.cmt" ];
        code = 2;
        says = [ "[unsafe_initialization]"; "starting Tables is harmless" ];
      };
    answers "startup code that is trusted"
      {
        files = started "[@@@tla.trust_startup]\n";
        command = [ "emit"; "m.cmt" ];
        code = 0;
        says = [ "action     keep"; "assuming   starting Tables is harmless" ];
      };
    answers "T05 interfaces hide helpers but not their code"
      {
        files = bank_files;
        command = [ "inspect"; "bank.cmt" ];
        code = 0;
        says =
          [ "action     spend"; "is_empty: a query"; "uses       Bank.less" ];
      };
    Suite.test "an opaque type of a unit without an artifact" (fun () ->
        Cli.within (fun directory ->
            let model says =
              Cli.compile directory
                [
                  ( "span.ml",
                    "type t = Ms of int\n\
                     let of_int n = Ms n\n\
                     let to_int (Ms n) = n" );
                  ("m.ml", says);
                ];
              Sys.remove (Filename.concat directory "span.cmt");
              Cli.run ~directory [ "emit"; "m.cmt" ]
            in
            let keep = "let keep s = let _ = (Span.of_int s.n, 1) in s" in
            let opaque = "[@@@tla.opaque: Span.t]\n" in
            let expect (result : Cli.result) code part =
              Suite.contains result.stdout ~part;
              if result.code <> code then
                Suite.fail "expected exit %d, got %d" code result.code
            in
            expect
              (model (around (opaque ^ keep)))
              0 "assuming   Span.t is opaque";
            expect (model (around keep)) 2 "no implementation artifact";
            expect
              (model
                 (around
                    (opaque
                   ^ "let keep s = { n = Span.to_int (Span.of_int s.n) }")))
              2 "no implementation artifact"));
    Suite.test "T05 a hidden helper is not an action" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory bank_files;
            let result =
              Cli.run ~directory [ "inspect"; "bank.cmt"; "--json" ]
            in
            match Cli.json result "model" with
            | `Assoc fields -> (
                match List.assoc "actions" fields with
                | `List [ `Assoc action ] ->
                    if List.assoc "name" action <> `String "spend" then
                      Suite.fail "wrong action"
                | _ -> Suite.fail "expected one action")
            | _ -> Suite.fail "no model"));
    answers "T04 external policy"
      {
        files = policy "let ok s = Bank.balance s >= 0";
        command = checked;
        code = 0;
        says = [ "invariant  Policy.ok" ];
      };
    answers "an external property of steps"
      {
        files = policy "let ok a b = Bank.balance a >= Bank.balance b";
        command = [ "emit"; "bank.cmt"; "--step"; "Policy.ok" ];
        code = 0;
        says = [ "step       Policy.ok" ];
      };
    answers "external temporal properties"
      {
        files =
          policy
            "let low s = Bank.balance s < 10\n\
             let paid s = (Bank.balance s > 10, Bank.balance s < 10)";
        command =
          [
            "emit";
            "bank.cmt";
            "--eventually";
            "Policy.low";
            "--leads-to";
            "Policy.paid";
            "--strongly-fair";
            "spend";
          ];
        code = 0;
        says =
          [ "eventually Policy.low"; "leads to   Policy.paid"; "strongly fair" ];
      };
    answers "an unknown external property of steps"
      {
        files = bank_files;
        command = [ "emit"; "bank.cmt"; "--step"; "Bank.nope" ];
        code = 2;
        says = [ "[unknown_step]"; "--step Bank.nope" ];
      };
    answers "T05 policy over the wrong type"
      {
        files = policy "let ok n = n >= 0";
        command = checked;
        code = 2;
        says = [ "[invalid_invariant]"; "Bank.t -> bool" ];
      };
    answers "T06 a lookalike record from another module"
      {
        files =
          bank_files
          @ [
              ("other.ml", "type t = { balance : int }");
              ("policy.ml", "let ok (s : Other.t) = s.balance >= 0");
            ];
        command = checked;
        code = 2;
        says = [ "[invalid_invariant]"; "Other.t" ];
      };
    answers "an abstract int does not make int functions actions"
      {
        files =
          [
            ( "m.mli",
              "type t\nval init : t\nval up : t -> t\nval double : int -> int"
            );
            ( "m.ml",
              "type t = int\nlet init = 0\nlet up x = x\nlet double x = x + x"
            );
          ];
        command = [ "inspect"; "m.cmt" ];
        code = 0;
        says = [ "action     up"; "excluded   double: does not use the state" ];
      };
    answers "T06 aliases of modules, types and functions"
      {
        files =
          bank_files
          @ [
              ( "m.ml",
                "module B = Bank\n\
                 type t = B.t\n\
                 let init = B.init\n\
                 let pay = B.spend\n\
                 let[@tla.invariant] ok s = B.balance s > 0" );
            ];
        command = emit;
        code = 0;
        says = [ "state      Bank.t"; "action     pay" ];
      };
    answers "T06 a constrained submodule exports only its signature"
      {
        files =
          [
            ( "m.ml",
              "module type S = sig type t val init : t val go : t -> t end\n\
               module[@tla.model] A : S = struct\n\
               type t = X | Y\n\
               let init = X\n\
               let secret X = Y [@@warning \"-8\"]\n\
               let go s = s\n\
               let[@tla.invariant] ok s = s = X\n\
               end" );
          ];
        command = [ "inspect"; "m.cmt" ];
        code = 0;
        says = [ "action     go  "; "invariant  M.A.ok" ];
      };
    answers "attributes in interfaces are refused"
      {
        files =
          [
            ("m.mli", "type t = A\nval init : t\nval go : t -> t [@@tla.action]");
            ("m.ml", "type t = A\nlet init = A\nlet go A = A");
          ];
        command = [ "inspect"; "m.cmt" ];
        code = 2;
        says = [ "[unsupported_attribute]"; "not the interface" ];
      };
    Suite.test "T12 a dependency compiled against another interface" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory (policy "let ok s = Bank.balance s >= 0");
            Cli.compile directory
              [
                ("bank.mli", bank_interface ^ "val step : int");
                ("bank.ml", bank_source);
              ];
            let result = Cli.run ~directory checked in
            if result.code <> 2 then Suite.fail "exit %d" result.code;
            Suite.contains result.stdout ~part:"[inconsistent_artifacts]"));
    Suite.test "T12 stale source" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory bank_files;
            Cli.write directory "bank.ml" (bank_source ^ "let more = 1");
            let result = Cli.run ~directory [ "inspect"; "bank.cmt" ] in
            if result.code <> 2 then Suite.fail "exit %d" result.code;
            Suite.contains result.stdout ~part:"[stale_artifact]"));
    Suite.test "T12 ambiguous, missing and unreadable artifacts" (fun () ->
        Cli.within (fun directory ->
            let inside = Filename.concat directory in
            Cli.compile directory (bank_files @ [ ("user.ml", "include Bank") ]);
            Cli.write directory "copy/bank.cmt"
              (In_channel.with_open_bin (inside "bank.cmt") In_channel.input_all);
            Cli.write directory "broken.cmt" "not an artifact";
            Cli.write directory "short.cmt"
              (In_channel.with_open_bin (inside "bank.cmt") (fun channel ->
                   Option.get (In_channel.really_input_string channel 200)));
            let expect arguments part =
              let result = Cli.run ~directory arguments in
              if result.code <> 2 then
                Suite.fail "exit %d for %s" result.code part;
              Suite.contains result.stdout ~part
            in
            expect
              [ "inspect"; "user.cmt"; "-I"; "copy" ]
              "[ambiguous_artifact]";
            expect [ "inspect"; "none.cmt" ] "[missing_artifact]";
            expect [ "inspect"; "broken.cmt" ] "[incompatible_artifact]";
            expect [ "inspect"; "short.cmt" ] "_artifact]";
            expect [ "inspect"; "bank.cmti" ] "[unsupported_input]"));
  ]

let project files body =
  Cli.within (fun directory ->
      Cli.write directory "dune-project" "(lang dune 3.17)";
      List.iter
        (fun (file, contents) -> Cli.write directory file contents)
        files;
      body directory)

let workspace =
  let library = "(library (name shop))" in
  let wrapped =
    [
      ("shop/dune", library);
      ("shop/bank.mli", bank_interface);
      ("shop/bank.ml", bank_source);
      ("checks/dune", "(library (name checks) (libraries shop))");
      ("checks/bank.ml", "let twin = 1");
      ("checks/policy.ml", "let ok s = Shop.Bank.balance s >= 0");
    ]
  in
  let run directory arguments code parts =
    let result = Cli.run ~directory arguments in
    if result.code <> code then
      Suite.fail "expected exit %d, got %d\n%s%s" code result.code result.stdout
        result.stderr;
    List.iter (fun part -> Suite.contains result.stdout ~part) parts
  in
  [
    Suite.test "T12 wrapped libraries and equal file names" (fun () ->
        project wrapped (fun directory ->
            run directory
              [ "emit"; "shop/bank.ml"; "--invariant"; "Policy.ok" ]
              0
              [ "EMITTED  Shop.Bank"; "invariant  Checks.Policy.ok" ];
            run directory [ "inspect"; "checks/bank.ml" ] 2 [ "Checks.Bank" ];
            run directory
              [ "emit"; "shop/bank.ml"; "--invariant"; "Bank.ok" ]
              2 [ "is ambiguous" ];
            run directory
              [ "emit"; "shop/bank.ml"; "--invariant"; "Checks.Policy.ok" ]
              0 [ "Checks.Policy.ok" ]));
    Suite.test "T12 a changed dependency body changes the next result"
      (fun () ->
        project
          (wrapped
          @ [
              ( "checks/model.ml",
                "include Shop.Bank\nlet[@tla.invariant] ok s = balance s >= 0"
              );
            ])
          (fun directory ->
            let model () =
              run directory
                [ "emit"; "checks/model.ml"; "--out-dir"; "out" ]
                0 [];
              In_channel.with_open_bin
                (Filename.concat directory "out/Model.tla")
                In_channel.input_all
            in
            let before = model () in
            Suite.contains before ~part:"Fn_Shop_Bank_step ==\n  5";
            Cli.write directory "shop/bank.ml"
              (Str.global_replace
                 (Str.regexp_string "step = 5")
                 "step = 7" bank_source);
            Suite.contains (model ()) ~part:"Fn_Shop_Bank_step ==\n  7"));
    Suite.test "a build error is reported" (fun () ->
        project (("shop/bad.ml", "let x : int = true") :: wrapped)
          (fun directory ->
            run directory [ "inspect"; "shop/bad.ml" ] 2 [ "[dune_failed]" ];
            run directory [ "inspect"; "shop/bank.ml" ] 0 [ "MODEL  Shop.Bank" ]));
    Suite.test "sources outside a project" (fun () ->
        Cli.within (fun directory ->
            Cli.write directory "m.ml" start;
            run directory [ "inspect"; "m.ml" ] 2 [ "[no_dune_project]" ]));
  ]

let output =
  let source = around "let up s = if s.n < 3 then { n = s.n + 1 } else s" in
  let with_module body =
    Cli.within (fun directory ->
        Cli.compile directory [ ("m.ml", source) ];
        body directory)
  in
  let read directory file =
    In_channel.with_open_bin
      (Filename.concat directory file)
      In_channel.input_all
  in
  let expect directory arguments code =
    let result = Cli.run ~directory arguments in
    if result.code <> code then
      Suite.fail "expected exit %d, got %d\n%s%s" code result.code result.stdout
        result.stderr;
    result
  in
  [
    Suite.test "emission is deterministic and complete" (fun () ->
        with_module (fun directory ->
            ignore (expect directory [ "emit"; "m.cmt"; "--out-dir"; "a" ] 0);
            ignore (expect directory [ "emit"; "m.cmt"; "--out-dir"; "b" ] 0);
            List.iter
              (fun file ->
                Suite.equal file
                  ~expected:(read directory ("a/" ^ file))
                  (read directory ("b/" ^ file)))
              [ "Model.tla"; "Model.cfg"; "Model.map.json" ];
            Suite.contains
              (read directory "a/Model.map.json")
              ~part:"\"Act_up\"";
            Suite.contains
              (read directory "a/Model.map.json")
              ~part:"\"range_1\""));
    Suite.test "emit replaces only its own files" (fun () ->
        with_module (fun directory ->
            ignore (expect directory [ "emit"; "m.cmt"; "--out-dir"; "a" ] 0);
            ignore (expect directory [ "emit"; "m.cmt"; "--out-dir"; "a" ] 0);
            Cli.write directory "mine/Model.tla" "precious";
            let result =
              expect directory [ "emit"; "m.cmt"; "--out-dir"; "mine" ] 2
            in
            Suite.contains result.stdout ~part:"[output_exists]";
            Suite.equal "kept file" ~expected:"precious"
              (read directory "mine/Model.tla")));
    Suite.test "the source decides fields, names and transitions" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory
              [
                ( "m.ml",
                  "type t = { apples : bool }\n\
                   let init = { apples = true }\n\
                   let eat s = { apples = false && s.apples }\n\
                   let[@tla.invariant] fed s = s.apples" );
              ];
            ignore (expect directory [ "emit"; "m.cmt"; "--out-dir"; "a" ] 0);
            Suite.contains
              (read directory "a/Model.tla")
              ~part:"apples |-> TRUE";
            Suite.contains (read directory "a/Model.cfg") ~part:"Inv_M_fed"));
    Suite.test "command line errors exit with 2" (fun () ->
        with_module (fun directory ->
            List.iter
              (fun arguments ->
                let result = expect directory arguments 2 in
                Suite.equal "stdout" ~expected:"" result.stdout)
              [
                [ "check" ];
                [ "nonsense" ];
                [ "check"; "m.cmt"; "--timeout"; "0" ];
                [ "check"; "m.cmt"; "--domain"; "up=1" ];
              ];
            ignore (expect directory [ "check"; "--help=plain" ] 0)));
    Suite.test "JSON always has every field" (fun () ->
        with_module (fun directory ->
            List.iter
              (fun (arguments, code, status) ->
                let result = expect directory (arguments @ [ "--json" ]) code in
                (match Yojson.Safe.from_string result.stdout with
                | `Assoc fields ->
                    Suite.equal "fields"
                      ~expected:
                        "schema_version status model assumptions diagnostics \
                         stats property trace loop"
                      (String.concat " " (List.map fst fields))
                | _ -> Suite.fail "not an object");
                if Cli.json result "status" <> `String status then
                  Suite.fail "expected status %s" status;
                if Cli.json result "trace" <> `List [] then Suite.fail "trace";
                if Cli.json result "property" <> `Null then
                  Suite.fail "property")
              [
                ([ "inspect"; "m.cmt" ], 0, "inspected");
                ([ "emit"; "m.cmt" ], 0, "emitted");
                ([ "inspect"; "none.cmt" ], 2, "invalid_model");
                ([ "check"; "m.cmt"; "--tlc-jar"; "none.jar" ], 3, "tool_error");
              ]));
  ]

type impostor = {
  script : string;
  trace : string option;
  expected : int;
  message : string;
}
(** What a stand-in for java does. *)

let backend =
  let source =
    around "let[@tla.fair] up s = if s.n < 3 then { n = s.n + 1 } else s"
    ^ "let[@tla.step] grows before after = after.n > before.n\n\
       let[@tla.eventually] high s = s.n = 3"
  in
  let message code severity body =
    Printf.sprintf "@!@!@STARTMSG %d:%d @!@!@\n%s\n@!@!@ENDMSG %d @!@!@\n" code
      severity body code
  in
  let statistics =
    message 2199 0
      "5 states generated, 4 distinct states found, 0 states left on queue."
  in
  let finished = message 2186 0 "Finished in 1ms" in
  let success =
    message 2193 0 "Model checking completed." ^ statistics ^ finished
  in
  let violated =
    message 2110 1 "Invariant Inv_M_ok is violated." ^ statistics ^ finished
  in
  let stepped =
    message 2112 1 "Action property Step_M_grows is violated."
    ^ statistics ^ finished
  in
  let unfulfilled =
    message 2116 1 "Temporal property Eventually_M_high was violated."
    ^ statistics ^ finished
  in
  let print text code =
    Printf.sprintf "cat <<'EOF'\n%sEOF\nexit %d" text code
  in
  let state index fault n =
    Printf.sprintf "[%d,{\"fault\":\"%s\",\"s\":{\"n\":%s}}]" index fault n
  in
  let trace ?back states =
    let edge a b = Printf.sprintf "[%s,{\"name\":\"Act_up\"},%s]" a b in
    let rec edges = function
      | a :: (b :: _ as rest) -> edge a b :: edges rest
      | [ last ] ->
          List.map
            (fun back -> edge last (List.nth states back))
            (Option.to_list back)
      | [] -> []
    in
    Printf.sprintf "{\"counterexample\":{\"state\":[%s],\"action\":[%s]}}"
      (String.concat "," states)
      (String.concat "," (edges states))
  in
  let case title { script; trace; expected; message } =
    Suite.test ("T13 " ^ title) (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory [ ("m.ml", source) ];
            Option.iter (Cli.write directory "trace") trace;
            Cli.write directory "bin/java"
              (Printf.sprintf
                 "#!/bin/sh\nif [ -f %s ]; then cp %s trace.json; fi\n%s\n"
                 (Filename.quote (Filename.concat directory "trace"))
                 (Filename.quote (Filename.concat directory "trace"))
                 script);
            Unix.chmod (Filename.concat directory "bin/java") 0o755;
            Cli.write directory "fake.jar" "";
            let result =
              Cli.run ~directory
                ~environment:
                  [ ("PATH", Filename.concat directory "bin:/bin:/usr/bin") ]
                [ "check"; "m.cmt"; "--tlc-jar"; "fake.jar"; "--timeout"; "10" ]
            in
            if result.code <> expected then
              Suite.fail "expected exit %d, got %d\n%s" expected result.code
                result.stdout;
            Suite.contains result.stdout ~part:message))
  in
  let broken ?trace script message = { script; trace; expected = 3; message } in
  [
    case "the stand-in itself can succeed"
      {
        script = print success 0;
        trace = None;
        expected = 0;
        message = "4 distinct";
      };
    case "silent success" (broken "exit 0" "[backend_failed]");
    case "success text without statistics"
      (broken
         (print (message 2193 0 "Model checking completed." ^ finished) 0)
         "[backend_failed]");
    case "success with work left"
      (broken
         (print
            (message 2193 0 "ok"
            ^ message 2199 0
                "5 states generated, 4 distinct states found, 1 states left on \
                 queue."
            ^ finished)
            0)
         "[backend_failed]");
    case "success with a failing status"
      (broken (print success 1) "[backend_failed]");
    case "conflicting messages"
      (broken (print (success ^ violated) 12) "[backend_failed]");
    case "truncated output"
      (broken (print (success ^ "@!@!@STARTMSG 2110:1 @!@!@\nInv") 0) "cut off");
    case "bad jar"
      (broken "echo 'Invalid or corrupt jarfile' >&2; exit 1" "corrupt jarfile");
    case "rejected specification"
      (broken
         (print
            (message 3002 1 "Parsing or semantic analysis failed." ^ finished)
            150)
         "Parsing or semantic analysis failed");
    case "resource exhaustion"
      {
        script = print (message 1001 1 "out of memory" ^ finished) 1;
        trace = None;
        expected = 4;
        message = "[resources_exhausted]";
      };
    case "violation without a trace"
      (broken (print violated 12) "without a trace");
    case "broken JSON"
      (broken ~trace:"{\"counter" (print violated 12) "not valid JSON");
    case "a witness that violates nothing"
      (broken ~trace:(trace [ state 1 "none" "0" ]) (print violated 12) "holds");
    case "a step that violates nothing"
      (broken
         ~trace:(trace [ state 1 "none" "0"; state 2 "none" "1" ])
         (print stepped 13) "M.grows holds");
    case "a violated step without a step"
      (broken
         ~trace:(trace [ state 1 "none" "0" ])
         (print stepped 13) "too short for M.grows");
    case "a run that could go on"
      (broken
         ~trace:(trace ~back:0 [ state 1 "none" "0" ])
         (print unfulfilled 13) "not fair to up");
    case "a run that ends"
      (broken
         ~trace:(trace [ state 1 "none" "0"; state 2 "none" "1" ])
         (print unfulfilled 13) "does not go on forever");
    case "a run that gets there"
      (broken
         ~trace:
           (trace ~back:3
              [
                state 1 "none" "0";
                state 2 "none" "1";
                state 3 "none" "2";
                state 4 "none" "3";
              ])
         (print unfulfilled 13) "M.high holds");
    case "a forged way back"
      (broken
         ~trace:(trace ~back:0 [ state 1 "none" "0"; state 2 "none" "1" ])
         (print unfulfilled 13) "cannot reproduce step 2");
    case "a loop that breaks an invariant"
      (broken
         ~trace:(trace ~back:0 [ state 1 "none" "0" ])
         (print violated 12) "does not fit the property");
    case "a violated step with the status of an invariant"
      (broken
         ~trace:(trace [ state 1 "none" "0"; state 2 "none" "1" ])
         (print stepped 12) "[backend_failed]");
    case "a tampered transition"
      (broken
         ~trace:(trace [ state 1 "none" "0"; state 2 "none" "-5" ])
         (print violated 12) "cannot reproduce step 1");
    case "a tampered initial state"
      (broken
         ~trace:(trace [ state 1 "none" "-1" ])
         (print violated 12) "initial state");
    case "a trace with a missing transition"
      (broken
         ~trace:"{\"counterexample\":{\"state\":[[1,{}],[2,{}]],\"action\":[]}}"
         (print violated 12) "TLC trace");
    case "an invented fault"
      (broken
         ~trace:(trace [ state 1 "none" "0"; state 2 "range_1" "0" ])
         (print
            (message 2110 1 "Invariant NoFault is violated."
            ^ statistics ^ finished)
            12)
         "cannot reproduce step 1");
    case "an unknown invariant"
      (broken
         ~trace:(trace [ state 1 "none" "0" ])
         (print
            (message 2110 1 "Invariant Other is violated."
            ^ statistics ^ finished)
            12)
         "unknown property");
    Suite.test "T13 missing java" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory [ ("m.ml", source) ];
            Cli.write directory "fake.jar" "";
            let result =
              Cli.run ~directory
                ~environment:[ ("PATH", Filename.concat directory "empty") ]
                [ "check"; "m.cmt"; "--tlc-jar"; "fake.jar" ]
            in
            if result.code <> 3 then Suite.fail "exit %d" result.code;
            Suite.contains result.stdout ~part:"java"));
    Suite.test "T11 a stuck process is stopped and reaped" (fun () ->
        Cli.within (fun directory ->
            Cli.compile directory [ ("m.ml", source) ];
            Cli.write directory "bin/java"
              (Printf.sprintf "#!/bin/sh\necho $$ > %s\nexec sleep 60\n"
                 (Filename.quote (Filename.concat directory "pid")));
            Unix.chmod (Filename.concat directory "bin/java") 0o755;
            Cli.write directory "fake.jar" "";
            let result =
              Cli.run ~directory
                ~environment:
                  [ ("PATH", Filename.concat directory "bin:/bin:/usr/bin") ]
                [ "check"; "m.cmt"; "--tlc-jar"; "fake.jar"; "--timeout"; "8" ]
            in
            if result.code <> 4 then Suite.fail "exit %d" result.code;
            Suite.contains result.stdout ~part:"[timeout]";
            let pid =
              int_of_string
                (String.trim
                   (In_channel.with_open_bin
                      (Filename.concat directory "pid")
                      In_channel.input_all))
            in
            match Unix.kill pid 0 with
            | () -> Suite.fail "process %d is still alive" pid
            | exception Unix.Unix_error (ESRCH, _, _) -> ()));
  ]

let () =
  Suite.run ~jobs:6
    (List.map lowered Subjects.all
    @ domains @ discovery @ unsupported @ since_5_4 @ units @ workspace @ output
    @ backend)
