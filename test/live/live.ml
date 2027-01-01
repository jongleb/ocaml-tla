open Ocaml_tla_core
open Ocaml_tla_emit
open Ocaml_tla_tlc
open Test_support

let context = Unix.realpath Sys.argv.(2)

let jar =
  match Sys.getenv_opt "TLA2TOOLS_JAR" with
  | Some path when path <> "" -> path
  | Some _ | None ->
      Filename.concat (Sys.getenv "HOME")
        ".cache/ocaml-tla/tla2tools-1.8.0/tla2tools.jar"

let settings : Checker.settings = { jar; timeout = 60.; retention = Remove }

let distinct (run : Checker.run) =
  Option.fold ~none:(-1)
    ~some:(fun (s : Messages.statistics) -> s.distinct)
    run.statistics

let call_name = function
  | Replay.Init -> "init"
  | Action { action; arguments; _ } ->
      String.concat " " (action.name :: List.map Value.to_argument arguments)

let subject (s : Subjects.t) =
  let (Subject (name, native)) = s.native in
  Suite.test ("TLC agrees with native: " ^ name) (fun () ->
      let native = Native.explore native in
      let model =
        Lowered.load
          ~artifact:(Filename.concat context s.artifact)
          ?policy:s.policy s.module_name
      in
      let spec = Spec.of_model model in
      let verdict, run = Checker.check settings spec in
      let witness_steps (witness : Replay.witness) =
        ignore
          (List.fold_left
             (fun before (step : Replay.step) ->
               match (before, step.outcome) with
               | None, Reached state -> Some (Value.to_ocaml state)
               | Some from, Reached state ->
                   let edge =
                     (from, call_name step.call, Value.to_ocaml state)
                   in
                   if not (List.mem edge native.edges) then
                     Suite.fail "%s is not a native transition"
                       (call_name step.call);
                   Some (Value.to_ocaml state)
               | before, Failed _ -> before)
             None witness.steps);
        List.length witness.steps - 1
      in
      match (native.ending, verdict) with
      | Safe, Completed ->
          if distinct run <> List.length native.states then
            Suite.fail "%d native states, TLC found %d"
              (List.length native.states)
              (distinct run)
      | ( Broken_property { depth; names },
          Found ({ finding = Property_violated p; _ } as w) )
        when List.mem p.name names ->
          if witness_steps w <> depth then
            Suite.fail "native failure at depth %d, TLC at %d" depth
              (witness_steps w)
      | ( Broken_assertion { depth },
          Found ({ finding = Evaluation_failed (Raised _); _ } as w) ) ->
          if witness_steps w <> depth then
            Suite.fail "native assertion at depth %d, TLC at %d" depth
              (witness_steps w)
      | ( Broken_property { depth; _ },
          Found ({ finding = Evaluation_failed (Raised _); _ } as w) )
      | ( Broken_assertion { depth },
          Found ({ finding = Property_violated _; _ } as w) )
        when witness_steps w = depth ->
          ()
      | _, Broken reason -> Suite.fail "TLC run broken: %s" reason
      | _ -> Suite.fail "native and TLC verdicts differ")

let membership (s : Subjects.t) =
  let (Subject (name, _)) = s.native in
  Suite.test ("every TLC state is a native state: " ^ name) (fun () ->
      let model =
        Lowered.load
          ~artifact:(Filename.concat context s.artifact)
          ?policy:s.policy s.module_name
      in
      let spec = Spec.of_model model in
      let rec reach seen = function
        | [] -> seen
        | state :: rest when List.mem state seen -> reach seen rest
        | state :: rest ->
            let next (action : Model.action) =
              List.filter_map
                (fun input ->
                  Result.to_option
                    (Eval.call model.functions action.func
                       (state :: Model.values input)))
                (Model.inputs model action)
            in
            reach (state :: seen) (List.concat_map next model.actions @ rest)
      in
      let states =
        reach [] [ Result.get_ok (Eval.call model.functions model.init []) ]
      in
      let expected =
        Format.asprintf "@[<v>Expected == s \\in %a@]" Syntax.print
          (Set (List.map Encoding.value states))
      in
      let body = String.sub spec.tla 0 (String.length spec.tla - 5) in
      Cli.within (fun directory ->
          Cli.write directory "Model.tla" (body ^ expected ^ "\n====\n");
          Cli.write directory "Model.cfg" (spec.cfg ^ "INVARIANT Expected\n");
          let result =
            Cli.command ~directory
              [
                "java";
                "-cp";
                jar;
                "tlc2.TLC";
                "-workers";
                "1";
                "-tool";
                "-config";
                "Model.cfg";
                "Model.tla";
              ]
          in
          match Messages.parse result.stdout with
          | Error reason -> Suite.fail "%s" reason
          | Ok messages -> (
              match Messages.ending ~exit_code:result.code messages with
              | Completed { distinct; _ } when distinct = List.length states ->
                  ()
              | _ -> Suite.fail "state sets differ:\n%s" result.stdout)))

let liveness round (s : Subjects.t) =
  let (Subject (name, _)) = s.native in
  Suite.test ("TLC agrees on temporal properties: " ^ name) (fun () ->
      let model =
        Lowered.load
          ~artifact:(Filename.concat context s.artifact)
          ?policy:s.policy s.module_name
      in
      let invariants =
        List.filter
          (fun (p : Model.property) -> p.scope = Every_state)
          model.properties
      in
      let pair index ((cause : Model.property), (effect_ : Model.property)) =
        let state : Expr.binder = { name = "s"; id = 1_000_000 + index } in
        let make ty desc : Expr.t = { desc; ty; span = cause.span } in
        let ask (p : Model.property) =
          make Ty.Bool (Call (p.func, [ make model.state (Variable state) ]))
        in
        let func : Model.func =
          {
            id = Printf.sprintf "pair_%d" index;
            params = [ state ];
            choices = [];
            cycle = None;
            body =
              make
                (Ty.Tuple [ Bool; Bool ])
                (Tuple [ make Ty.Bool (Not (ask cause)); ask effect_ ]);
            span = cause.span;
          }
        in
        let property : Model.property =
          {
            name = Printf.sprintf "%s to %s" cause.name effect_.name;
            func = func.id;
            scope = Leads_to;
            span = cause.span;
          }
        in
        (func, property)
      in
      let pairs =
        List.concat_map
          (fun cause -> List.map (fun effect_ -> (cause, effect_)) invariants)
          invariants
        |> List.mapi pair
      in
      let fairness position : Model.fairness option =
        match (round + position) mod 3 with
        | 0 -> Some Strong
        | 1 -> Some Weak
        | _ -> None
      in
      let model =
        {
          model with
          functions = model.functions @ List.map fst pairs;
          actions =
            List.mapi
              (fun position (action : Model.action) ->
                { action with fairness = fairness position })
              model.actions;
          properties =
            List.map
              (fun (p : Model.property) -> { p with scope = Eventually })
              invariants
            @ List.map snd pairs;
        }
      in
      let verdict properties =
        fst (Checker.check settings (Spec.of_model { model with properties }))
      in
      let check expected properties =
        match (expected, verdict properties) with
        | `Failure, Found { finding = Evaluation_failed _; _ }
        | `Holds, Completed
        | `Broken, Found { finding = Never_fulfilled _; _ } ->
            ()
        | _, Broken reason -> Suite.fail "TLC run broken: %s" reason
        | _ ->
            Suite.fail "the graph and TLC disagree on %s"
              (String.concat ", "
                 (List.map (fun (p : Model.property) -> p.name) properties))
      in
      match Liveness.unfulfilled model with
      | Error _ -> check `Failure model.properties
      | Ok broken ->
          List.iter
            (fun (expected, properties) ->
              if properties <> [] then check expected properties)
            [
              (`Broken, broken);
              ( `Holds,
                List.filter
                  (fun property -> not (List.mem property broken))
                  model.properties );
            ])

type expectation = {
  title : string;
  source : string;
  arguments : string list;
  code : int;
  says : string list;
}
(** A module compiled for one test, and what [check] must say about it. *)

let checked { title; source; arguments; code; says } =
  Suite.test title (fun () ->
      Cli.within (fun directory ->
          Cli.compile directory [ ("m.ml", source) ];
          let result =
            Cli.run ~directory
              ([ "check"; "m.cmt"; "--tlc-jar"; jar ] @ arguments)
          in
          if result.code <> code then
            Suite.fail "expected exit %d, got %d\n%s%s" code result.code
              result.stdout result.stderr;
          List.iter (fun part -> Suite.contains result.stdout ~part) says))

let range title source says =
  checked
    {
      title;
      source;
      arguments = [];
      code = 4;
      says = [ "INCONCLUSIVE"; "integer range exceeded in " ^ says ];
    }

let () =
  let start = "type t = { n : int }\n" in
  let property = "\nlet[@tla.invariant] ok s = s.n >= 0 || s.n < 0" in
  let passing (s : Subjects.t) =
    let (Subject (_, native)) = s.native in
    (Native.explore native).ending = Safe
  in
  let bounded (s : Subjects.t) =
    let (Subject (_, native)) = s.native in
    List.compare_length_with (Native.explore native).states 150 <= 0
  in
  let request fairness =
    "type t = Idle | Waiting | Done\n\
     let init = Idle\n\
     let ask s = if s = Idle then Waiting else s\n\
     let" ^ fairness
    ^ " answer s = if s = Waiting then Done else s\n\
       let reset s = if s = Done then Idle else s\n\n\
       let[@tla.leads_to] answered s = (s = Waiting, s = Done)"
  in
  let channel fairness =
    "type t = { sent : bool; got : bool }\n\
     let init = { sent = false; got = false }\n\
     let[@tla.fair] send s = { s with sent = true }\n\
     let lose s = { s with sent = false }\n\
     let" ^ fairness
    ^ " receive s = if s.sent then { s with got = true } else s\n\
       let[@tla.eventually] delivered s = s.got"
  in
  Suite.run ~jobs:6
    (List.map subject Subjects.all
    @ List.map membership
        (List.filteri (fun i _ -> i < 10) (List.filter passing Subjects.all))
    @ List.mapi liveness (List.filter bounded Subjects.all)
    @ [
        checked
          {
            title = "nothing happens without fairness";
            source = request "";
            arguments = [];
            code = 1;
            says =
              [
                "VIOLATION  M.answered  (m.ml:7:0)";
                "1  ask          Waiting";
                "then the state never changes again";
              ];
          };
        checked
          {
            title = "a fair action answers every request";
            source = request "[@tla.fair]";
            arguments = [];
            code = 0;
            says =
              [
                "answer, fair";
                "leads to   M.answered";
                "assuming   answer is called at some point";
              ];
          };
        checked
          {
            title = "fairness from the command line";
            source = request "";
            arguments = [ "--fair"; "answer" ];
            code = 0;
            says = [ "answer, fair" ];
          };
        checked
          {
            title = "weak fairness is not enough for a lossy channel";
            source = channel "[@tla.fair]";
            arguments = [];
            code = 1;
            says =
              [
                "VIOLATION  M.delivered"; "then lose leads back to 0, and so on";
              ];
          };
        checked
          {
            title = "strong fairness is enough for a lossy channel";
            source = channel "[@tla.strongly_fair]";
            arguments = [];
            code = 0;
            says = [ "receive, strongly fair" ];
          };
        checked
          {
            title = "a loop in the JSON report";
            source = channel "[@tla.fair]";
            arguments = [ "--json" ];
            code = 1;
            says =
              [
                "\"kind\": \"eventually\"";
                "\"loop\": { \"from\": 0, \"call\": \"lose\" }";
                "\"fairness\": \"weak\"";
              ];
          };
        checked
          {
            title = "an assertion failing in a temporal property";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let[@tla.fair] up s = if s.n < 3 then { n = s.n + 1 } else s\n\
                 let[@tla.eventually] high s = assert (s.n < 2); s.n = 3";
            arguments = [];
            code = 1;
            says = [ "VIOLATION  assertion failed in M.high"; "2  up" ];
          };
        checked
          {
            title = "a failing action next to a temporal property";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let[@tla.fair] up s = assert (s.n < 2); { n = s.n + 1 }\n\
                 let[@tla.eventually] high s = s.n = 2";
            arguments = [];
            code = 1;
            says = [ "VIOLATION  assertion failed in M.up"; "3  up" ];
          };
        checked
          {
            title = "fairness does not choose the argument";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let[@tla.fair] set (_ : t) n = { n } [@@tla.domain (\"n\", \
                 [0; 1; 2])]\n\
                 let[@tla.eventually] two s = s.n = 2";
            arguments = [];
            code = 1;
            says = [ "1  set 1"; "then set 0 leads back to 0" ];
          };
        range "range escape in a temporal property"
          (start
         ^ "let init = { n = 1 }\n\
            let up s = if s.n < 3 then { n = s.n + 1 } else s\n\
            let[@tla.eventually] ok s = s.n + 1_000_000 > 0")
          "M.ok";
        range "T11 range escape in init"
          (start ^ "let init = { n = 1_000_000 + 1 }\nlet keep s = { n = s.n }"
         ^ property)
          "M.init";
        range "T11 range escape in an action"
          (start ^ "let init = { n = 999_999 }\nlet up s = { n = s.n + 1 }"
         ^ property)
          "M.up";
        range "T11 range escape in a helper that later returns inside the range"
          (start
         ^ "let detour n = n + 1_000_000 - 1_000_000\n\
            let init = { n = 1 }\n\
            let up s = { n = detour s.n }" ^ property)
          "M.detour";
        range "T11 range escape in a property"
          (start
         ^ "let init = { n = 1 }\n\
            let keep s = { n = s.n }\n\
            let[@tla.invariant] ok s = s.n + 1_000_000 > 0")
          "M.ok";
        range "T09 a strict unused let is evaluated"
          (start
         ^ "let init = { n = 1 }\nlet up s = let _ = s.n + 1_000_000 in s"
         ^ property)
          "M.up";
        checked
          {
            title = "T09 a skipped branch is harmless";
            source =
              start
              ^ "let init = { n = 1 }\n\
                 let up s = if s.n = 2 then { n = s.n + 1_000_000 } else s"
              ^ property;
            arguments = [];
            code = 0;
            says = [ "1 distinct" ];
          };
        checked
          {
            title = "competing failures are inconclusive";
            source =
              start
              ^ "let init = { n = 1 }\n\
                 let bad s = assert (s.n = 0); 1\n\
                 let up s = { n = bad s + (s.n + 1_000_000) }" ^ property;
            arguments = [];
            code = 4;
            says = [ "unspecified evaluation order" ];
          };
        checked
          {
            title = "T10 a failed assertion shows its site and call";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let push s amount = assert (s.n + amount < 3); { n = s.n + \
                 amount }";
            arguments = [ "--domain"; "push.amount=2,-1" ];
            code = 1;
            says =
              [ "VIOLATION  assertion failed in M.push at m.ml:3:20"; "push 2" ];
          };
        checked
          {
            title = "an assertion failing in init";
            source =
              start
              ^ "let init = assert false; { n = 0 }\nlet keep s = { n = s.n }";
            arguments = [];
            code = 1;
            says = [ "0  init"; "assertion failed in M.init" ];
          };
        checked
          {
            title = "T02 every invariant is checked, with its name and place";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let up s = if s.n < 2 then { n = s.n + 1 } else s\n\
                 let[@tla.invariant] fine s = s.n < 9\n\
                 let[@tla.invariant] broken s = s.n < 2";
            arguments = [];
            code = 1;
            says = [ "VIOLATION  M.broken  (m.ml:5:0)"; "2  up" ];
          };
        checked
          {
            title = "a step back to a known state is checked";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let up s = if s.n < 2 then { n = s.n + 1 } else s\n\
                 let back s = if s.n = 2 then { n = 1 } else s\n\
                 let[@tla.step] grows before after = after.n > before.n";
            arguments = [];
            code = 1;
            says =
              [
                "VIOLATION  M.grows  (m.ml:5:0)";
                "2  up           { n = 2 }";
                "3  back         { n = 1 }";
              ];
          };
        checked
          {
            title = "a violated step in the JSON report";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let up s = { n = (if s.n = 0 then 1 else 0) }\n\
                 let[@tla.step] grows before after = after.n > before.n";
            arguments = [ "--json" ];
            code = 1;
            says = [ "\"kind\": \"step\""; "\"steps\": ["; "\"index\": 2" ];
          };
        checked
          {
            title = "an assertion failing in a property of steps";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let up s = if s.n < 2 then { n = s.n + 1 } else s\n\
                 let[@tla.step] fine before after = assert (after.n < 2); \
                 before.n < 9";
            arguments = [];
            code = 1;
            says = [ "VIOLATION  assertion failed in M.fine"; "2  up" ];
          };
        checked
          {
            title = "a failed call is not a step";
            source =
              start
              ^ "let init = { n = 0 }\n\
                 let up s = if s.n < 2 then { n = s.n + 1 } else s\n\
                 let stop s = assert (s.n < 2); s\n\
                 let[@tla.step] grows before after = after.n > before.n";
            arguments = [];
            code = 1;
            says = [ "VIOLATION  assertion failed in M.stop"; "3  stop" ];
          };
        range "range escape in a property of steps"
          (start
         ^ "let init = { n = 1 }\n\
            let up s = if s.n < 3 then { n = s.n + 1 } else s\n\
            let[@tla.step] ok before after = before.n + 1_000_000 > after.n")
          "M.ok";
        checked
          {
            title = "names with quotes, underscores and clashes";
            source =
              "type t = { a' : int; a_q : int; _0 : bool }\n\
               let init = { a' = 0; a_q = 1; _0 = true }\n\
               let step' s = { s with a' = s.a_q; a_q = s.a' }\n\
               let step_q s = { s with _0 = not s._0 }\n\
               let[@tla.invariant] init' s = s.a' + s.a_q = 1";
            arguments = [];
            code = 0;
            says = [ "4 distinct" ];
          };
        checked
          {
            title = "a trace names the choices that matter";
            source =
              "type t = { since : float; lost : bool; calm : bool }\n\
               let init = { since = 0.; lost = false; calm = false }\n\
               let tick s now =\n\
               let calm = (now < 1.) [@tla.either] in\n\
               if s.calm && (now -. s.since > 30.) [@tla.either] then { s with \
               lost = true } else { s with calm }\n\
               let[@tla.ignore] tick = tick\n\
               let step s = tick s 5.\n\
               let[@tla.invariant] here s = not s.lost";
            arguments = [];
            code = 1;
            says =
              [
                "   when now < 1. is true\n2  step";
                "   when (now -. s.since) > 30. is true\nstates";
              ];
          };
        checked
          {
            title = "choices in the JSON report";
            source =
              "type t = { since : float; lost : bool; calm : bool }\n\
               let init = { since = 0.; lost = false; calm = false }\n\
               let tick s now =\n\
               let calm = (now < 1.) [@tla.either] in\n\
               if s.calm && (now -. s.since > 30.) [@tla.either] then { s with \
               lost = true } else { s with calm }\n\
               let[@tla.ignore] tick = tick\n\
               let step s = tick s 5.\n\
               let[@tla.invariant] here s = not s.lost";
            arguments = [ "--json" ];
            code = 1;
            says =
              [
                "\"value\": true";
                "\"kind\": \"choice\"";
                "\"matching_calls\": 1";
              ];
          };
        checked
          {
            title = "each item goes to one side of a partition";
            source =
              "type t = { all : float list; yes : int; no : int }\n\
               let init = { all = [ 1.; 2. ]; yes = 0; no = 2 }\n\
               let split s =\n\
               let yes, no = List.partition (fun x -> (x > 1.) [@tla.either]) \
               s.all in\n\
               { s with yes = List.length yes; no = List.length no }\n\
               let[@tla.invariant] whole s = s.yes + s.no = 2";
            arguments = [];
            code = 0;
            says = [ "3 distinct" ];
          };
        checked
          {
            title = "maps in the JSON report";
            source =
              "module Names = Map.Make (String)\n\
               type t = { held : int Names.t }\n\
               let init = { held = Names.empty }\n\
               let put s name = { held = Names.add name 1 s.held }\n\
               [@@tla.domain (\"name\", [ \"b\"; \"a\" ])]\n\
               let[@tla.invariant] one s = Names.cardinal s.held < 2";
            arguments = [ "--json" ];
            code = 1;
            says = [ "[ \"a\", 1 ], [ \"b\", 1 ]" ];
          };
        checked
          {
            title = "a list longer than its choices is inconclusive";
            source =
              "type t = { items : float list; n : int }\n\
               let init = { items = [ 1.; 2.; 3.; 4.; 5. ]; n = 5 }\n\
               let count s = { s with n = List.length (List.filter (fun x -> \
               (x > 2.) [@tla.either]) s.items) }\n\
               let[@tla.invariant] some s = s.n <> 1";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "a list in M.count has more items" ];
          };
        checked
          {
            title = "recursion without an end is inconclusive";
            source =
              "type t = { n : int }\n\
               let init = { n = 0 }\n\
               let rec odd n = even (n - 1) and even n = odd n\n\
               let step s = if odd s.n then s else { n = 1 }\n\
               let[@tla.invariant] low s = s.n < 2";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "more than 1000 nested calls of M." ];
          };
        checked
          {
            title = "deep recursion with a violation at the end";
            source =
              "type t = { items : int list; n : int }\n\
               let init = { items = []; n = 0 }\n\
               let fill s =\n\
               let rec go kept n = if n = 0 then kept else go (n :: kept) (n - \
               1) in\n\
               { s with items = go [] 990 }\n\
               let count s =\n\
               let rec length = function [] -> 0 | _ :: rest -> 1 + length \
               rest in\n\
               { s with n = length s.items }\n\
               let[@tla.invariant] few s = s.n < 990";
            arguments = [];
            code = 1;
            says = [ "2  count"; "n = 990" ];
          };
        checked
          {
            title = "a counterexample with a recursive value";
            source =
              "type tree = Leaf | Node of tree * int * tree\n\
               type t = { tree : tree }\n\
               let init = { tree = Leaf }\n\
               let rec add n = function\n\
               | Leaf -> Node (Leaf, n, Leaf)\n\
               | Node (l, k, r) -> if n < k then Node (add n l, k, r) else \
               Node (l, k, add n r)\n\
               let two s = { tree = add 2 s.tree }\n\
               let one s = { tree = add 1 s.tree }\n\
               let rec size = function Leaf -> 0 | Node (l, _, r) -> size l + \
               1 + size r\n\
               let[@tla.invariant] balanced s = match s.tree with Node (Leaf, \
               2, r) -> size r < 1 | _ -> true";
            arguments = [];
            code = 1;
            says = [ "2  two"; "tree = Node (Leaf, 2, Node (Leaf, 2, Leaf))" ];
          };
        checked
          {
            title = "a long trace shows what changed";
            source =
              "type t = { note : string; n : int }\n\
               let init = { note = \"a note that is so long that nobody wants \
               to read it again and again in every single step of a trace\"; n \
               = 0 }\n\
               let step s = { s with n = s.n + 1 }\n\
               let[@tla.invariant] low s = s.n < 2";
            arguments = [];
            code = 1;
            says = [ "{ note = "; "{ ... with n = 1 }"; "{ ... with n = 2 }" ];
          };
        checked
          {
            title = "an uncaught exception";
            source =
              "exception Too_far of int\n\
               type t = { n : int }\n\
               let init = { n = 0 }\n\
               let check n = if n > 1 then raise (Too_far n) else n\n\
               let step s = { n = check (s.n + 1) }\n\
               let safe s = try step s with Too_far _ -> init\n\
               let[@tla.invariant] low s = s.n < 5";
            arguments = [];
            code = 1;
            says = [ "2  step"; "uncaught exception M.Too_far 2"; "M.check" ];
          };
        checked
          {
            title = "a handler does not hide a limit of the model";
            source =
              "type t = { n : int }\n\
               let init = { n = 1_000_000 }\n\
               let step s = try { n = s.n + 1 } with _ -> { n = 0 }\n\
               let[@tla.invariant] low s = s.n > 0";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "integer range exceeded" ];
          };
        checked
          {
            title = "a product out of range";
            source =
              "type t = { n : int }\n\
               let init = { n = 10 }\n\
               let square s = { n = s.n * s.n }\n\
               let[@tla.invariant] high s = s.n > 0";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "integer range exceeded" ];
          };
        checked
          {
            title = "a product too large for TLC";
            source =
              "type t = { n : int }\n\
               let init = { n = -1_000_000 }\n\
               let square s = { n = s.n * s.n }\n\
               let[@tla.invariant] low s = s.n < 0";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "integer range exceeded" ];
          };
        checked
          {
            title = "products at the edges of the range";
            source =
              "type t = { n : int }\n\
               let init = { n = 1000 }\n\
               let square s = if abs s.n = 1000 then { n = s.n * 1000 } else s\n\
               let mirror s = if s.n = 1000 then { n = s.n * -1000 } else s\n\
               let[@tla.invariant] inside s = abs s.n * 1 <= 1_000_000";
            arguments = [];
            code = 0;
            says = [];
          };
        checked
          {
            title = "a division by zero";
            source =
              "type t = { n : int }\n\
               let init = { n = 2 }\n\
               let down s = { n = (10 / s.n) - 5 }\n\
               let[@tla.invariant] low s = s.n < 3";
            arguments = [];
            code = 1;
            says = [ "Division_by_zero" ];
          };
        checked
          {
            title = "different exceptions in an open order";
            source =
              "type t = { n : int }\n\
               let init = { n = 0 }\n\
               let step s = try { n = (if s.n = 0 then failwith \"a\" else 1) \
               + (if s.n = 0 then raise Not_found else 1) } with _ -> { n = 3 }\n\
               let[@tla.invariant] low s = s.n < 2";
            arguments = [];
            code = 4;
            says = [ "INCONCLUSIVE"; "unspecified evaluation order" ];
          };
        checked
          {
            title = "a trace names the items its choices are for";
            source =
              "type t = { items : float list; n : int }\n\
               let init = { items = [ 1.; 2.; 3.; 4.; 5. ]; n = 5 }\n\
               let count s = { s with n = List.length (List.filter (fun x -> \
               (x > 2.) [@tla.either 5]) s.items) }\n\
               let[@tla.invariant] some s = s.n <> 1";
            arguments = [];
            code = 1;
            says = [ "   when x > 2. is true for item 5\nstates" ];
          };
        checked
          {
            title = "items of a fold from the right are counted from the end";
            source =
              "type t = { items : float list; n : int }\n\
               let init = { items = [ 1.; 2.; 3.; 4.; 5. ]; n = 5 }\n\
               let count s = { s with n = List.fold_right (fun x n -> if (x > \
               2.) [@tla.either 5] then n + 1 else n) s.items 0 }\n\
               let[@tla.invariant] some s = s.n <> 1";
            arguments = [];
            code = 1;
            says = [ "is true for item 5 from the end" ];
          };
        checked
          {
            title = "several actions with one result count one state";
            source =
              "type t = A | B\n\
               let init = A\n\
               let one = function A -> B | B -> B\n\
               let two = function A -> B | B -> B\n\
               let[@tla.invariant] start s = s = A";
            arguments = [ "--json" ];
            code = 1;
            says = [ "\"matching_calls\": 2"; "\"distinct_states\": 2" ];
          };
        checked
          {
            title = "a real run that exceeds its time limit";
            source =
              "type t = { a : int; b : int }\n\
               let init = { a = 0; b = 0 }\n\
               let left s = if s.a < 900_000 then { s with a = s.a + 1 } else s\n\
               let right s = if s.b < 900_000 then { s with b = s.b + 1 } else s\n\
               let[@tla.invariant] ok s = s.a >= 0";
            arguments = [ "--timeout"; "1.5" ];
            code = 4;
            says = [ "[timeout]" ];
          };
        Suite.test "T13 concurrent checks do not interfere" (fun () ->
            Cli.within (fun directory ->
                Cli.compile directory
                  [
                    ( "m.ml",
                      start
                      ^ "let init = { n = 0 }\n\
                         let up s = if s.n < 3 then { n = s.n + 1 } else s"
                      ^ property );
                  ];
                let script =
                  Printf.sprintf
                    "for i in 1 2 3; do (%s check m.cmt --tlc-jar %s > $i.out \
                     2>/dev/null; echo code $? >> $i.out) & done; wait; cat \
                     ?.out"
                    (Filename.quote Cli.executable)
                    (Filename.quote jar)
                in
                let result = Cli.command ~directory [ "sh"; "-c"; script ] in
                let successes =
                  List.filter (String.equal "code 0")
                    (String.split_on_char '\n' result.stdout)
                in
                if List.length successes <> 3 then Suite.fail "%s" result.stdout));
      ])
