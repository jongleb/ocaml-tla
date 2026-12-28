(** Writes deterministic random models and their native harness. *)

type output = Models | Harness

let count = 24
let modes = [ "Low"; "Mid"; "High" ]

type scope = { integers : string list; state : string }
(** Variables in scope, by type. *)

let model seed =
  let random = Random.State.make [| 7919; seed |] in
  let below n = Random.State.int random n in
  let pick items = List.nth items (below (List.length items)) in
  let cap = 2 + below 4 in
  let fresh =
    let next = ref 0 in
    fun () ->
      incr next;
      Printf.sprintf "x%d" !next
  in
  let rec integer depth scope =
    let again () = integer (depth - 1) scope in
    if depth = 0 then
      pick
        ([
           scope.state ^ ".a";
           scope.state ^ ".b";
           string_of_int (below (cap + 2));
         ]
        @ scope.integers)
    else
      match below 8 with
      | 0 | 1 -> Printf.sprintf "(%s + %s)" (again ()) (again ())
      | 2 -> Printf.sprintf "(%s - %s)" (again ()) (again ())
      | 3 -> Printf.sprintf "(- %s)" (again ())
      | 4 ->
          Printf.sprintf "(if %s then %s else %s)"
            (boolean (depth - 1) scope)
            (again ()) (again ())
      | 5 ->
          let x = fresh () in
          let value = again () in
          Printf.sprintf "(let %s = %s in %s)" x value
            (integer (depth - 1) { scope with integers = x :: scope.integers })
      | 6 ->
          let x = fresh () and y = fresh () in
          let a = again () and b = again () in
          Printf.sprintf "(let %s, %s = (%s, %s) in %s)" x y a b
            (integer (depth - 1)
               { scope with integers = x :: y :: scope.integers })
      | _ ->
          Printf.sprintf
            "(match %s.mode with Low -> %s | Mid -> %s | High -> %s)"
            scope.state (again ()) (again ()) (again ())
  and boolean depth scope =
    if depth = 0 then
      pick
        [
          scope.state ^ ".on";
          Printf.sprintf "%s.mode = %s" scope.state (pick modes);
          Printf.sprintf "%s <> init" scope.state;
        ]
    else
      match below 5 with
      | 0 ->
          Printf.sprintf "(%s && %s)"
            (boolean (depth - 1) scope)
            (boolean (depth - 1) scope)
      | 1 ->
          Printf.sprintf "(%s || %s)"
            (boolean (depth - 1) scope)
            (boolean (depth - 1) scope)
      | 2 -> Printf.sprintf "not (%s)" (boolean (depth - 1) scope)
      | _ ->
          Printf.sprintf "%s %s %s"
            (integer (depth - 1) scope)
            (pick [ "<"; "<="; ">"; ">="; "="; "<>" ])
            (integer (depth - 1) scope)
  in
  let rec state depth scope =
    match if depth = 0 then below 3 else below 6 with
    | 0 ->
        Printf.sprintf "{ %s with a = clamp %s; b = %s.a }" scope.state
          (integer 2 scope) scope.state
    | 1 ->
        Printf.sprintf "{ %s with b = clamp %s; on = %s }" scope.state
          (integer 2 scope) (boolean 1 scope)
    | 2 ->
        Printf.sprintf "{ a = %s.b; b = clamp %s; on = not %s.on; mode = %s }"
          scope.state (integer 1 scope) scope.state (pick modes)
    | 3 ->
        Printf.sprintf
          "(match %s.mode, %s.on with\n\
          \     | Low, true -> %s\n\
          \     | (_, false) -> %s\n\
          \     | (Mid, _) -> %s\n\
          \     | High, _ -> %s)"
          scope.state scope.state (state 0 scope) (state 0 scope)
          (state 0 scope) (state 0 scope)
    | _ ->
        Printf.sprintf "(if %s then %s else %s)" (boolean 2 scope)
          (state (depth - 1) scope)
          (state (depth - 1) scope)
  in
  let name = Printf.sprintf "G%02d" seed in
  let plain = { integers = []; state = "s" } in
  let limit = below (cap + 1) in
  let numbers = List.sort_uniq compare [ below 4; below 4 - 2 ] in
  let assertion =
    if seed mod 4 = 0 then
      Printf.sprintf "assert (s.a < %d || s.on);\n    " (cap - 1)
    else ""
  in
  let definition =
    String.concat "\n"
      [
        Printf.sprintf "module %s = struct" name;
        "  type mode = Low | Mid | High";
        "  type t = { a : int; b : int; on : bool; mode : mode }";
        Printf.sprintf
          "  let clamp n = if n < 0 then 0 else if n > %d then %d else n" cap
          cap;
        Printf.sprintf "  let init = { a = %d; b = 0; on = %b; mode = %s }"
          (below 2)
          (below 2 = 0)
          (pick modes);
        Printf.sprintf "  let step (s : t) : t =\n    %s%s" assertion
          (state 2 plain);
        Printf.sprintf
          "  let set (s : t) (mode, on) : t =\n\
          \    let s = { s with mode; on } in\n\
          \    %s"
          (state 1 plain);
        Printf.sprintf "  let add (s : t) (n : int) : t =\n    %s"
          (state 1 { plain with integers = [ "n" ] });
        Printf.sprintf "  [@@tla.domain (\"n\", [%s])]"
          (String.concat "; " (List.map string_of_int numbers));
        Printf.sprintf
          "  let[@tla.invariant] limited (s : t) = s.a <= %d || s.on" limit;
        Printf.sprintf "  let[@tla.invariant] related (s : t) = %s"
          (boolean 1 plain);
        "end\n";
      ]
  in
  let argument n = if n < 0 then Printf.sprintf "(%d)" n else string_of_int n in
  let pairs =
    List.concat_map
      (fun mode -> List.map (fun on -> (mode, on)) [ false; true ])
      modes
  in
  let harness =
    String.concat "\n"
      ([
         Printf.sprintf
           "  Test_support.Native.Subject (%S, Generated_models.%s.{" name name;
         "    init;";
         "    actions = [ (\"step\", step);";
       ]
      @ List.map
          (fun (mode, on) ->
            Printf.sprintf "      (\"set (%s, %b)\", fun s -> set s (%s, %b));"
              mode on mode on)
          pairs
      @ List.map
          (fun n ->
            Printf.sprintf "      (\"add %s\", fun s -> add s %s);" (argument n)
              (argument n))
          numbers
      @ [
          "    ];";
          Printf.sprintf
            "    properties = [ (\"Generated_models.%s.limited\", limited); \
             (\"Generated_models.%s.related\", related) ];"
            name name;
          "    show = (fun s -> Printf.sprintf \"{ a = %d; b = %d; on = %b; \
           mode = %s }\" s.a s.b s.on (match s.mode with Low -> \"Low\" | Mid \
           -> \"Mid\" | High -> \"High\"));";
          "  });";
        ])
  in
  (definition, harness)

let () =
  let output = if Sys.argv.(1) = "models" then Models else Harness in
  let models = List.init count (fun index -> model (index + 1)) in
  match output with
  | Models -> List.iter (fun (definition, _) -> print_endline definition) models
  | Harness ->
      print_endline "let subjects = [";
      List.iter (fun (_, harness) -> print_endline harness) models;
      print_endline "]"
