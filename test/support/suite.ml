type test = { name : string; body : unit -> unit }

exception Failed of string

let test name body = { name; body }
let fail format = Printf.ksprintf (fun message -> raise (Failed message)) format

let equal what ~expected actual =
  if not (String.equal expected actual) then
    fail "%s: expected %s, got %s" what expected actual

let contains text ~part =
  match Str.search_forward (Str.regexp_string part) text 0 with
  | _ -> ()
  | exception Not_found -> fail "expected %S inside:\n%s" part text

let run ~jobs tests =
  let attempt test =
    match test.body () with
    | () -> `Passed
    | exception error ->
        let reason =
          match error with
          | Failed message -> message
          | error -> Printexc.to_string error
        in
        Printf.printf "FAIL %s\n  %s\n%!" test.name reason;
        `Failed
  in
  let worker job =
    match Unix.fork () with
    | 0 ->
        let mine = List.filteri (fun i _ -> i mod jobs = job) tests in
        let failed = List.exists (( = ) `Failed) (List.map attempt mine) in
        Unix._exit (if failed then 1 else 0)
    | pid -> pid
  in
  flush_all ();
  let statuses =
    List.map (fun pid -> snd (Unix.waitpid [] pid)) (List.init jobs worker)
  in
  if List.for_all (( = ) (Unix.WEXITED 0)) statuses then
    Printf.printf "%d tests passed\n" (List.length tests)
  else exit 1
