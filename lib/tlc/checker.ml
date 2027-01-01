open Ocaml_tla_emit
open Ocaml_tla_process

type retention = Keep | Remove
type settings = { jar : string; timeout : float; retention : retention }

type run = {
  version : string option;
  statistics : Messages.statistics option;
  depth : int option;
  kept : string option;
}

type verdict =
  | Completed
  | Found of Replay.witness
  | Timed_out
  | Exhausted of string
  | Broken of string

let check settings (spec : Spec.t) =
  let rec remove path =
    match Unix.lstat path with
    | { st_kind = S_DIR; _ } ->
        Array.iter
          (fun name -> remove (Filename.concat path name))
          (Sys.readdir path);
        Unix.rmdir path
    | _ -> Unix.unlink path
  in
  let directory = Filename.temp_dir "ocaml-tla-" "" in
  let file name = Filename.concat directory name in
  let write name contents =
    Out_channel.with_open_bin (file name) (fun channel ->
        Out_channel.output_string channel contents)
  in
  let run verdict messages statistics =
    ( verdict,
      {
        version = Messages.version messages;
        statistics;
        depth = Messages.depth messages;
        kept =
          (match settings.retention with
          | Keep -> Some directory
          | Remove -> None);
      } )
  in
  let excerpt text =
    let text = String.trim text in
    if String.length text > 2000 then String.sub text 0 2000 ^ "..." else text
  in
  let witness checks =
    match
      In_channel.with_open_bin (file "trace.json") In_channel.input_all
      |> Yojson.Safe.from_string
    with
    | json ->
        Result.fold
          ~ok:(fun witness -> Found witness)
          ~error:(fun reason -> Broken reason)
          (Replay.run spec ~checks json)
    | exception Sys_error _ -> Broken "TLC reported a violation without a trace"
    | exception Yojson.Json_error message ->
        Broken ("the TLC trace is not valid JSON: " ^ message)
  in
  let interpret exit_code (output : Child.output) =
    write "tlc.stdout" output.stdout;
    write "tlc.stderr" output.stderr;
    match Messages.parse output.stdout with
    | Error reason -> run (Broken reason) [] None
    | Ok [] ->
        run
          (Broken
             (Printf.sprintf "java exited with status %d: %s" exit_code
                (excerpt (output.stderr ^ output.stdout))))
          [] None
    | Ok messages -> (
        match Messages.ending ~exit_code messages with
        | Completed statistics -> run Completed messages (Some statistics)
        | Violated { checks; statistics } ->
            run (witness checks) messages statistics
        | Exhausted reason -> run (Exhausted reason) messages None
        | Broken reason -> run (Broken (excerpt reason)) messages None)
  in
  Fun.protect
    ~finally:(fun () ->
      match settings.retention with Keep -> () | Remove -> remove directory)
    (fun () ->
      write "Model.tla" spec.tla;
      write "Model.cfg" spec.cfg;
      write "Model.map.json" (Yojson.Safe.pretty_to_string spec.map ^ "\n");
      match
        Child.run ~directory ~timeout:settings.timeout
          [
            "java";
            "-Xss256m";
            "-XX:+UseParallelGC";
            "-Djava.io.tmpdir=" ^ directory;
            "-cp";
            settings.jar;
            "tlc2.TLC";
            "-workers";
            "1";
            "-tool";
            "-fp";
            "0";
            "-metadir";
            file "states";
            "-config";
            "Model.cfg";
            "-dumpTrace";
            "json";
            "trace.json";
            "Model.tla";
          ]
      with
      | Exited (code, output) -> interpret code output
      | Timed_out _ -> run Timed_out [] None
      | Output_limit _ -> run (Broken "TLC wrote too much output") [] None
      | Signaled _ -> run (Broken "java was killed by a signal") [] None
      | Not_started reason -> run (Broken reason) [] None)
