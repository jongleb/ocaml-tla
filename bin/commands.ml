open Ocaml_tla_core
open Ocaml_tla_frontend
open Ocaml_tla_emit
open Ocaml_tla_tlc

type format = Text | Json

type selection = {
  file : string;
  module_path : string list;
  includes : string list;
  policies : Analysis.policy list;
  overrides : Analysis.override list;
  assumed_fair : Analysis.assumed_fair list;
  format : format;
}
(** The options shared by every command. *)

type backend = {
  timeout : float;
  jar : string option;
  retention : Checker.retention;
}

let failure ?analysis input status diagnostics : Report.t =
  { status; input; analysis; diagnostics; run = None; witness = None }

let analyse selection =
  let request unit store locate_unit : Analysis.request =
    {
      unit;
      store;
      module_path = selection.module_path;
      policies = selection.policies;
      overrides = selection.overrides;
      assumed_fair = selection.assumed_fair;
      locate_unit;
    }
  in
  let with_unit input artifact directories locate_unit =
    let store = Unit_store.create (directories @ selection.includes) in
    let analysed =
      match Compiled_unit.load artifact with
      | unit -> Analysis.run (request unit store (locate_unit store))
      | exception Reject.Rejected diagnostic -> Error diagnostic
    in
    Result.map (fun analysis -> (input, analysis)) analysed
    |> Result.map_error (fun diagnostic -> (input, diagnostic))
  in
  match Filename.extension selection.file with
  | ".cmt" ->
      with_unit Report.Artifact selection.file
        [ Filename.dirname selection.file ]
        (fun store name ->
          match Unit_store.exists store name with
          | `Present -> Ok name
          | `Absent ->
              Error
                (Printf.sprintf
                   "no artifact for unit %s; add its directory with -I" name))
  | ".ml" -> (
      match
        Dune_workspace.prepare ~source:selection.file
          ~extra:
            (List.filter_map
               (fun ({ path; _ } : Analysis.policy) -> List.nth_opt path 0)
               selection.policies)
      with
      | Error diagnostic -> Error (Report.Source, diagnostic)
      | Ok (workspace, artifact) ->
          with_unit Report.Source artifact
            (Dune_workspace.directories workspace) (fun store name ->
              match Dune_workspace.locate_unit workspace name with
              | Ok _ as located -> located
              | Error reason -> (
                  match Unit_store.exists store name with
                  | `Present -> Ok name
                  | `Absent -> Error reason)))
  | _ ->
      Error
        ( Report.Artifact,
          Diagnostic.error "unsupported_input"
            (selection.file
           ^ ": expected an .ml file in a Dune project or a .cmt file") )

let finish selection report =
  (match selection.format with
  | Text -> Text_report.print report
  | Json -> Json_report.print report);
  Report.exit_code report.status

let inspect selection =
  finish selection
    (match analyse selection with
    | Error (input, diagnostic) -> failure input Invalid_model [ diagnostic ]
    | Ok (input, analysis) ->
        let status =
          Option.fold ~none:Report.Invalid_model
            ~some:(fun _ -> Report.Inspected)
            analysis.state
        in
        failure ~analysis input status analysis.diagnostics)

let with_specification selection continue =
  finish selection
    (match analyse selection with
    | Error (input, diagnostic) -> failure input Invalid_model [ diagnostic ]
    | Ok (input, analysis) -> (
        match Analysis.checkable analysis with
        | Error diagnostics ->
            let warnings =
              List.filter
                (fun (d : Diagnostic.t) -> d.severity = Warning)
                analysis.diagnostics
            in
            failure ~analysis input Invalid_model (diagnostics @ warnings)
        | Ok model -> continue input analysis (Spec.of_model model)))

let emit selection out_dir =
  with_specification selection (fun input analysis spec ->
      let directory =
        Option.value ~default:(Filename.concat "_out" analysis.root) out_dir
      in
      let files =
        [
          ("Model.tla", spec.tla);
          ("Model.cfg", spec.cfg);
          ("Model.map.json", Yojson.Safe.pretty_to_string spec.map ^ "\n");
        ]
      in
      let path name = Filename.concat directory name in
      let rec make_directory directory =
        if not (Sys.file_exists directory) then (
          make_directory (Filename.dirname directory);
          Sys.mkdir directory 0o755)
      in
      let ownership () =
        let existing =
          List.filter (fun (name, _) -> Sys.file_exists (path name)) files
        in
        match (existing, Yojson.Safe.from_file (path "Model.map.json")) with
        | [], _ -> `Free
        | _, `Assoc fields
          when List.assoc_opt "generator" fields = Some (`String "ocaml-tla") ->
            `Free
        | _ -> `Taken
        | exception (Sys_error _ | Yojson.Json_error _) ->
            if existing = [] then `Free else `Taken
      in
      match ownership () with
      | `Taken ->
          failure ~analysis input Invalid_model
            [
              Diagnostic.error "output_exists"
                (directory
               ^ " holds Model files that ocaml-tla did not write; choose \
                  another --out-dir");
            ]
      | `Free -> (
          match
            make_directory directory;
            List.iter
              (fun (name, contents) ->
                Out_channel.with_open_bin (path name) (fun channel ->
                    Out_channel.output_string channel contents))
              files
          with
          | () ->
              prerr_endline ("wrote " ^ directory);
              failure ~analysis input Emitted analysis.diagnostics
          | exception Sys_error message ->
              failure ~analysis input Invalid_model
                [ Diagnostic.error "output_failed" message ]))

let check selection backend =
  with_specification selection (fun input analysis spec ->
      let report ?run ?witness status diagnostics : Report.t =
        {
          status;
          input;
          analysis = Some analysis;
          diagnostics = diagnostics @ analysis.diagnostics;
          run;
          witness;
        }
      in
      let cached () =
        let base =
          match Sys.getenv_opt "XDG_CACHE_HOME" with
          | Some directory when directory <> "" -> Some directory
          | Some _ | None ->
              Option.map
                (fun home -> Filename.concat home ".cache")
                (Sys.getenv_opt "HOME")
        in
        Option.map
          (fun base ->
            Filename.concat base "ocaml-tla/tla2tools-1.8.0/tla2tools.jar")
          base
      in
      let jar =
        List.find_map
          (fun candidate -> candidate ())
          [
            (fun () -> backend.jar);
            (fun () ->
              Option.bind (Sys.getenv_opt "TLA2TOOLS_JAR") (function
                | "" -> None
                | path -> Some path));
            cached;
          ]
      in
      match Option.map Unix.realpath jar with
      | None | (exception Unix.Unix_error _) ->
          report Tool_error
            [
              Diagnostic.error "missing_tlc"
                (Printf.sprintf
                   "no TLC jar%s; run scripts/setup-tlc.sh, set TLA2TOOLS_JAR \
                    or pass --tlc-jar"
                   (Option.fold ~none:"" ~some:(fun path -> " at " ^ path) jar));
            ]
      | Some jar -> (
          prerr_endline ("checking " ^ analysis.root ^ " with TLC");
          let verdict, run =
            Checker.check
              { jar; timeout = backend.timeout; retention = backend.retention }
              spec
          in
          match verdict with
          | Completed -> report ~run Ok []
          | Found
              ({ finding = Property_violated _ | Never_fulfilled _; _ } as
               witness)
          | Found ({ finding = Evaluation_failed (Raised _); _ } as witness) ->
              report ~run ~witness Violation []
          | Found ({ finding = Evaluation_failed _; _ } as witness) ->
              report ~run ~witness Inconclusive []
          | Timed_out ->
              report ~run Inconclusive
                [
                  Diagnostic.error "timeout"
                    (Printf.sprintf "TLC did not finish within %g seconds"
                       backend.timeout);
                ]
          | Exhausted reason ->
              report ~run Inconclusive
                [ Diagnostic.error "resources_exhausted" reason ]
          | Broken reason ->
              report ~run Tool_error
                [ Diagnostic.error "backend_failed" reason ]))
