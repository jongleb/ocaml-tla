open Ocaml_tla_core
open Ocaml_tla_frontend
open Ocaml_tla_tlc
open Report

let print t =
  let json : Yojson.Safe.t =
    let optional convert = Option.fold ~none:`Null ~some:convert in
    let source span = ("source", Span.to_json span) in
    let status =
      match t.status with
      | Ok -> "ok"
      | Violation -> "violation"
      | Invalid_model -> "invalid_model"
      | Tool_error -> "tool_error"
      | Inconclusive -> "inconclusive"
      | Inspected -> "inspected"
      | Emitted -> "emitted"
    in
    let model (a : Analysis.t) =
      let action (action : Analysis.action) =
        `Assoc
          [
            ("name", `String action.action_name);
            ( "parameters",
              `List
                (List.map
                   (fun (p : Analysis.parameter) ->
                     `Assoc
                       [
                         ("name", `String p.name);
                         ("type", `String p.type_name);
                         ( "domain",
                           match p.domain with
                           | Values values ->
                               `List (List.map Value.to_json values)
                           | Missing _ -> `Null );
                       ])
                   action.parameters) );
            ( "fairness",
              optional
                (fun (strength : Model.fairness) ->
                  `String
                    (match strength with Weak -> "weak" | Strong -> "strong"))
                action.fairness );
            source action.action_span;
          ]
      in
      let properties scope =
        `List
          (List.filter_map
             (fun (p : Model.property) ->
               if p.scope = scope then
                 Some (`Assoc [ ("name", `String p.name); source p.span ])
               else None)
             a.properties)
      in
      `Assoc
        [
          ("root", `String a.root);
          ( "artifacts",
            `List
              (List.map
                 (fun ({ unit_name; path } : Analysis.artifact) ->
                   `Assoc
                     [ ("unit", `String unit_name); ("path", `String path) ])
                 a.artifacts) );
          ("state_type", optional (fun ty -> `String (Ty.to_string ty)) a.state);
          ( "init",
            optional
              (fun (name, span) ->
                `Assoc [ ("name", `String name); source span ])
              a.init );
          ("actions", `List (List.map action a.actions));
          ("invariants", properties Every_state);
          ("steps", properties Every_step);
          ("eventually", properties Eventually);
          ("leads_to", properties Leads_to);
          ( "assertions",
            `List
              (List.map
                 (fun (site : Site.t) ->
                   `Assoc [ ("function", `String site.owner); source site.span ])
                 a.assertions) );
          ( "excluded",
            `List
              (List.map
                 (fun ({ export; reason } : Analysis.exclusion) ->
                   `Assoc
                     [ ("name", `String export); ("reason", `String reason) ])
                 a.excluded) );
          ( "dependencies",
            `List (List.map (fun name -> `String name) a.dependencies) );
        ]
    in
    let stats (run : Checker.run) =
      let count project =
        optional
          (fun (s : Messages.statistics) -> `Int (project s))
          run.statistics
      in
      `Assoc
        [
          ("distinct_states", count (fun s -> s.distinct));
          ("generated_states", count (fun s -> s.generated));
          ("depth", optional (fun depth -> `Int depth) run.depth);
          ("backend", optional (fun version -> `String version) run.version);
          ("artifacts_directory", optional (fun path -> `String path) run.kept);
        ]
    in
    let property (witness : Replay.witness) =
      let failure ?(details = []) kind name span =
        `Assoc
          ([ ("kind", `String kind); ("name", `String name); source span ]
          @ details)
      in
      match witness.finding with
      | Property_violated p | Never_fulfilled { property = p; _ } ->
          failure (Model.scope_name p.scope) p.name p.span
      | Evaluation_failed
          (Raised { site = { kind = Assertion; owner; span; _ }; _ }) ->
          failure "assertion" owner span
      | Evaluation_failed (Raised { site = { owner; span; _ }; exception_ }) ->
          failure "exception" owner span
            ~details:[ ("exception", `String (Value.to_ocaml exception_)) ]
      | Evaluation_failed (At { kind; owner; span; _ }) ->
          failure
            (match kind with
            | Assertion -> "assertion"
            | Raise -> "exception"
            | Range -> "integer_range"
            | Items -> "list_items"
            | Depth -> "call_depth")
            owner span
      | Evaluation_failed (Unordered (first, _)) ->
          failure "evaluation_order" first.owner first.span
    in
    let step index (step : Replay.step) =
      let arguments, decisions, span, alternatives =
        match step.call with
        | Init ->
            ( [],
              [],
              Option.bind t.analysis (fun (a : Analysis.t) ->
                  Option.map snd a.init),
              1 )
        | Action { action; arguments; decisions; certainty } ->
            ( List.map2
                (fun (p : Model.parameter) value ->
                  `Assoc
                    [
                      ("name", `String p.name);
                      ("type", `String (Ty.to_string p.ty));
                      ("value", Value.to_json value);
                    ])
                action.parameters arguments,
              List.map
                (fun ((choice : Model.choice), decision) ->
                  `Assoc
                    [
                      ("expression", `String choice.text);
                      ("value", `Bool decision);
                      ( "applies_to",
                        optional
                          (fun text -> `String text)
                          (extent_text choice.extent) );
                      source choice.span;
                    ])
                decisions,
              Some action.span,
              match certainty with Only_call -> 1 | One_of count -> count )
      in
      `Assoc
        [
          ("index", `Int index);
          ("call", `String (call_text step.call));
          ("arguments", `List arguments);
          ("choices", `List decisions);
          ( "state",
            match step.outcome with
            | Reached state -> Value.to_json state
            | Failed _ -> `Null );
          ( "failure",
            match step.outcome with
            | Reached _ -> `Null
            | Failed fault -> `String (fault_text fault) );
          ("matching_calls", `Int alternatives);
          ("source", optional Span.to_json span);
        ]
    in
    let loop (witness : Replay.witness) =
      let back from call =
        `Assoc
          [
            ("from", `Int from);
            ("call", optional (fun c -> `String (call_text c)) call);
          ]
      in
      match witness.finding with
      | Never_fulfilled { continuation = Stops; _ } ->
          back (List.length witness.steps - 1) None
      | Never_fulfilled { continuation = Repeats { from; call }; _ } ->
          back from (Some call)
      | Property_violated _ | Evaluation_failed _ -> `Null
    in
    `Assoc
      [
        ("schema_version", `Int 1);
        ("status", `String status);
        ("model", optional model t.analysis);
        ( "assumptions",
          `List
            (List.map
               (fun a ->
                 `Assoc
                   ([
                      ("kind", `String a.kind);
                      ("description", `String a.description);
                    ]
                   @ a.details))
               (assumptions t)) );
        ("diagnostics", `List (List.map Diagnostic.to_json t.diagnostics));
        ("stats", optional stats t.run);
        ("property", optional property t.witness);
        ( "trace",
          `List
            (Option.fold ~none:[]
               ~some:(fun (w : Replay.witness) -> List.mapi step w.steps)
               t.witness) );
        ("loop", optional loop t.witness);
      ]
  in
  print_endline (Yojson.Safe.pretty_to_string json)
