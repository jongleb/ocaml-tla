open Ocaml_tla_core
open Ocaml_tla_frontend
open Ocaml_tla_tlc
open Report

let print t =
  let line format = Printf.printf (format ^^ "\n") in
  let title =
    match t.status with
    | Ok -> "OK"
    | Violation -> "VIOLATION"
    | Invalid_model -> "INVALID MODEL"
    | Tool_error -> "TOOL ERROR"
    | Inconclusive -> "INCONCLUSIVE"
    | Inspected -> "MODEL"
    | Emitted -> "EMITTED"
  in
  let root =
    Option.fold ~none:""
      ~some:(fun (a : Analysis.t) -> "  " ^ a.root)
      t.analysis
  in
  (match t.witness with
  | Some
      {
        finding = Property_violated property | Never_fulfilled { property; _ };
        _;
      } ->
      line "%s  %s  (%s)" title property.name (Span.to_string property.span)
  | Some { finding = Evaluation_failed fault; _ } ->
      line "%s  %s" title (fault_text fault)
  | None -> line "%s%s" title root);
  let steps =
    Option.fold ~none:[]
      ~some:(fun (witness : Replay.witness) -> witness.steps)
      t.witness
  in
  let width =
    List.fold_left
      (fun width (step : Replay.step) ->
        max width (String.length (call_text step.call)))
      11 steps
  in
  let rec since before after =
    let whole = Value.to_ocaml after in
    match (before, after) with
    | Value.Record earlier, Value.Record fields when String.length whole > 100
      -> (
        let change (name, value) =
          let before = List.assoc name earlier in
          if before = value then None
          else Some (name ^ " = " ^ since before value)
        in
        match List.filter_map change fields with
        | [] -> "the same state"
        | changes when List.compare_lengths changes fields = 0 ->
            "{ " ^ String.concat "; " changes ^ " }"
        | changes -> "{ ... with " ^ String.concat "; " changes ^ " }")
    | _ -> whole
  in
  let states =
    List.map
      (fun (step : Replay.step) ->
        match step.outcome with Reached state -> Some state | Failed _ -> None)
      steps
  in
  List.iteri
    (fun index (step : Replay.step) ->
      let outcome =
        match step.outcome with
        | Reached state ->
            Option.fold ~none:(Value.to_ocaml state)
              ~some:(fun before -> since before state)
              (if index = 0 then None else List.nth states (index - 1))
        | Failed fault -> fault_text fault
      in
      let decided, note =
        match step.call with
        | Init -> ([], "")
        | Action { decisions; certainty; _ } ->
            ( decisions,
              match certainty with
              | Only_call -> ""
              | One_of count ->
                  Printf.sprintf "   (one of %d calls with this result)" count
            )
      in
      line "%d  %-*s  %s%s" index width (call_text step.call) outcome note;
      List.iter
        (fun (({ text; extent; _ } : Model.choice), decision) ->
          line "   when %s is %b%s" text decision
            (Option.fold ~none:"" ~some:(( ^ ) " for ") (extent_text extent)))
        decided)
    steps;
  Option.iter
    (fun (witness : Replay.witness) ->
      match witness.finding with
      | Never_fulfilled { continuation = Stops; _ } ->
          line "   then the state never changes again"
      | Never_fulfilled { continuation = Repeats { from; call }; _ } ->
          line "   then %s leads back to %d, and so on forever" (call_text call)
            from
      | Property_violated _ | Evaluation_failed _ -> ())
    t.witness;
  let describe (analysis : Analysis.t) =
    line "state      %s"
      (Option.fold ~none:"unknown" ~some:Ty.to_string analysis.state);
    line "init       %s"
      (Option.fold ~none:"unknown"
         ~some:(fun (name, span) ->
           Printf.sprintf "%s  (%s)" name (Span.to_string span))
         analysis.init);
    let parameter (p : Analysis.parameter) =
      match p.domain with
      | Values values ->
          Printf.sprintf "%s:%s in {%s}" p.name p.type_name (values_text values)
      | Missing _ -> Printf.sprintf "%s:%s without a domain" p.name p.type_name
    in
    List.iter
      (fun (action : Analysis.action) ->
        line "action     %s%s  (%s)"
          (String.concat " "
             (action.action_name :: List.map parameter action.parameters))
          (Option.fold ~none:""
             ~some:(fun (strength : Model.fairness) ->
               match strength with
               | Weak -> ", fair"
               | Strong -> ", strongly fair")
             action.fairness)
          (Span.to_string action.action_span))
      analysis.actions;
    List.iter
      (fun (p : Model.property) ->
        line "%-10s %s  (%s)"
          (match p.scope with
          | Leads_to -> "leads to"
          | Every_state | Every_step | Eventually -> Model.scope_name p.scope)
          p.name (Span.to_string p.span))
      analysis.properties;
    List.iter
      (fun (site : Site.t) ->
        line "assertion  %s  (%s)" site.owner (Span.to_string site.span))
      analysis.assertions;
    List.iter
      (fun ({ export; reason } : Analysis.exclusion) ->
        line "excluded   %s: %s" export reason)
      analysis.excluded;
    List.iter (line "uses       %s") analysis.dependencies;
    List.iter
      (fun ({ unit_name; path } : Analysis.artifact) ->
        line "artifact   %s  %s" unit_name path)
      analysis.artifacts
  in
  (match t.status with
  | Inspected | Emitted | Ok -> Option.iter describe t.analysis
  | Violation | Invalid_model | Tool_error | Inconclusive -> ());
  Option.iter
    (fun (run : Checker.run) ->
      Option.iter
        (fun (s : Messages.statistics) ->
          line "states     %d distinct, %d generated" s.distinct s.generated)
        run.statistics;
      Option.iter (line "kept       %s") run.kept)
    t.run;
  (match t.status with
  | Invalid_model | Tool_error -> ()
  | Ok | Violation | Inconclusive | Inspected | Emitted ->
      List.iter (fun a -> line "assuming   %s" a.description) (assumptions t));
  List.iter (fun d -> line "%s" (Diagnostic.to_string d)) t.diagnostics
