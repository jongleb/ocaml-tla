open Ocaml_tla_core
open Ocaml_tla_frontend
open Ocaml_tla_tlc

type status =
  | Ok
  | Violation
  | Invalid_model
  | Tool_error
  | Inconclusive
  | Inspected
  | Emitted

type input = Source | Artifact

type t = {
  status : status;
  input : input;
  analysis : Analysis.t option;
  diagnostics : Diagnostic.t list;
  run : Checker.run option;
  witness : Replay.witness option;
}

type assumption = {
  kind : string;
  description : string;
  details : (string * Yojson.Safe.t) list;
}
(** One fact the result depends on. *)

let exit_code = function
  | Ok | Inspected | Emitted -> 0
  | Violation -> 1
  | Invalid_model -> 2
  | Tool_error -> 3
  | Inconclusive -> 4

let values_text values = String.concat ", " (List.map Value.to_ocaml values)

let assumptions t =
  let of_analysis (analysis : Analysis.t) =
    let domain (action : Analysis.action) (parameter : Analysis.parameter) =
      match parameter.domain with
      | Missing _ -> None
      | Values values ->
          Some
            {
              kind = "domain";
              description =
                Printf.sprintf "%s is called with %s in {%s}" action.action_name
                  parameter.name (values_text values);
              details =
                [
                  ("action", `String action.action_name);
                  ("parameter", `String parameter.name);
                  ("values", `List (List.map Value.to_json values));
                ];
            }
    in
    let temporal = Model.temporal analysis.properties in
    let fairness (action : Analysis.action) =
      let assumed (strength : Model.fairness) =
        let strength, description =
          match strength with
          | Weak ->
              ( "weak",
                Printf.sprintf
                  "%s is called at some point, unless it stops being able to \
                   change the state"
                  action.action_name )
          | Strong ->
              ( "strong",
                Printf.sprintf
                  "%s is called at some point, if again and again it is able \
                   to change the state"
                  action.action_name )
        in
        {
          kind = "fairness";
          description;
          details =
            [
              ("action", `String action.action_name);
              ("strength", `String strength);
            ];
        }
      in
      match temporal with
      | [] -> None
      | _ :: _ -> Option.map assumed action.fairness
    in
    List.map
      (fun name ->
        {
          kind = "opaque";
          description =
            Printf.sprintf
              "%s is opaque; its module's functions returning it neither fail \
               nor have effects"
              name;
          details = [ ("type", `String name) ];
        })
      analysis.opaque
    @ List.map
        (fun reason ->
          let units =
            List.filter_map
              (fun (startup : Analysis.startup) ->
                if String.equal startup.reason reason then Some startup.started
                else None)
              analysis.trusted
          in
          {
            kind = "startup";
            description =
              Printf.sprintf "starting %s is harmless; not shown because of: %s"
                (String.concat ", " units) reason;
            details =
              [ ("units", `List (List.map (fun name -> `String name) units)) ];
          })
        (List.sort_uniq String.compare
           (List.map
              (fun (startup : Analysis.startup) -> startup.reason)
              analysis.trusted))
    @ List.map
        (fun ({ text; span; _ } : Model.choice) ->
          {
            kind = "choice";
            description =
              Printf.sprintf
                "%s at %s may be true or false every time; evaluating it \
                 neither fails nor has effects"
                text (Span.to_string span);
            details =
              [ ("expression", `String text); ("source", Span.to_json span) ];
          })
        analysis.choices
    @ [
        {
          kind = "integer_range";
          description =
            Printf.sprintf
              "integers stay within %d..%d; leaving it is inconclusive"
              Safe_int.minimum Safe_int.maximum;
          details =
            [
              ("minimum", `Int Safe_int.minimum);
              ("maximum", `Int Safe_int.maximum);
            ];
        };
        {
          kind = "scope";
          description =
            (match temporal with
            | [] ->
                "safety of sequential calls to the listed actions, starting \
                 from init"
            | _ :: _ ->
                "runs of sequential calls to the listed actions, starting from \
                 init; they may stop at any point unless a fair action can \
                 still change the state");
          details = [];
        };
        (match t.input with
        | Source ->
            {
              kind = "input";
              description =
                "artifacts were rebuilt by Dune from current sources";
              details = [];
            }
        | Artifact ->
            {
              kind = "input";
              description = "the result applies to the given compiled artifacts";
              details = [];
            });
      ]
    @ List.filter_map fairness analysis.actions
    @ List.concat_map
        (fun (action : Analysis.action) ->
          List.filter_map (domain action) action.parameters)
        analysis.actions
  in
  Option.fold ~none:[] ~some:of_analysis t.analysis

let site_text (site : Site.t) =
  match site.kind with
  | Assertion ->
      Printf.sprintf "assertion failed in %s at %s" site.owner
        (Span.to_string site.span)
  | Raise ->
      Printf.sprintf "an exception raised in %s at %s" site.owner
        (Span.to_string site.span)
  | Range ->
      Printf.sprintf "integer range exceeded in %s at %s" site.owner
        (Span.to_string site.span)
  | Items ->
      Printf.sprintf
        "a list in %s has more items than [@tla.either] allows for at %s; \
         write [@tla.either 6] to allow for 6"
        site.owner (Span.to_string site.span)
  | Depth ->
      Printf.sprintf "more than %d nested calls of %s from %s" Model.deepest
        site.owner (Span.to_string site.span)

let extent_text = function
  | Model.Once _ -> None
  | Item n -> Some (Printf.sprintf "item %d" n)
  | Item_from_end n -> Some (Printf.sprintf "item %d from the end" n)

let fault_text = function
  | Fault.At site | Raised { site = { kind = Assertion; _ } as site; _ } ->
      site_text site
  | Raised { site; exception_ } ->
      Printf.sprintf "uncaught exception %s, raised in %s at %s"
        (Value.to_ocaml exception_)
        site.owner (Span.to_string site.span)
  | Unordered (a, b) ->
      Printf.sprintf
        "the result depends on OCaml's unspecified evaluation order: %s, or %s"
        (site_text a) (site_text b)

let call_text = function
  | Replay.Init -> "init"
  | Action { action; arguments; _ } ->
      String.concat " " (action.name :: List.map Value.to_argument arguments)
