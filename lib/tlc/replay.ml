open Ocaml_tla_core
open Ocaml_tla_emit

type certainty = Only_call | One_of of int

type call =
  | Init
  | Action of {
      action : Model.action;
      arguments : Value.t list;
      decisions : (Model.choice * bool) list;
      certainty : certainty;
    }

type outcome = Reached of Value.t | Failed of Fault.t
type step = { call : call; outcome : outcome }

type finding =
  | Property_violated of Model.property
  | Evaluation_failed of Fault.t

type witness = { finding : finding; steps : step list }

(** One state as TLC reported it. *)
type observed =
  | Normal of Value.t
  | Faulted of { tag : string; last : Yojson.Safe.t }

let run (spec : Spec.t) ~check json =
  let ( let* ) = Result.bind in
  let model = spec.model in
  let rec all visit = function
    | [] -> Ok []
    | item :: rest ->
        let* value = visit item in
        let* values = all visit rest in
        Ok (value :: values)
  in
  let member name = function
    | `Assoc fields -> List.assoc_opt name fields
    | _ -> None
  in
  let require what found =
    Option.to_result ~none:("the TLC trace has no " ^ what) found
  in
  let observed position = function
    | `List [ `Int index; `Assoc variables ] when index = position + 1 -> (
        let* state = require "state variable" (List.assoc_opt "s" variables) in
        match (spec.fault_variable, variables) with
        | Absent, [ _ ] ->
            Result.map (fun v -> Normal v) (Encoding.of_json model.state state)
        | Tracked, [ _; _ ] -> (
            match List.assoc_opt "fault" variables with
            | Some (`String tag) when String.equal tag Spec.no_fault ->
                Result.map
                  (fun v -> Normal v)
                  (Encoding.of_json model.state state)
            | Some (`String tag) -> Ok (Faulted { tag; last = state })
            | Some _ | None -> Error "the TLC trace has no fault variable")
        | (Absent | Tracked), _ ->
            Error "the TLC trace has unexpected variables")
    | _ ->
        Error (Printf.sprintf "state %d of the TLC trace is malformed" position)
  in
  let* counterexample =
    require "counterexample" (member "counterexample" json)
  in
  let* states =
    match member "state" counterexample with
    | Some (`List (_ :: _ as states)) -> all Fun.id (List.mapi observed states)
    | _ -> Error "the TLC trace has no states"
  in
  let* labels =
    match member "action" counterexample with
    | Some (`List actions) when List.length actions = List.length states - 1 ->
        Ok
          (List.map
             (function
               | `List [ _; action; _ ] -> (
                   match member "name" action with
                   | Some (`String name) -> List.assoc_opt name spec.actions
                   | _ -> None)
               | _ -> None)
             actions)
    | _ -> Error "the TLC trace has missing transitions"
  in
  let call id arguments = Eval.call model.functions id arguments in
  let agrees before observed result =
    match (observed, result) with
    | Normal expected, Ok actual when expected = actual -> Some (Reached actual)
    | Faulted { tag; last }, Error fault when String.equal tag (Fault.tag fault)
      ->
        let unchanged =
          match before with
          | Some before -> Encoding.of_json model.state last = Ok before
          | None -> last = `String "no_state"
        in
        if unchanged then Some (Failed fault) else None
    | (Normal _ | Faulted _), _ -> None
  in
  let* first =
    Option.to_result ~none:"replay disagrees with TLC on the initial state"
      (agrees None (List.hd states) (call model.init []))
  in
  let transition position before observed label =
    let candidates =
      List.concat_map
        (fun (action : Model.action) ->
          List.filter_map
            (fun input ->
              Option.map
                (fun outcome -> (action, input, outcome))
                (agrees (Some before) observed
                   (call action.func (before :: Model.values input))))
            (Model.inputs model action))
        model.actions
    in
    let preferred =
      List.filter
        (fun ((action : Model.action), _, _) ->
          Option.fold ~none:true
            ~some:(fun (labeled : Model.action) ->
              String.equal labeled.name action.name)
            label)
        candidates
    in
    match preferred with
    | [] ->
        Error
          (Printf.sprintf "replay cannot reproduce step %d of the TLC trace"
             position)
    | (action, { arguments; decisions }, outcome) :: _ ->
        let calls =
          List.sort_uniq compare
            (List.map
               (fun ((action : Model.action), (input : Model.input), _) ->
                 (action.name, input.arguments))
               candidates)
        in
        let certainty =
          match calls with
          | [ _ ] -> Only_call
          | calls -> One_of (List.length calls)
        in
        let alternatives =
          List.filter_map
            (fun ((other : Model.action), (input : Model.input), _) ->
              if
                String.equal other.name action.name
                && input.arguments = arguments
              then Some input.decisions
              else None)
            candidates
        in
        let widen (free, alike) position =
          let free = position :: free and alike = 2 * alike in
          let agreeing =
            List.filter
              (fun other ->
                List.for_all Fun.id
                  (List.mapi
                     (fun index decision ->
                       List.mem index free
                       || Bool.equal decision (List.nth decisions index))
                     other))
              alternatives
          in
          if List.length agreeing = alike then Some (free, alike) else None
        in
        let free, _ =
          List.fold_left
            (fun found position ->
              Option.value ~default:found (widen found position))
            ([], 1)
            (List.mapi (fun position _ -> position) decisions)
        in
        let decisions =
          List.filteri
            (fun position _ -> not (List.mem position free))
            (List.combine (Model.choices model action) decisions)
        in
        Ok
          { call = Action { action; arguments; decisions; certainty }; outcome }
  in
  let rec follow position previous observed labels =
    match (previous.outcome, observed, labels) with
    | _, [], _ -> Ok [ previous ]
    | Reached before, next :: rest, label :: labels ->
        let* step = transition position before next label in
        let* steps = follow (position + 1) step rest labels in
        Ok (previous :: steps)
    | Failed _, _ :: _, _ | Reached _, _ :: _, [] ->
        Error "the TLC trace continues after a failure"
  in
  let* steps =
    follow 1 { call = Init; outcome = first } (List.tl states) labels
  in
  let reached =
    List.filter_map
      (fun step ->
        match step.outcome with Reached state -> Some state | Failed _ -> None)
      (List.rev steps)
  in
  let evaluate (property : Model.property) =
    match (property.scope, reached) with
    | Every_state, state :: _ -> Ok (call property.func [ state ])
    | Every_step, after :: before :: _ ->
        Ok (call property.func [ before; after ])
    | Every_state, [] | Every_step, ([] | [ _ ]) ->
        Error ("the TLC trace is too short for " ^ property.name)
  in
  let last = (List.nth steps (List.length steps - 1)).outcome in
  let* finding =
    match (List.assoc_opt check spec.checks, last) with
    | None, _ -> Error ("TLC reported an unknown property " ^ check)
    | Some (Holds property), Reached _ -> (
        let* result = evaluate property in
        match result with
        | Ok (Bool false) -> Ok (Property_violated property)
        | Ok _ | Error _ ->
            Error ("replay finds that " ^ property.name ^ " holds"))
    | Some (Evaluates property), Reached _ -> (
        let* result = evaluate property in
        match result with
        | Error fault -> Ok (Evaluation_failed fault)
        | Ok _ ->
            Error ("replay evaluates " ^ property.name ^ " without failure"))
    | Some No_fault, Failed fault -> Ok (Evaluation_failed fault)
    | Some No_fault, Reached _ -> Error "TLC reported a fault that replay lacks"
    | Some (Holds _ | Evaluates _), Failed _ ->
        Error "TLC blames a property for a failed call"
  in
  Ok { finding; steps }
