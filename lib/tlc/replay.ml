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
type continuation = Stops | Repeats of { from : int; call : call }

type finding =
  | Property_violated of Model.property
  | Never_fulfilled of {
      property : Model.property;
      continuation : continuation;
    }
  | Evaluation_failed of Fault.t

type witness = { finding : finding; steps : step list }

(** One state as TLC reported it. *)
type observed =
  | Normal of Value.t
  | Faulted of { tag : string; last : Yojson.Safe.t }

(** Whether the trace ends or goes back to one of its states. *)
type shape = Finite | Lasso of { back : int; label : Model.action option }

let run (spec : Spec.t) ~checks json =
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
  let* labels, shape =
    let label action =
      Option.bind (member "name" action) (function
        | `String name -> List.assoc_opt name spec.actions
        | _ -> None)
    in
    let labels =
      List.map (function `List [ _; action; _ ] -> label action | _ -> None)
    in
    let count = List.length states in
    match member "action" counterexample with
    | Some (`List actions) when List.length actions = count - 1 ->
        Ok (labels actions, Finite)
    | Some (`List actions) when List.length actions = count -> (
        match List.rev actions with
        | `List [ `List (`Int last :: _); action; `List (`Int back :: _) ]
          :: earlier
          when last = count && back >= 1 && back <= count ->
            Ok
              ( labels (List.rev earlier),
                Lasso { back = back - 1; label = label action } )
        | _ -> Error "the TLC trace does not say where it goes back to")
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
    | (Every_state | Eventually | Leads_to), state :: _ ->
        Ok (call property.func [ state ])
    | Every_step, after :: before :: _ ->
        Ok (call property.func [ before; after ])
    | (Every_state | Eventually | Leads_to), [] | Every_step, ([] | [ _ ]) ->
        Error ("the TLC trace is too short for " ^ property.name)
  in
  let last = (List.nth steps (List.length steps - 1)).outcome in
  let unfulfilled back label (properties : Model.property * Model.property list)
      =
    let path = List.rev reached in
    let cycle = List.filteri (fun index _ -> index >= back) path in
    let first = List.hd cycle and final = List.hd reached in
    let rec moves = function
      | before :: (after :: _ as rest) -> (before, after) :: moves rest
      | [ _ ] when List.compare_length_with cycle 1 > 0 -> [ (final, first) ]
      | [ _ ] | [] -> []
    in
    let moves = moves cycle in
    let* () =
      let results (action : Model.action) before =
        List.map
          (fun input -> call action.func (before :: Model.values input))
          (Model.inputs model action)
      in
      let neglected (action : Model.action) =
        let taken =
          List.exists
            (fun (before, after) ->
              before <> after && List.mem (Ok after) (results action before))
            moves
        in
        let able state =
          List.exists (fun result -> result <> Ok state) (results action state)
        in
        match action.fairness with
        | None -> false
        | Some Weak -> (not taken) && List.for_all able cycle
        | Some Strong -> (not taken) && List.exists able cycle
      in
      Option.fold ~none:(Ok ())
        ~some:(fun (action : Model.action) ->
          Error ("the TLC trace is not fair to " ^ action.name))
        (List.find_opt neglected model.actions)
    in
    let* continuation =
      match moves with
      | [] -> Ok Stops
      | _ :: _ ->
          let* { call; _ } =
            transition (List.length path) final (Normal first) label
          in
          Ok (Repeats { from = back; call })
    in
    let fails (property : Model.property) =
      let answers state = call property.func [ state ] in
      match property.scope with
      | Every_state | Every_step -> false
      | Eventually ->
          List.for_all (fun state -> answers state = Ok (Bool false)) path
      | Leads_to ->
          let unmet state =
            match answers state with
            | Ok (Tuple [ _; Bool false ]) -> true
            | Ok _ | Error _ -> false
          in
          let caused state =
            match answers state with
            | Ok (Tuple [ Bool true; _ ]) -> true
            | Ok _ | Error _ -> false
          in
          let rec pending = function
            | [] -> false
            | state :: rest ->
                (caused state && List.for_all unmet (state :: rest))
                || pending rest
          in
          List.for_all unmet cycle && pending path
    in
    let first, others = properties in
    Option.to_result
      ~none:
        ("replay finds that "
        ^ String.concat " and "
            (List.map (fun (p : Model.property) -> p.name) (first :: others))
        ^ " holds")
      (Option.map
         (fun property -> Never_fulfilled { property; continuation })
         (List.find_opt fails (first :: others)))
  in
  let* blamed =
    let first, others = checks in
    let meaning check =
      Option.to_result
        ~none:("TLC reported an unknown property " ^ check)
        (List.assoc_opt check spec.checks)
    in
    let* first = meaning first in
    let* others = all meaning others in
    Ok (first, others)
  in
  let* finding =
    match (blamed, last, shape) with
    | ( (Holds ({ scope = Eventually | Leads_to; _ } as property), others),
        Reached _,
        Lasso { back; label } ) ->
        let* others =
          all
            (function
              | Spec.Holds ({ scope = Eventually | Leads_to; _ } as property) ->
                  Ok property
              | Holds _ | Evaluates _ | No_fault ->
                  Error "TLC blames different kinds of properties at once")
            others
        in
        unfulfilled back label (property, others)
    | (Holds { scope = Eventually | Leads_to; name; _ }, _), _, _ ->
        Error ("the TLC trace for " ^ name ^ " does not go on forever")
    | _, _, Lasso _ | (_, _ :: _), _, _ ->
        Error "the TLC trace does not fit the property it breaks"
    | (Holds property, []), Reached _, Finite -> (
        let* result = evaluate property in
        match result with
        | Ok (Bool false) -> Ok (Property_violated property)
        | Ok _ | Error _ ->
            Error ("replay finds that " ^ property.name ^ " holds"))
    | (Evaluates property, []), Reached _, Finite -> (
        let* result = evaluate property in
        match result with
        | Error fault -> Ok (Evaluation_failed fault)
        | Ok _ ->
            Error ("replay evaluates " ^ property.name ^ " without failure"))
    | (No_fault, []), Failed fault, Finite -> Ok (Evaluation_failed fault)
    | (No_fault, []), Reached _, Finite ->
        Error "TLC reported a fault that replay lacks"
    | ((Holds _ | Evaluates _), []), Failed _, Finite ->
        Error "TLC blames a property for a failed call"
  in
  Ok { finding; steps }
