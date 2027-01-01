open Ocaml_tla_core

type move = { action : Model.action; before : Value.t; after : Value.t }

let unfulfilled (model : Model.t) =
  let exception Failed of Fault.t in
  let call id arguments =
    match Eval.call model.functions id arguments with
    | Ok value -> value
    | Error fault -> raise (Failed fault)
  in
  let decide () =
    let init = call model.init [] in
    let moves_from before =
      List.concat_map
        (fun (action : Model.action) ->
          List.filter_map
            (fun input ->
              let after = call action.func (before :: Model.values input) in
              if after = before then None else Some { action; before; after })
            (Model.inputs model action))
        model.actions
      |> List.sort_uniq compare
    in
    let rec explore seen moves = function
      | [] -> (seen, moves)
      | state :: rest when List.mem state seen -> explore seen moves rest
      | state :: rest ->
          let found = moves_from state in
          explore (state :: seen) (found @ moves)
            (List.map (fun move -> move.after) found @ rest)
    in
    let states, moves = explore [] [] [ init ] in
    let within region =
      List.filter
        (fun { before; after; _ } ->
          List.mem before region && List.mem after region)
        moves
    in
    let reachable region starts =
      let moves = within region in
      let rec grow seen = function
        | [] -> seen
        | state :: rest when List.mem state seen -> grow seen rest
        | state :: rest ->
            grow (state :: seen)
              (List.filter_map
                 (fun { before; after; _ } ->
                   if before = state then Some after else None)
                 moves
              @ rest)
      in
      grow [] starts
    in
    let rec components region = function
      | [] -> []
      | state :: rest ->
          let forward = reachable region [ state ] in
          let component =
            List.filter
              (fun other -> List.mem state (reachable region [ other ]))
              forward
          in
          component
          :: components region
               (List.filter (fun other -> not (List.mem other component)) rest)
    in
    let rec fair_run region =
      List.find_map
        (fun component ->
          let inside = within component in
          let able (action : Model.action) =
            List.filter
              (fun state ->
                List.exists
                  (fun move ->
                    String.equal move.action.name action.name
                    && move.before = state)
                  moves)
              component
          in
          let neglected strength =
            List.filter
              (fun (action : Model.action) ->
                action.fairness = Some strength
                && not
                     (List.exists
                        (fun move -> String.equal move.action.name action.name)
                        inside))
              model.actions
          in
          let starved =
            List.exists
              (fun action -> List.compare_lengths (able action) component = 0)
              (neglected Weak)
          in
          match (starved, List.concat_map able (neglected Strong)) with
          | true, _ -> None
          | false, [] -> Some component
          | false, avoided ->
              fair_run
                (List.filter
                   (fun state -> not (List.mem state avoided))
                   component))
        (components region region)
    in
    List.filter
      (fun (property : Model.property) ->
        let answers state = call property.func [ state ] in
        let unmet, starts =
          match property.scope with
          | Every_state | Every_step -> ([], [])
          | Eventually ->
              let unmet =
                List.filter (fun state -> answers state = Bool false) states
              in
              (unmet, List.filter (( = ) init) unmet)
          | Leads_to ->
              let unmet =
                List.filter
                  (fun state ->
                    match answers state with
                    | Tuple [ _; Bool false ] -> true
                    | _ -> false)
                  states
              in
              ( unmet,
                List.filter
                  (fun state -> answers state = Tuple [ Bool true; Bool false ])
                  unmet )
        in
        Option.is_some (fair_run (reachable unmet starts)))
      model.properties
  in
  match decide () with
  | broken -> Ok broken
  | exception Failed fault -> Error fault
