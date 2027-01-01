open Ocaml_tla_core
open Ocaml_tla_frontend

let load ~artifact ?policy module_name =
  let store = Unit_store.create [ Filename.dirname artifact ] in
  let split = String.split_on_char '.' in
  let analysis =
    Analysis.run
      {
        unit = Compiled_unit.load artifact;
        store;
        module_path = Option.fold ~none:[] ~some:split module_name;
        policies =
          List.map
            (fun path : Analysis.policy ->
              { path = split path; scope = Every_state })
            (Option.to_list policy);
        overrides = [];
        assumed_fair = [];
        locate_unit = (fun name -> Ok name);
      }
  in
  let failed diagnostics =
    Suite.fail "%s"
      (String.concat "\n" (List.map Diagnostic.to_string diagnostics))
  in
  match Result.map Analysis.checkable analysis with
  | Ok (Ok model) -> model
  | Ok (Error diagnostics) -> failed diagnostics
  | Error diagnostic -> failed [ diagnostic ]

let explore (model : Model.t) =
  let run id arguments =
    match Eval.call model.functions id arguments with
    | Ok value -> value
    | Error (Raised _) -> assert false
    | Error fault -> Suite.fail "unexpected fault %s" (Fault.tag fault)
  in
  let calls (action : Model.action) =
    List.map
      (fun (input : Model.input) ->
        ( String.concat " "
            (action.name :: List.map Value.to_argument input.arguments),
          fun state -> run action.func (state :: Model.values input) ))
      (Model.inputs model action)
  in
  Native.explore
    {
      init = run model.init [];
      actions = List.concat_map calls model.actions;
      properties =
        List.filter_map
          (fun (p : Model.property) ->
            match p.scope with
            | Every_state ->
                Some (p.name, fun state -> run p.func [ state ] = Bool true)
            | Every_step | Eventually | Leads_to -> None)
          model.properties;
      steps =
        List.filter_map
          (fun (p : Model.property) ->
            match p.scope with
            | Every_state | Eventually | Leads_to -> None
            | Every_step ->
                Some
                  ( p.name,
                    fun before after -> run p.func [ before; after ] = Bool true
                  ))
          model.properties;
      show = Value.to_ocaml;
    }
