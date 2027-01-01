open Ocaml_tla_core

type override = {
  action : string;
  parameter : string;
  values : Annotation.literal list;
}

type policy = { path : string list; scope : Model.scope }
type assumed_fair = { action : string; strength : Model.fairness }

type request = {
  unit : Compiled_unit.t;
  store : Unit_store.t;
  module_path : string list;
  policies : policy list;
  overrides : override list;
  assumed_fair : assumed_fair list;
  locate_unit : string -> (string, string) result;
}

type domain = Values of Value.t list | Missing of string
type parameter = { name : string; type_name : string; domain : domain }

type action = {
  action_name : string;
  parameters : parameter list;
  fairness : Model.fairness option;
  action_span : Span.t;
}

type exclusion = { export : string; reason : string }
type startup = { started : string; reason : string }
type artifact = { unit_name : string; path : string }

type t = {
  root : string;
  artifacts : artifact list;
  state : Ty.t option;
  init : (string * Span.t) option;
  actions : action list;
  properties : Model.property list;
  excluded : exclusion list;
  dependencies : string list;
  opaque : string list;
  trusted : startup list;
  diagnostics : Diagnostic.t list;
  assertions : Site.t list;
  choices : Model.choice list;
  model : Model.t option;
}

let argument_limit = 10_000

let short_name (binding : Program.binding) =
  Option.value ~default:binding.qualified
    ( Typedtree.pat_bound_idents binding.definition.vb_pat |> List.map Ident.name
    |> fun names -> List.nth_opt names 0 )

let run request =
  let problems = ref [] in
  let report diagnostic = problems := diagnostic :: !problems in
  let attempt work =
    match work () with
    | result -> Some result
    | exception Reject.Rejected diagnostic ->
        report diagnostic;
        None
  in
  let analyse () =
    Unit_store.add request.store request.unit;
    Annotation.reject_misplaced request.unit;
    let opaques = Annotation.opaques request.unit in
    let world =
      Program.world request.store
        ~opaque:(List.map (fun (o : Annotation.opaque) -> o.type_name) opaques)
    in
    let view =
      Root.select (Program.index world request.unit) request.module_path
    in
    let exports = Export.all view in
    let bindings = Program.implementation_bindings view in
    let lowering = Lowering.create () in
    let state = attempt (fun () -> State.select view) in
    let used_overrides = ref [] in
    let init =
      Option.bind state (fun state ->
          attempt (fun () -> State.init view state bindings exports))
    in
    let init_function =
      Option.bind init (fun (binding, used_at) ->
          attempt (fun () -> Lowering.entry lowering binding used_at))
    in
    let excluded = ref [] in
    let exclude export reason = excluded := { export; reason } :: !excluded in
    let build_action name (binding : Program.binding) used_at
        (arrows : Type_lowering.arrows) successor =
      let location = binding.definition.vb_loc in
      let { Annotation.domains = annotated; fairness; _ } =
        Annotation.binding binding.definition.vb_attributes
      in
      let fairness =
        let strengths =
          List.map
            (fun ({ strength; _ } : Annotation.fairness) -> strength)
            (Option.to_list fairness)
          @ List.filter_map
              (fun ({ action; strength } : assumed_fair) ->
                if String.equal action name then Some strength else None)
              request.assumed_fair
        in
        List.find_opt (( = ) Model.Strong) strengths
        |> Option.fold ~none:(List.nth_opt strengths 0) ~some:Option.some
      in
      let requested =
        List.filter_map
          (fun ({ action; parameter; values } : override) ->
            if String.equal action name then (
              let subject = Printf.sprintf "%s.%s" name parameter in
              used_overrides := (action, parameter) :: !used_overrides;
              Some
                {
                  Annotation.parameter;
                  values = Annotation.checked_values subject values;
                  location = None;
                })
            else None)
          request.overrides
      in
      let domains = annotated @ requested in
      let names =
        match Lowering.callable binding with
        | Binding body -> Lowering.parameter_names body
        | Standard _ | Foreign _ | Unresolved _ -> []
      in
      let names =
        List.mapi
          (fun position (_, _) ->
            Option.value
              ~default:(Printf.sprintf "arg%d" position)
              (Option.join (List.nth_opt names position)))
          arrows.arguments
      in
      List.iteri
        (fun position ({ parameter; _ } as domain : Annotation.domain) ->
          let earlier =
            List.filteri (fun other _ -> other < position) domains
          in
          if
            List.exists
              (fun (other : Annotation.domain) ->
                String.equal other.parameter parameter)
              earlier
          then
            Reject.fail ?location:domain.location "conflicting_domains"
              (Printf.sprintf "%s of %s has more than one domain" parameter
                 binding.qualified);
          if not (List.mem parameter (List.tl names)) then
            Reject.fail ?location:domain.location "unknown_parameter"
              (Printf.sprintf "%s has no parameter named %s; it has %s"
                 binding.qualified parameter
                 (match List.tl names with
                 | [] -> "none besides the state"
                 | names -> String.concat ", " names)))
        domains;
      List.iter
        (fun ((label : Asttypes.arg_label), _) ->
          match label with
          | Nolabel -> ()
          | Labelled _ | Optional _ ->
              Reject.fail ~location "unsupported_parameter"
                (binding.qualified
               ^ " has labeled or optional parameters; add a positional \
                  wrapper or mark it [@tla.ignore]"))
        arrows.arguments;
      let parameter name (_, argument) =
        let ty =
          match Type_lowering.lower [] argument with
          | Ok ty -> ty
          | Error reason ->
              Reject.fail ~location "unsupported_parameter"
                (Printf.sprintf
                   "parameter %s of %s: %s; add a wrapper or mark it \
                    [@tla.ignore]"
                   name binding.qualified reason)
        in
        let explicit =
          List.find_opt
            (fun (domain : Annotation.domain) ->
              String.equal domain.parameter name)
            domains
        in
        let given (source : Ty.source) =
          let belongs (value : Value.t) =
            match (source, value) with
            | Integers, Int _ | Strings, String _ -> true
            | _ -> false
          in
          Option.fold ~none:[]
            ~some:(fun ({ values; _ } : Annotation.domain) ->
              List.filter belongs values)
            explicit
        in
        let sources = Ty.sources ty in
        List.iter
          (fun (source : Ty.source) ->
            let refuse what =
              Reject.fail ~location "unsupported_parameter"
                (Printf.sprintf
                   "parameter %s of %s contains %s; add a wrapper that builds \
                    it, or mark it [@tla.ignore]"
                   name binding.qualified what)
            in
            match source with
            | Integers | Strings -> ()
            | Lists -> refuse "a list"
            | Recursion -> refuse "a recursive type"
            | Hidden -> refuse "a float, an exception or an opaque value")
          sources;
        Option.iter
          (fun ({ values; location; _ } : Annotation.domain) ->
            if List.length values <> List.length (List.concat_map given sources)
            then
              Reject.fail ?location "invalid_domain"
                (Printf.sprintf
                   "%s of %s has type %s, which does not contain all these \
                    values; list only its integers and strings"
                   name binding.qualified (Ty.to_string ty)))
          explicit;
        let size, domain =
          match List.filter (fun source -> given source = []) sources with
          | [] ->
              let size =
                Ty.size ~count:(fun source -> List.length (given source)) ty
              in
              ( size,
                if size > argument_limit then Values []
                else Values (Ty.enumerate ~values:given ty) )
          | missing :: _ ->
              let kind =
                match missing with
                | Integers -> "an int"
                | Strings -> "a string"
                | Lists -> "a list"
                | Recursion -> "a recursive type"
                | Hidden -> "an opaque value"
              in
              ( 1,
                Missing
                  (Printf.sprintf
                     "parameter %s of %s %s without a domain; add \
                      [@@tla.domain (\"%s\", [...])] or --domain %s.%s=..."
                     name binding.qualified
                     (match ty with
                     | Int | String -> "is " ^ kind
                     | _ ->
                         Printf.sprintf "has type %s, which contains %s,"
                           (Ty.to_string ty) kind)
                     name (short_name binding) name) )
        in
        (size, (ty, { name; type_name = Ty.to_string ty; domain }))
      in
      let sized =
        List.map2 parameter (List.tl names) (List.tl arrows.arguments)
      in
      let total =
        List.fold_left (fun total (size, _) -> Ty.multiply total size) 1 sized
      in
      if total > argument_limit then
        Reject.fail ~location "domain_too_large"
          (Printf.sprintf "%s has %s = %s argument tuples; the limit is %d"
             binding.qualified
             (String.concat " * "
                (List.map (fun (size, _) -> string_of_int size) sized))
             (if total = max_int then "too many" else string_of_int total)
             argument_limit);
      let parameters = List.map snd sized in
      let info =
        {
          action_name = name;
          parameters = List.map snd parameters;
          fairness;
          action_span = Reject.span location;
        }
      in
      let complete =
        List.filter_map
          (fun (ty, { name; domain; _ }) : Model.parameter option ->
            match domain with
            | Values domain -> Some { name; ty; domain }
            | Missing message ->
                report
                  (Diagnostic.error ~span:info.action_span "missing_domain"
                     message);
                None)
          parameters
      in
      let func =
        attempt (fun () ->
            let func = Lowering.transition lowering binding used_at successor in
            let choices = Lowering.choices lowering func in
            if
              List.fold_left (fun total _ -> Ty.multiply total 2) total choices
              > argument_limit
            then
              Reject.fail ~location "domain_too_large"
                (Printf.sprintf
                   "%s has %d argument tuples and %d [@tla.either], each of \
                    them doubling the cases; the limit is %d"
                   binding.qualified total (List.length choices) argument_limit);
            func)
      in
      let action func : Model.action =
        { name; func; parameters = complete; fairness; span = info.action_span }
      in
      (info, Option.map action func)
    in
    let export state (name, used_at) =
      attempt (fun () ->
          let target = Program.exported_value view name in
          let role, domains, fairness, location =
            match target with
            | Binding binding ->
                let { Annotation.role; domains; fairness } =
                  Annotation.binding binding.definition.vb_attributes
                in
                (role, domains, fairness, Some binding.definition.vb_loc)
            | Standard _ | Foreign _ | Unresolved _ ->
                (Annotation.Automatic, [], None, None)
          in
          let role =
            match (target, init) with
            | Binding binding, Some (chosen, _)
              when String.equal binding.key chosen.key ->
                Annotation.Init
            | _ -> role
          in
          match (role, Export.classify state role target used_at) with
          | _, Transition { binding; used_at; arrows; successor } ->
              Some (build_action name binding used_at arrows successor)
          | ( Action,
              (Not_a_transition reason | Overlooked reason | Suspicious reason)
            ) ->
              Reject.fail ?location "invalid_action"
                (Printf.sprintf "%s is marked [@tla.action] but has type %s: %s"
                   name
                   (Type_lowering.print used_at)
                   reason)
          | _, Suspicious reason ->
              exclude name reason;
              Reject.fail ?location "ambiguous_action"
                (Printf.sprintf "%s : %s is not an action: %s" name
                   (Type_lowering.print used_at)
                   reason)
          | _, ((Not_a_transition reason | Overlooked reason) as excluded) ->
              List.iter
                (fun { Annotation.parameter; location; _ } ->
                  Reject.fail ?location "invalid_domain"
                    (Printf.sprintf
                       "the domain of %s has no effect: %s is not an action \
                        (%s)"
                       parameter name reason))
                domains;
              Option.iter
                (fun ({ marked_at; _ } : Annotation.fairness) ->
                  Reject.fail ~location:marked_at "invalid_fairness"
                    (Printf.sprintf
                       "fairness has no effect: %s is not an action (%s)" name
                       reason))
                fairness;
              (match excluded with
              | Overlooked _ ->
                  report
                    (Diagnostic.warning
                       ?span:(Option.map Reject.span location)
                       "export_not_checked"
                       (Printf.sprintf "%s is not an action: %s" name reason))
              | Transition _ | Not_a_transition _ | Suspicious _ -> ());
              exclude name reason;
              None)
      |> Option.join
    in
    let actions =
      Option.fold ~none:[]
        ~some:(fun state -> List.filter_map (export state) exports)
        state
    in
    List.iter
      (fun (binding : Program.binding) ->
        let { Annotation.role; domains; fairness } =
          Annotation.binding binding.definition.vb_attributes
        in
        let hidden = not (List.mem_assoc (short_name binding) exports) in
        if hidden && (role = Action || domains <> [] || Option.is_some fairness)
        then
          report
            (Diagnostic.error
               ~span:(Reject.span binding.definition.vb_loc)
               "hidden_action"
               (binding.qualified
              ^ " is annotated as an action but not exported")))
      bindings;
    List.iter
      (fun ({ action; parameter; _ } : override) ->
        if not (List.mem (action, parameter) !used_overrides) then
          report
            (Diagnostic.error "unused_domain"
               (Printf.sprintf "--domain %s.%s matches no action of %s" action
                  parameter view.label)))
      request.overrides;
    List.iter
      (fun { action; strength } ->
        if
          not
            (List.exists
               (fun ((info : action), _) ->
                 String.equal info.action_name action)
               actions)
        then
          report
            (Diagnostic.error "unused_fairness"
               (Printf.sprintf "%s %s matches no action of %s"
                  (match strength with
                  | Weak -> "--fair"
                  | Strong -> "--strongly-fair")
                  action view.label)))
      request.assumed_fair;
    let property (state : State.t) (scope : Model.scope)
        (binding : Program.binding) used_at agrees =
      attempt (fun () ->
          let ({ arguments; result } : Type_lowering.arrows) =
            Type_lowering.arrows used_at
          in
          let code, count, answer, expected =
            match scope with
            | Every_state ->
                ( "invalid_invariant",
                  1,
                  Ty.Bool,
                  Printf.sprintf "an invariant is %s -> bool" )
            | Every_step ->
                ( "invalid_step",
                  2,
                  Ty.Bool,
                  fun state ->
                    Printf.sprintf "a property of steps is %s -> %s -> bool"
                      state state )
            | Eventually ->
                ( "invalid_eventually",
                  1,
                  Ty.Bool,
                  Printf.sprintf "what eventually holds is %s -> bool" )
            | Leads_to ->
                ( "invalid_leads_to",
                  1,
                  Ty.Tuple [ Bool; Bool ],
                  Printf.sprintf
                    "what leads to what is %s -> bool * bool, the cause and \
                     the effect" )
          in
          let given =
            List.for_all
              (fun ((label : Asttypes.arg_label), argument) ->
                label = Nolabel && agrees argument)
              arguments
          in
          (match Type_lowering.lower [] result with
          | Ok found
            when found = answer && given && List.length arguments = count ->
              ()
          | Ok _ | Error _ ->
              Reject.fail ~location:binding.definition.vb_loc code
                (Printf.sprintf "%s has type %s; %s" binding.qualified
                   (Type_lowering.print used_at)
                   (expected (Ty.to_string state.ty))));
          let func = Lowering.entry lowering binding used_at in
          let property : Model.property =
            {
              name = binding.qualified;
              func;
              scope;
              span = Reject.span binding.definition.vb_loc;
            }
          in
          property)
    in
    let annotated_properties (state : State.t) =
      List.filter_map
        (fun (binding : Program.binding) ->
          match (Annotation.binding binding.definition.vb_attributes).role with
          | Property scope ->
              property state scope binding (Type_lowering.of_binding binding)
                (fun argument ->
                  Type_lowering.denotes ~state:state.ty argument = Same)
          | Automatic | Action | Init | Ignored -> None)
        bindings
    in
    let policy (state : State.t) { path; scope } =
      let name = String.concat "." path in
      let unknown reason =
        let code, option =
          match scope with
          | Every_state -> ("unknown_invariant", "--invariant")
          | Every_step -> ("unknown_step", "--step")
          | Eventually -> ("unknown_eventually", "--eventually")
          | Leads_to -> ("unknown_leads_to", "--leads-to")
        in
        Reject.fail code (Printf.sprintf "%s %s: %s" option name reason)
      in
      attempt (fun () ->
          let unit_name, inner =
            match path with
            | unit :: (_ :: _ as inner) -> (unit, inner)
            | _ -> unknown "expected Unit.value"
          in
          let unit =
            match request.locate_unit unit_name with
            | Error reason -> unknown reason
            | Ok located -> (
                match Unit_store.find request.store ~from:None located with
                | Some unit -> unit
                | None -> unknown ("no artifact for unit " ^ located))
          in
          let rec locate view = function
            | [ value ] -> (view, value)
            | [] -> unknown "expected Unit.value"
            | name :: rest -> (
                match Program.submodule view name with
                | Some view -> locate view rest
                | None -> unknown ("no module named " ^ name))
          in
          let view, value =
            locate (Program.unit_view (Program.index world unit)) inner
          in
          match
            ( Program.exported_value view value,
              List.assoc_opt value (Export.all view) )
          with
          | Binding binding, Some used_at ->
              property state scope binding used_at (fun argument ->
                  Type_lowering.compare_state ~state:state.ty
                    ~identity:state.identity argument
                  = Same)
          | (Standard _ | Foreign _ | Unresolved _), Some _ ->
              unknown "the value has no translatable definition"
          | _, None -> unknown (view.label ^ " does not export " ^ value))
      |> Option.join
    in
    let properties =
      Option.fold ~none:[]
        ~some:(fun state ->
          annotated_properties state
          @ List.filter_map (policy state) request.policies)
        state
      |> List.fold_left
           (fun kept (property : Model.property) ->
             if
               List.exists
                 (fun (other : Model.property) ->
                   String.equal other.func property.func)
                 kept
             then kept
             else kept @ [ property ])
           []
    in
    if Model.temporal properties = [] then
      List.iter
        (fun ((action : action), _) ->
          if Option.is_some action.fairness then
            report
              (Diagnostic.warning ~span:action.action_span "unused_fairness"
                 (Printf.sprintf
                    "%s is fair, but only temporal properties depend on that \
                     and there are none"
                    action.action_name)))
        actions;
    let trusted = ref [] in
    let rec check_units checked =
      let pending =
        List.filter
          (fun (unit : Compiled_unit.t) -> not (List.mem unit.name checked))
          (Unit_store.loaded request.store)
      in
      match pending with
      | [] -> ()
      | units ->
          List.iter
            (fun unit ->
              ignore
                (attempt (fun () ->
                     Annotation.reject_misplaced unit;
                     match
                       ( Initialization.check world ~init:(Option.map fst init)
                           unit,
                         Annotation.startup request.unit )
                     with
                     | Harmless, _ -> ()
                     | Unproven { reason; _ }, Trusted
                       when not (String.equal unit.name request.unit.name) ->
                         trusted :=
                           { started = unit.display_name; reason } :: !trusted
                     | Unproven { location; reason }, (Proven | Trusted) ->
                         Reject.fail ~location "unsafe_initialization"
                           (Printf.sprintf
                              "cannot show that starting %s is harmless: %s"
                              unit.display_name reason))))
            units;
          check_units
            (List.map (fun (unit : Compiled_unit.t) -> unit.name) units
            @ checked)
    in
    check_units [];
    let unchecked =
      let spans = List.map (fun (p : Model.property) -> p.span) properties in
      let iterator =
        {
          Tast_iterator.default_iterator with
          value_binding =
            (fun self binding ->
              let span = Reject.span binding.vb_loc in
              let forgotten code what =
                report
                  (Diagnostic.warning ~span code
                     (Printf.sprintf "this %s is outside %s and is not checked"
                        what view.label))
              in
              if not (List.mem span spans) then
                List.iter
                  (fun (attribute : Parsetree.attribute) ->
                    match attribute.attr_name.txt with
                    | "tla.invariant" ->
                        forgotten "invariant_not_checked" "invariant"
                    | "tla.step" ->
                        forgotten "step_not_checked" "property of steps"
                    | "tla.eventually" | "tla.leads_to" ->
                        forgotten "temporal_not_checked" "temporal property"
                    | _ -> ())
                  binding.vb_attributes;
              Tast_iterator.default_iterator.value_binding self binding);
        }
      in
      fun () -> iterator.structure iterator request.unit.structure
    in
    if state <> None then unchecked ();
    let opaque = Program.opaque_met world in
    if !problems = [] then
      List.iter
        (fun ({ type_name; declared_at } : Annotation.opaque) ->
          if not (List.mem type_name opaque) then
            report
              (Diagnostic.error ~span:(Reject.span declared_at) "unused_opaque"
                 (Printf.sprintf "the model has no type named %s" type_name)))
        opaques;
    let diagnostics = List.rev !problems in
    let failed =
      List.exists (fun (d : Diagnostic.t) -> d.severity = Error) diagnostics
    in
    let sites = Lowering.sites lowering in
    let entry_names =
      List.filter_map
        (fun (name, _) ->
          match Program.exported_value view name with
          | Binding binding -> Some binding.qualified
          | Standard _ | Foreign _ | Unresolved _ -> None)
        exports
      @ List.map (fun (p : Model.property) -> p.name) properties
    in
    let init_info =
      Option.map
        (fun ((binding : Program.binding), _) ->
          (binding.qualified, Reject.span binding.definition.vb_loc))
        init
    in
    let model =
      match (state, init_function, init_info) with
      | Some state, Some init, Some (_, init_span) when not failed ->
          Some
            {
              Model.root = view.label;
              state = state.ty;
              init;
              init_span;
              actions = List.filter_map snd actions;
              properties;
              functions = Lowering.functions lowering;
              sites;
            }
      | _ -> None
    in
    {
      root = view.label;
      artifacts =
        List.map
          (fun (unit : Compiled_unit.t) ->
            {
              unit_name = unit.display_name;
              path = Reject.relative unit.artifact;
            })
          (Unit_store.loaded request.store);
      state = Option.map (fun (state : State.t) -> state.ty) state;
      init = init_info;
      actions = List.map fst actions;
      properties;
      excluded = List.rev !excluded;
      dependencies =
        List.sort_uniq String.compare
          (List.filter
             (fun name -> not (List.mem name entry_names))
             (Lowering.source_names lowering));
      opaque;
      trusted = List.rev !trusted;
      diagnostics;
      assertions =
        List.filter (fun (site : Site.t) -> site.kind = Assertion) sites;
      choices =
        List.fold_left
          (fun kept (choice : Model.choice) ->
            if
              List.exists
                (fun (other : Model.choice) -> other.span = choice.span)
                kept
            then kept
            else kept @ [ choice ])
          []
          (List.concat_map
             (fun (f : Model.func) -> f.choices)
             (Lowering.functions lowering));
      model;
    }
  in
  match analyse () with
  | analysis -> Ok analysis
  | exception Reject.Rejected diagnostic -> Error diagnostic

let checkable analysis =
  match analysis with
  | { model = None; diagnostics; _ } ->
      Error
        (List.filter (fun (d : Diagnostic.t) -> d.severity = Error) diagnostics)
  | { actions = []; root; _ } ->
      Error
        [
          Diagnostic.error "no_actions"
            (Printf.sprintf
               "%s exports no action; an action takes t first and returns it"
               root);
        ]
  | { properties = []; assertions = []; root; _ } ->
      Error
        [
          Diagnostic.error "no_properties"
            (Printf.sprintf
               "%s has nothing to check; mark a predicate with \
                let[@tla.invariant], let[@tla.step], let[@tla.eventually] or \
                let[@tla.leads_to], pass --invariant, --step, --eventually or \
                --leads-to Unit.predicate, or use assert in an action"
               root);
        ]
  | { model = Some model; _ } -> Ok model
