open Cmdliner
open Ocaml_tla_frontend
open Ocaml_tla_tlc

exception Interrupted

let () =
  let selection =
    let dotted =
      let parse text =
        let parts = String.split_on_char '.' text in
        if List.mem "" parts then Error (text ^ " is not a dotted path")
        else Ok parts
      in
      Arg.Conv.make ~docv:"PATH" ~parser:parse
        ~pp:(fun ppf parts ->
          Format.pp_print_string ppf (String.concat "." parts))
        ()
    in
    let override =
      let parse text : (Analysis.override, string) result =
        let malformed = Error (text ^ ": expected ACTION.PARAMETER=1,2,3") in
        match String.split_on_char '=' text with
        | [ target; values ] -> (
            let literal text : Annotation.literal option =
              let length = String.length text in
              if length >= 2 && text.[0] = '"' && text.[length - 1] = '"' then
                Some (Text (String.sub text 1 (length - 2)))
              else
                Option.map
                  (fun n -> Annotation.Number n)
                  (int_of_string_opt text)
            in
            let literals =
              List.map
                (fun value -> literal (String.trim value))
                (if String.trim values = "" then []
                 else String.split_on_char ',' values)
            in
            match String.split_on_char '.' target with
            | [ action; parameter ]
              when action <> "" && parameter <> ""
                   && not (List.mem None literals) ->
                Ok
                  {
                    action;
                    parameter;
                    values = List.filter_map Fun.id literals;
                  }
            | _ -> malformed)
        | _ -> malformed
      in
      Arg.Conv.make ~docv:"ACTION.PARAMETER=VALUES" ~parser:parse
        ~pp:(fun ppf (o : Analysis.override) ->
          Format.fprintf ppf "%s.%s=%s" o.action o.parameter
            (String.concat ","
               (List.map
                  (function
                    | Annotation.Number n -> string_of_int n
                    | Text text -> "\"" ^ text ^ "\"")
                  o.values)))
        ()
    in
    let make file module_path includes policies overrides assumed_fair format :
        Commands.selection =
      {
        file;
        module_path = Option.value ~default:[] module_path;
        includes;
        policies = List.concat policies;
        overrides;
        assumed_fair = List.concat assumed_fair;
        format;
      }
    in
    let policy scope name doc =
      Term.(
        const (List.map (fun path : Analysis.policy -> { path; scope }))
        $ Arg.(
            value & opt_all dotted [] & info [ name ] ~docv:"UNIT.VALUE" ~doc))
    in
    let fair strength name doc =
      Term.(
        const
          (List.map (fun action : Analysis.assumed_fair -> { action; strength }))
        $ Arg.(value & opt_all string [] & info [ name ] ~docv:"ACTION" ~doc))
    in
    let all terms =
      List.fold_right
        (fun term rest -> Term.(const List.cons $ term $ rest))
        terms (Term.const [])
    in
    Term.(
      const make
      $ Arg.(
          required
          & pos 0 (some string) None
          & info [] ~docv:"FILE"
              ~doc:
                "An $(b,.ml) file in a trusted Dune project, or a $(b,.cmt) \
                 file.")
      $ Arg.(
          value
          & opt (some dotted) None
          & info [ "module" ] ~docv:"A.B"
              ~doc:
                "Check this submodule of $(i,FILE). By default the module \
                 marked [@tla.model], or else the whole file.")
      $ Arg.(
          value & opt_all string []
          & info [ "I" ] ~docv:"DIR"
              ~doc:"Also look for compiled artifacts in $(docv). Repeatable.")
      $ all
          [
            policy Every_state "invariant"
              "Also check this predicate, a function from the state to bool in \
               any unit. Repeatable.";
            policy Every_step "step"
              "Also check this predicate on every step, a function from the \
               states before and after to bool in any unit. Repeatable.";
            policy Eventually "eventually"
              "Also check that this predicate, a function from the state to \
               bool in any unit, holds at some point of every run. Repeatable.";
            policy Leads_to "leads-to"
              "Also check this function from the state to bool * bool in any \
               unit: whenever the first holds, the second must hold then or \
               later. Repeatable.";
          ]
      $ Arg.(
          value & opt_all override []
          & info [ "domain" ]
              ~doc:
                "The integers and quoted strings to use for one parameter of \
                 an action, like [@@tla.domain]. Repeatable.")
      $ all
          [
            fair Weak "fair"
              "Assume that this action is called at some point, unless it \
               stops being able to change the state; like [@tla.fair]. \
               Repeatable.";
            fair Strong "strongly-fair"
              "Assume that this action is called at some point, if again and \
               again it is able to change the state; like \
               [@tla.strongly_fair]. Repeatable.";
          ]
      $ Arg.(
          value
          & vflag Commands.Text
              [
                ( Commands.Json,
                  info [ "json" ]
                    ~doc:"Print one JSON object on standard output." );
              ]))
  in
  let backend =
    let seconds =
      let parse text =
        match float_of_string_opt text with
        | Some seconds when seconds > 0. && Float.is_finite seconds ->
            Ok seconds
        | Some _ | None -> Error (text ^ " is not a positive number of seconds")
      in
      Arg.Conv.make ~docv:"SECONDS" ~parser:parse
        ~pp:(fun ppf seconds -> Format.fprintf ppf "%g" seconds)
        ()
    in
    let make timeout jar retention : Commands.backend =
      { timeout; jar; retention }
    in
    Term.(
      const make
      $ Arg.(
          value & opt seconds 60.
          & info [ "timeout" ] ~doc:"Stop TLC after this many seconds.")
      $ Arg.(
          value
          & opt (some string) None
          & info [ "tlc-jar" ] ~docv:"PATH"
              ~doc:
                "The tla2tools.jar to use. By default $(b,TLA2TOOLS_JAR), then \
                 ~/.cache/ocaml-tla/tla2tools-1.8.0/tla2tools.jar.")
      $ Arg.(
          value
          & vflag Checker.Remove
              [
                ( Checker.Keep,
                  info [ "keep-artifacts" ]
                    ~doc:"Keep the generated specification and raw TLC output."
                );
              ]))
  in
  let exits =
    [
      Cmd.Exit.info 0 ~doc:"no violation, or a successful inspect or emit.";
      Cmd.Exit.info 1 ~doc:"a property or assertion fails.";
      Cmd.Exit.info 2 ~doc:"invalid usage, input, or an unsupported model.";
      Cmd.Exit.info 3 ~doc:"a tool is missing or its result cannot be trusted.";
      Cmd.Exit.info 4 ~doc:"inconclusive: timeout, resources or integer range.";
    ]
  in
  let man =
    [
      `S Manpage.s_description;
      `P
        "The state is $(b,type t) or a type marked [@tla.state]; the start is \
         $(b,init) or a value marked [@tla.init]. Every exported function \
         $(b,t -> ... -> t) is an action; its parameters take all their \
         values, and those containing an int need a domain. Properties are \
         predicates marked [@tla.invariant], [@tla.step], [@tla.eventually] or \
         [@tla.leads_to], arguments of the options with the same names, and \
         reachable assertions. An action marked [@tla.fair] or \
         [@tla.strongly_fair] is not put off forever; the last two kinds of \
         properties depend on that.";
    ]
  in
  let info name doc = Cmd.info name ~doc ~exits ~man in
  let out_dir =
    Arg.(
      value
      & opt (some string) None
      & info [ "out-dir" ] ~docv:"DIR"
          ~doc:"Where to write the files; $(b,_out/)$(i,MODULE) by default.")
  in
  let command =
    Cmd.group
      (Cmd.info "ocaml-tla" ~version:"0.1.0" ~exits
         ~doc:"check safety properties of pure OCaml modules with TLC")
      [
        Cmd.v
          (info "inspect"
             "Show the model found in a module, without running it.")
          Term.(const Commands.inspect $ selection);
        Cmd.v
          (info "emit" "Write the TLA+ specification.")
          Term.(const Commands.emit $ selection $ out_dir);
        Cmd.v
          (info "check" "Check every reachable state with TLC.")
          Term.(const Commands.check $ selection $ backend);
      ]
  in
  let interrupt = Sys.Signal_handle (fun _ -> raise Interrupted) in
  Sys.set_signal Sys.sigint interrupt;
  Sys.set_signal Sys.sigterm interrupt;
  exit
    (match Cmd.eval_value ~catch:false command with
    | Ok (`Ok code) -> code
    | Ok (`Help | `Version) -> 0
    | Error (`Parse | `Term) -> 2
    | Error `Exn -> 3
    | exception Interrupted ->
        prerr_endline "ocaml-tla: interrupted";
        4
    | exception error ->
        prerr_endline ("ocaml-tla: internal error: " ^ Printexc.to_string error);
        3)
