type t = { root : string; stanzas : Dune_description.stanza list }

let run_dune root arguments =
  let environment =
    Array.of_list
      (List.filter
         (fun entry ->
           not
             (List.exists
                (fun prefix -> String.starts_with ~prefix entry)
                [ "INSIDE_DUNE="; "DUNE_BUILD_DIR="; "DUNE_PROFILE=" ]))
         (Array.to_list (Unix.environment ())))
  in
  let command = "dune" :: arguments in
  let locked text =
    match
      Str.search_forward (Str.regexp_string "locked the build directory") text 0
    with
    | _ -> `Locked
    | exception Not_found -> `Free
  in
  let rec attempt remaining =
    match
      Ocaml_tla_process.Child.run ~environment ~directory:root ~timeout:600.
        command
    with
    | Exited (0, { stdout; _ }) -> stdout
    | Exited (_, { stderr; _ }) when locked stderr = `Locked && remaining > 0 ->
        Unix.sleepf 0.2;
        attempt (remaining - 1)
    | Exited (_, { stderr; _ }) when locked stderr = `Locked ->
        Reject.fail "dune_locked"
          "another dune process, such as dune build --watch, holds the build \
           directory; stop it or pass a .cmt file"
    | Exited (_, { stderr; _ }) ->
        Reject.fail "dune_failed"
          (Printf.sprintf "%s failed:\n%s"
             (String.concat " " command)
             (String.trim stderr))
    | Not_started message -> Reject.fail "dune_missing" message
    | Signaled _ | Timed_out _ | Output_limit _ ->
        Reject.fail "dune_failed" "dune did not finish"
  in
  attempt 300

let locate_unit t name =
  let unit_name artifact =
    String.capitalize_ascii
      (Filename.remove_extension (Filename.basename artifact))
  in
  let artifacts =
    List.sort_uniq String.compare
      (List.concat_map
         (fun (stanza : Dune_description.stanza) ->
           List.filter_map
             (fun (entry : Dune_description.source_module) ->
               if String.equal entry.name name then entry.artifact else None)
             stanza.modules)
         t.stanzas)
  in
  match artifacts with
  | [ artifact ] -> Ok (unit_name artifact)
  | [] -> Error (Printf.sprintf "no module %s in the Dune workspace" name)
  | artifacts ->
      Error
        (Printf.sprintf "module %s is ambiguous: %s" name
           (String.concat ", " artifacts))

let absolute t path =
  if Filename.is_relative path then Filename.concat t.root path else path

let directories t =
  List.sort_uniq String.compare
    (List.concat_map
       (fun (stanza : Dune_description.stanza) ->
         List.map (absolute t) stanza.include_directories)
       t.stanzas)

let prepare ~source ~extra =
  let find_root source =
    let rec ancestors directory =
      let parent = Filename.dirname directory in
      if String.equal parent directory then [ directory ]
      else directory :: ancestors parent
    in
    let outermost marker =
      List.fold_left
        (fun found directory ->
          if Sys.file_exists (Filename.concat directory marker) then
            Some directory
          else found)
        None
        (ancestors (Filename.dirname source))
    in
    match (outermost "dune-workspace", outermost "dune-project") with
    | Some root, _ | None, Some root -> root
    | None, None ->
        Reject.fail "no_dune_project"
          (Reject.relative source
         ^ " is not inside a Dune project; compile it with ocamlc -bin-annot \
            and pass the .cmt file with -I directories")
  in
  let prepare () =
    let source =
      match Unix.realpath source with
      | path -> path
      | exception Unix.Unix_error _ ->
          Reject.fail "missing_source" (source ^ ": no such file")
    in
    let root = find_root source in
    let stanzas =
      Dune_description.parse
        (run_dune root
           [
             "describe";
             "workspace";
             "--root";
             ".";
             "--lang";
             "0.1";
             "--with-deps";
             "--format";
             "sexp";
           ])
    in
    let t = { root; stanzas } in
    let relative =
      String.sub source
        (String.length root + 1)
        (String.length source - String.length root - 1)
    in
    let compiled_from (entry : Dune_description.source_module) =
      match entry.implementation with
      | Some path ->
          String.equal path (Filename.concat "_build/default" relative)
      | None -> false
    in
    let owners =
      List.concat_map
        (fun (stanza : Dune_description.stanza) ->
          List.filter_map
            (fun (entry : Dune_description.source_module) ->
              if compiled_from entry then
                Option.map
                  (fun artifact -> (stanza, entry, artifact))
                  entry.artifact
              else None)
            stanza.modules)
        stanzas
    in
    let artifact =
      match owners with
      | [ (_, _, artifact) ] -> artifact
      | [] ->
          Reject.fail "missing_artifact"
            (Printf.sprintf
               "Dune builds no module from %s; add it to a library or \
                executable, or pass a .cmt file"
               relative)
      | owners ->
          Reject.fail "ambiguous_artifact"
            (Printf.sprintf "%s is compiled more than once: %s" relative
               (String.concat ", "
                  (List.map (fun (_, _, artifact) -> artifact) owners)))
    in
    let generated (entry : Dune_description.source_module) =
      Option.fold ~none:false
        ~some:(fun path -> Filename.check_suffix path ".ml-gen")
        entry.implementation
    in
    let extra_owners =
      List.concat_map
        (fun name ->
          List.concat_map
            (fun (stanza : Dune_description.stanza) ->
              let named =
                List.filter
                  (fun (entry : Dune_description.source_module) ->
                    String.equal entry.name name)
                  stanza.modules
              in
              let reached =
                if List.exists generated named then stanza.modules else named
              in
              List.map (fun entry -> (stanza, entry)) reached)
            stanzas)
        extra
    in
    let rec closure visited = function
      | [] -> visited
      | (stanza, entry) :: rest
        when List.exists (fun (s, e) -> s == stanza && e == entry) visited ->
          closure visited rest
      | ( (stanza : Dune_description.stanza),
          (entry : Dune_description.source_module) )
        :: rest ->
          let siblings =
            List.filter
              (fun (other : Dune_description.source_module) ->
                List.mem other.name entry.dependencies)
              stanza.modules
          in
          let wrappers = List.filter generated stanza.modules in
          let required =
            List.concat_map
              (fun (library : Dune_description.stanza) ->
                match library.uid with
                | Some uid when List.mem uid stanza.requires ->
                    List.map (fun entry -> (library, entry)) library.modules
                | Some _ | None -> [])
              stanzas
          in
          closure
            ((stanza, entry) :: visited)
            (List.map (fun entry -> (stanza, entry)) (siblings @ wrappers)
            @ required @ rest)
    in
    let targets =
      closure []
        (List.map (fun (stanza, entry, _) -> (stanza, entry)) owners
        @ extra_owners)
      |> List.filter_map (fun (_, (entry : Dune_description.source_module)) ->
          entry.artifact)
      |> List.filter Filename.is_relative
      |> List.sort_uniq String.compare
    in
    let context = "_build/default/" in
    let target path =
      if String.starts_with ~prefix:context path then
        String.sub path (String.length context)
          (String.length path - String.length context)
      else path
    in
    ignore
      (run_dune root
         ([ "build"; "--root"; "."; "--display"; "quiet" ]
         @ List.map target targets));
    (t, absolute t artifact)
  in
  match prepare () with
  | prepared -> Ok prepared
  | exception Reject.Rejected diagnostic -> Error diagnostic
