let select index = function
  | [] -> (
      let whole = Program.unit_view index in
      match Program.marked_modules index with
      | [] -> whole
      | [ path ] ->
          Option.get
            (List.fold_left
               (fun view name ->
                 Option.bind view (fun view -> Program.submodule view name))
               (Some whole) path)
      | paths ->
          Reject.fail "ambiguous_root"
            ("several modules are marked [@tla.model]; choose one with \
              --module: "
            ^ String.concat ", " (List.map (String.concat ".") paths)))
  | path ->
      List.fold_left
        (fun view name ->
          match Program.submodule view name with
          | Some inner -> inner
          | None ->
              Reject.fail "unknown_module"
                (Printf.sprintf "%s has no usable module %s" view.Program.label
                   name))
        (Program.unit_view index) path
