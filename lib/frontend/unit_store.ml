type t = {
  directories : string list;
  units : (string, Compiled_unit.t) Hashtbl.t;
  mutable order : string list;
}

let create directories =
  let canonical path =
    try Unix.realpath path with Unix.Unix_error _ -> path
  in
  {
    directories = List.sort_uniq String.compare (List.map canonical directories);
    units = Hashtbl.create 16;
    order = [];
  }

let add t (unit : Compiled_unit.t) =
  if not (Hashtbl.mem t.units unit.name) then t.order <- unit.name :: t.order;
  Hashtbl.replace t.units unit.name unit

let candidates t name =
  List.concat_map
    (fun directory ->
      match Sys.readdir directory with
      | exception Sys_error _ -> []
      | files ->
          List.filter_map
            (fun base ->
              let file = base ^ ".cmt" in
              if Array.mem file files then Some (Filename.concat directory file)
              else None)
            (List.sort_uniq String.compare
               [ String.uncapitalize_ascii name; name ]))
    t.directories

let exists t name =
  if Hashtbl.mem t.units name || candidates t name <> [] then `Present
  else `Absent

let find t ~from name =
  let read () =
    match candidates t name with
    | [] -> None
    | [ path ] ->
        let unit = Compiled_unit.load path in
        if not (String.equal unit.name name) then
          Reject.fail "inconsistent_artifacts"
            (Printf.sprintf "%s contains unit %s, expected %s"
               (Reject.relative path) unit.name name);
        add t unit;
        Some unit
    | paths ->
        Reject.fail "ambiguous_artifact"
          (Printf.sprintf "unit %s has several artifacts: %s" name
             (String.concat ", " (List.map Reject.relative paths)))
  in
  let found =
    match Hashtbl.find_opt t.units name with
    | Some _ as unit -> unit
    | None -> read ()
  in
  let check_import (importer : Compiled_unit.t) (unit : Compiled_unit.t) =
    match List.assoc_opt name importer.imports with
    | Some digest when digest <> unit.interface_digest ->
        Reject.fail "inconsistent_artifacts"
          (Printf.sprintf
             "%s was compiled against a different interface of %s than %s; \
              recompile them together"
             (Reject.relative importer.artifact)
             unit.display_name
             (Reject.relative unit.artifact))
    | Some _ | None -> ()
  in
  Option.iter (fun importer -> Option.iter (check_import importer) found) from;
  found

let loaded t = List.rev_map (Hashtbl.find t.units) t.order
