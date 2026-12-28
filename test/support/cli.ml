type result = { code : int; stdout : string; stderr : string }

let executable =
  if Array.length Sys.argv > 1 then Unix.realpath Sys.argv.(1) else ""

let rec remove path =
  if (Unix.lstat path).st_kind = S_DIR then (
    Array.iter
      (fun name -> remove (Filename.concat path name))
      (Sys.readdir path);
    Unix.rmdir path)
  else Unix.unlink path

let within body =
  let directory = Unix.realpath (Filename.temp_dir "ocaml-tla test-" "") in
  Fun.protect ~finally:(fun () -> remove directory) (fun () -> body directory)

let write directory file contents =
  let path = Filename.concat directory file in
  let rec make parent =
    if not (Sys.file_exists parent) then (
      make (Filename.dirname parent);
      Sys.mkdir parent 0o755)
  in
  make (Filename.dirname path);
  Out_channel.with_open_bin path (fun channel ->
      Out_channel.output_string channel contents)

let command ?(environment = []) ~directory argv =
  let inherited =
    List.filter
      (fun entry ->
        not
          (List.exists
             (fun (name, _) -> String.starts_with ~prefix:(name ^ "=") entry)
             environment))
      (Array.to_list (Unix.environment ()))
  in
  let environment =
    Array.of_list
      (List.map (fun (name, value) -> name ^ "=" ^ value) environment
      @ inherited)
  in
  match
    Ocaml_tla_process.Child.run ~environment ~directory ~timeout:120. argv
  with
  | Exited (code, { stdout; stderr }) -> { code; stdout; stderr }
  | Not_started reason -> Suite.fail "%s" reason
  | Signaled _ | Timed_out _ | Output_limit _ ->
      Suite.fail "%s did not finish" (List.hd argv)

let compile ?(flags = []) directory files =
  List.iter (fun (file, contents) -> write directory file contents) files;
  List.iter
    (fun (file, _) ->
      let { code; stderr; _ } =
        command ~directory
          ([ "ocamlc"; "-w"; "-a"; "-bin-annot"; "-c" ] @ flags @ [ file ])
      in
      if code <> 0 then Suite.fail "ocamlc %s: %s" file stderr)
    files

let run ?environment ~directory arguments =
  command ?environment ~directory (executable :: arguments)

let json result field =
  match Yojson.Safe.from_string result.stdout with
  | `Assoc fields when List.mem_assoc field fields -> List.assoc field fields
  | _ -> Suite.fail "no JSON field %s in %s" field result.stdout
  | exception Yojson.Json_error message ->
      Suite.fail "%s\nstdout: %s\nstderr: %s" message result.stdout
        result.stderr
