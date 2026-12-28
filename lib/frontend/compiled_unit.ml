type t = {
  name : string;
  display_name : string;
  artifact : string;
  structure : Typedtree.structure;
  public : Types.signature;
  interface_digest : Digest.t;
  imports : (string * Digest.t) list;
  assertions : assertions;
}

and assertions = Enabled | Disabled

let load artifact =
  let shown = Reject.relative artifact in
  let reject code message = Reject.fail code (shown ^ ": " ^ message) in
  let recompile =
    "; compile it with ocamlc " ^ Sys.ocaml_version ^ " -bin-annot"
  in
  let guarded read path =
    match read path with
    | contents -> contents
    | exception Sys_error message -> reject "missing_artifact" message
    | exception Cmi_format.Error _ ->
        reject "incompatible_artifact"
          ("written by another compiler; this ocaml-tla was built with OCaml "
         ^ Sys.ocaml_version ^ recompile)
    | exception Cmt_format.Error _ ->
        reject "incompatible_artifact" ("not a typed tree" ^ recompile)
    | exception (End_of_file | Failure _) ->
        reject "truncated_artifact" ("the file is truncated" ^ recompile)
  in
  if not (Sys.file_exists artifact) then
    reject "missing_artifact" ("no such file" ^ recompile);
  let embedded_interface, annotations = guarded Cmt_format.read artifact in
  let cmt =
    match annotations with
    | Some cmt -> cmt
    | None -> reject "incompatible_artifact" ("no typed tree inside" ^ recompile)
  in
  let structure =
    match cmt.cmt_annots with
    | Implementation structure -> structure
    | Interface _ | Partial_interface _ ->
        reject "interface_only"
          "this is an interface; pass the implementation .cmt"
    | Packed _ -> reject "packed_unit" "packed units are not supported"
    | Partial_implementation _ ->
        reject "partial_artifact" "the last compilation of this unit failed"
  in
  let interface =
    match embedded_interface with
    | Some interface -> interface
    | None ->
        let path = Filename.remove_extension artifact ^ ".cmi" in
        if Sys.file_exists path then guarded Cmi_format.read_cmi path
        else
          reject "missing_interface"
            (Reject.relative path ^ " is needed for the public signature")
  in
  let name = cmt.cmt_modname in
  let digests =
    List.filter_map (fun (import, digest) ->
        Option.map (fun digest -> (import, digest)) digest)
  in
  let imports = digests cmt.cmt_imports in
  let interface_digest =
    match List.assoc_opt interface.cmi_name (digests interface.cmi_crcs) with
    | Some digest when String.equal interface.cmi_name name -> digest
    | Some _ | None ->
        reject "inconsistent_artifacts" "the .cmi belongs to a different unit"
  in
  let recorded =
    match cmt.cmt_interface_digest with
    | Some _ as digest -> digest
    | None -> List.assoc_opt name imports
  in
  if Option.fold ~none:false ~some:(( <> ) interface_digest) recorded then
    reject "inconsistent_artifacts"
      "the .cmi changed after this unit was compiled; recompile both";
  let stale (source, digest) =
    let path =
      if Filename.is_relative source then
        Filename.concat cmt.cmt_builddir source
      else source
    in
    if Sys.file_exists path && Compat.file_digest path <> digest then Some path
    else None
  in
  let recorded_source =
    Option.bind cmt.cmt_sourcefile (fun source ->
        Option.map (fun digest -> (source, digest)) cmt.cmt_source_digest)
  in
  Option.iter
    (fun path ->
      reject "stale_artifact"
        (Reject.relative path ^ " changed after it was compiled; recompile it"))
    (Option.bind recorded_source stale);
  let display_name =
    let parts = Str.split (Str.regexp_string "__") name in
    match parts with
    | "Dune" :: "exe" :: (_ :: _ as rest) -> String.concat "." rest
    | parts -> String.concat "." parts
  in
  {
    name;
    display_name;
    artifact;
    structure;
    public = interface.cmi_sign;
    interface_digest;
    imports;
    assertions =
      (if Array.mem "-noassert" cmt.cmt_args then Disabled else Enabled);
  }
