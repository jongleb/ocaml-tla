type sexp = Atom of string | List of sexp list

type source_module = {
  name : string;
  implementation : string option;
  artifact : string option;  (** Relative to the workspace root. *)
  dependencies : string list;
}

type stanza = {
  uid : string option;
  requires : string list;
  modules : source_module list;
  include_directories : string list;
}

let field name fields =
  List.find_map
    (function
      | List [ Atom key; value ] when String.equal key name -> Some value
      | List _ | Atom _ -> None)
    fields

let atoms name fields =
  match field name fields with
  | Some (List values) ->
      List.filter_map (function Atom a -> Some a | List _ -> None) values
  | Some (Atom atom) -> [ atom ]
  | None -> []

let parse text =
  let parse_sexp () =
    let length = String.length text in
    let malformed () =
      Reject.fail "dune_description" "cannot read the output of dune describe"
    in
    let rec skip i =
      if i < length && String.contains " \t\r\n" text.[i] then skip (i + 1)
      else i
    in
    let rec items i collected =
      let i = skip i in
      if i >= length then (List.rev collected, i)
      else
        match text.[i] with
        | ')' -> (List.rev collected, i)
        | '(' ->
            let inner, next = items (i + 1) [] in
            if next >= length then malformed ()
            else items (next + 1) (List inner :: collected)
        | '"' ->
            let rec closing j =
              if j >= length then malformed ()
              else
                match text.[j] with
                | '\\' -> closing (j + 2)
                | '"' -> j
                | _ -> closing (j + 1)
            in
            let stop = closing (i + 1) in
            let atom =
              match
                Scanf.unescaped (String.sub text (i + 1) (stop - i - 1))
              with
              | atom -> atom
              | exception Scanf.Scan_failure _ -> malformed ()
            in
            items (stop + 1) (Atom atom :: collected)
        | _ ->
            let rec finish j =
              if j < length && not (String.contains " \t\r\n()" text.[j]) then
                finish (j + 1)
              else j
            in
            let stop = finish i in
            items stop (Atom (String.sub text i (stop - i)) :: collected)
    in
    match items 0 [] with
    | parsed, stop when stop = length -> parsed
    | _ -> malformed ()
  in
  let source_module = function
    | List fields ->
        let first name = List.nth_opt (atoms name fields) 0 in
        Option.map
          (fun name ->
            let dependencies =
              match field "module_deps" fields with
              | Some (List deps) ->
                  atoms "for_impl" deps @ atoms "for_intf" deps
              | Some (Atom _) | None -> []
            in
            {
              name;
              implementation = first "impl";
              artifact = first "cmt";
              dependencies;
            })
          (first "name")
    | Atom _ -> None
  in
  let stanza = function
    | List [ Atom ("library" | "executables"); List fields ] ->
        let modules =
          match field "modules" fields with
          | Some (List modules) -> List.filter_map source_module modules
          | Some (Atom _) | None -> []
        in
        Some
          {
            uid = List.nth_opt (atoms "uid" fields) 0;
            requires = atoms "requires" fields;
            modules;
            include_directories = atoms "include_dirs" fields;
          }
    | List _ | Atom _ -> None
  in
  match parse_sexp () with
  | [ List items ] -> List.filter_map stanza items
  | _ -> Reject.fail "dune_description" "unexpected output of dune describe"
