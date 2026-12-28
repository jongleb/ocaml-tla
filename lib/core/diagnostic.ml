type severity = Error | Warning

type t = {
  severity : severity;
  code : string;
  message : string;
  span : Span.t option;
  call_chain : string list;
}

let error ?span ?(call_chain = []) code message =
  { severity = Error; code; message; span; call_chain }

let warning ?span code message =
  { severity = Warning; code; message; span; call_chain = [] }

let severity_name = function Error -> "error" | Warning -> "warning"

let to_string t =
  let location =
    Option.fold ~none:"" ~some:(fun span -> Span.to_string span ^ ": ") t.span
  in
  let chain =
    match t.call_chain with
    | [] -> ""
    | names -> "\n  call chain: " ^ String.concat " -> " names
  in
  Printf.sprintf "%s%s[%s]: %s%s" location (severity_name t.severity) t.code
    t.message chain

let to_json t =
  `Assoc
    [
      ("severity", `String (severity_name t.severity));
      ("code", `String t.code);
      ("message", `String t.message);
      ("source", Option.fold ~none:`Null ~some:Span.to_json t.span);
      ("call_chain", `List (List.map (fun name -> `String name) t.call_chain));
    ]
