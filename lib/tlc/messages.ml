type severity = Information | Error | Tool_bug | Warning | State
type message = { code : int; severity : severity; body : string }
type statistics = { generated : int; distinct : int; queued : int }

type ending =
  | Completed of statistics
  | Violated of {
      checks : string * string list;
      statistics : statistics option;
    }
  | Exhausted of string
  | Broken of string

let parse output =
  let marker kind line =
    let prefix = "@!@!@" ^ kind ^ " " and suffix = " @!@!@" in
    if String.starts_with ~prefix line && String.ends_with ~suffix line then
      Some
        (String.sub line (String.length prefix)
           (String.length line - String.length prefix - String.length suffix))
    else None
  in
  let header text =
    match List.map int_of_string_opt (String.split_on_char ':' text) with
    | [ Some code; Some severity ] ->
        Option.map
          (fun severity -> (code, severity))
          (List.nth_opt
             [ Information; Error; Tool_bug; Warning; State ]
             severity)
    | _ -> None
  in
  let rec read finished opened = function
    | [] -> (
        match opened with
        | [] -> Ok (List.rev finished)
        | (code, _, _) :: _ ->
            Result.Error (Printf.sprintf "TLC message %d is cut off" code))
    | line :: rest -> (
        match (marker "STARTMSG" line, marker "ENDMSG" line, opened) with
        | Some text, _, _ -> (
            match header text with
            | Some (code, severity) ->
                read finished ((code, severity, []) :: opened) rest
            | None -> Error ("unreadable TLC message header: " ^ line))
        | None, Some code, (expected, severity, lines) :: outer
          when int_of_string_opt code = Some expected ->
            let body = String.trim (String.concat "\n" (List.rev lines)) in
            read ({ code = expected; severity; body } :: finished) outer rest
        | None, Some _, _ -> Error ("unbalanced TLC message: " ^ line)
        | None, None, (code, severity, lines) :: outer ->
            read finished ((code, severity, line :: lines) :: outer) rest
        | None, None, [] -> read finished [] rest)
  in
  read [] [] (String.split_on_char '\n' output)

let body code messages =
  Option.map
    (fun message -> message.body)
    (List.find_opt (fun message -> message.code = code) messages)

let scan body format convert =
  match Scanf.sscanf body format convert with
  | value -> Some value
  | exception (Scanf.Scan_failure _ | Failure _ | End_of_file) -> None

let version messages = body 2262 messages

let depth messages =
  Option.bind (body 2194 messages) (fun body ->
      scan body "The depth of the complete state graph search is %d." Fun.id)

let ending ~exit_code messages =
  let statistics =
    Option.bind (body 2199 messages) (fun body ->
        let digits = String.concat "" (String.split_on_char ',' body) in
        scan digits
          "%d states generated %d distinct states found %d states left on \
           queue." (fun generated distinct queued ->
            { generated; distinct; queued }))
  in
  let errors =
    List.filter
      (fun message -> message.severity = Error || message.severity = Tool_bug)
      messages
  in
  let violated =
    List.filter_map
      (fun message ->
        let name status format =
          scan message.body format (fun name -> (status, (name, [])))
        in
        match message.code with
        | 2110 -> name 12 "Invariant %s is violated."
        | 2107 -> name 12 "Invariant %s is violated by the initial state"
        | 2112 -> name 13 "Action property %s is violated."
        | 2116 -> (
            match
              String.split_on_char ' ' message.body
              |> List.concat_map (String.split_on_char ',')
              |> List.filter (fun word -> word <> "" && word <> "and")
            with
            | "Temporal" :: ("property" | "properties") :: first :: rest ->
                Option.map
                  (fun others -> (13, (first, others)))
                  (match List.rev rest with
                  | "violated." :: ("was" | "were") :: others ->
                      Some (List.rev others)
                  | _ -> None)
            | _ -> None)
        | _ -> None)
      messages
  in
  let exhausted =
    List.find_opt
      (fun message -> List.mem message.code [ 1001; 1002; 1005 ])
      messages
  in
  let finished = body 2186 messages <> None in
  let describe () =
    match errors with
    | [] ->
        Printf.sprintf "TLC exited with status %d without a result" exit_code
    | errors ->
        Printf.sprintf "TLC exited with status %d: %s" exit_code
          (String.concat "; "
             (List.map
                (fun message ->
                  Printf.sprintf "[%d] %s" message.code message.body)
                errors))
  in
  match (exhausted, exit_code, violated, statistics) with
  | Some message, _, _, _ -> Exhausted message.body
  | None, 0, [], Some ({ queued = 0; _ } as statistics)
    when finished && errors = [] && body 2193 messages <> None ->
      Completed statistics
  | None, _, [ (status, checks) ], _
    when exit_code = status && finished && body 2193 messages = None ->
      Violated { checks; statistics }
  | None, _, _, _ -> Broken (describe ())
