type t = (string, unit) Hashtbl.t

let create () = Hashtbl.create 64

let sanitize text =
  let encode = function
    | ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_') as c -> String.make 1 c
    | '.' -> "_"
    | '\'' -> "_q"
    | c -> Printf.sprintf "_x%02x" (Char.code c)
  in
  String.concat "" (List.map encode (List.of_seq (String.to_seq text)))

let fresh t text =
  let base = sanitize text in
  let rec pick n =
    let name = if n = 1 then base else Printf.sprintf "%s_%d" base n in
    if Hashtbl.mem t name then pick (n + 1) else name
  in
  let name = pick 1 in
  Hashtbl.replace t name ();
  name
