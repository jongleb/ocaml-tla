type t =
  | Unit
  | Bool of bool
  | Int of Safe_int.t
  | String of string
  | Opaque of string
  | List of t list
  | Constructor of { type_name : string; name : string }
  | Tagged of { type_name : string; name : string; arguments : t list }
  | Tuple of t list
  | Record of (string * t) list

let rec to_ocaml = function
  | Unit -> "()"
  | Bool b -> string_of_bool b
  | Int n -> string_of_int (n :> int)
  | String text -> Printf.sprintf "%S" text
  | Opaque name -> "<" ^ name ^ ">"
  | List values -> "[" ^ String.concat "; " (List.map to_ocaml values) ^ "]"
  | Constructor { name; _ } | Tagged { name; arguments = []; _ } -> name
  | Tagged { name; arguments = [ argument ]; _ } ->
      name ^ " " ^ to_argument argument
  | Tagged { name; arguments; _ } -> name ^ " " ^ to_ocaml (Tuple arguments)
  | Tuple values -> "(" ^ String.concat ", " (List.map to_ocaml values) ^ ")"
  | Record fields ->
      let field (name, value) = name ^ " = " ^ to_ocaml value in
      "{ " ^ String.concat "; " (List.map field fields) ^ " }"

and to_argument = function
  | Int n when (n :> int) < 0 -> "(" ^ string_of_int (n :> int) ^ ")"
  | Tagged { arguments = _ :: _; _ } as value -> "(" ^ to_ocaml value ^ ")"
  | value -> to_ocaml value

let rec to_json = function
  | Unit -> `String "()"
  | Bool b -> `Bool b
  | Int n -> `Int (n :> int)
  | String text -> `String text
  | Opaque _ as value -> `String (to_ocaml value)
  | List values -> `List (List.map to_json values)
  | Constructor { name; _ } | Tagged { name; arguments = []; _ } -> `String name
  | Tagged { name; arguments; _ } ->
      `Assoc [ (name, `List (List.map to_json arguments)) ]
  | Tuple values -> `List (List.map to_json values)
  | Record fields ->
      `Assoc (List.map (fun (name, value) -> (name, to_json value)) fields)
