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
  | Set of t list
  | Map of (t * t) list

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
  | Set values -> "{" ^ String.concat "; " (List.map to_ocaml values) ^ "}"
  | Map bindings ->
      let binding (key, value) = to_ocaml key ^ " -> " ^ to_ocaml value in
      "{" ^ String.concat "; " (List.map binding bindings) ^ "}"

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
  | Tuple values | Set values -> `List (List.map to_json values)
  | Map bindings ->
      `List
        (List.map
           (fun (key, value) -> `List [ to_json key; to_json value ])
           bindings)
  | Record fields ->
      `Assoc (List.map (fun (name, value) -> (name, to_json value)) fields)

let rec strings = function
  | String text -> [ text ]
  | Unit | Bool _ | Int _ | Opaque _ | Constructor _ -> []
  | List values | Tagged { arguments = values; _ } | Tuple values | Set values
    ->
      List.concat_map strings values
  | Record fields -> List.concat_map (fun (_, value) -> strings value) fields
  | Map bindings ->
      List.concat_map (fun (key, value) -> strings key @ strings value) bindings
