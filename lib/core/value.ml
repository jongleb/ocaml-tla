type t =
  | Unit
  | Bool of bool
  | Int of Safe_int.t
  | Constructor of { type_name : string; name : string }
  | Tuple of t list
  | Record of (string * t) list

let rec to_ocaml = function
  | Unit -> "()"
  | Bool b -> string_of_bool b
  | Int n -> string_of_int (n :> int)
  | Constructor { name; _ } -> name
  | Tuple values -> "(" ^ String.concat ", " (List.map to_ocaml values) ^ ")"
  | Record fields ->
      let field (name, value) = name ^ " = " ^ to_ocaml value in
      "{ " ^ String.concat "; " (List.map field fields) ^ " }"

let to_argument = function
  | Int n when (n :> int) < 0 -> "(" ^ string_of_int (n :> int) ^ ")"
  | value -> to_ocaml value

let rec to_json = function
  | Unit -> `String "()"
  | Bool b -> `Bool b
  | Int n -> `Int (n :> int)
  | Constructor { name; _ } -> `String name
  | Tuple values -> `List (List.map to_json values)
  | Record fields ->
      `Assoc (List.map (fun (name, value) -> (name, to_json value)) fields)
