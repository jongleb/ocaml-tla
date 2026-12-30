type t =
  | Unit
  | Bool
  | Int
  | String
  | Float
  | Exception
  | Opaque of opaque
  | List of t
  | Variant of variant
  | Sum of sum
  | Option of t
  | Result of { ok : t; error : t }
  | Row of case * case list
  | Record of record
  | Tuple of t list
  | Collection of collection

and opaque = { opaque_key : string; opaque_name : string; opaque_unit : string }

and variant = {
  variant_key : string;
  variant_name : string;
  constructors : string * string list;
}

and sum = {
  sum_key : string;
  sum_name : string;
  cases : (case * case list) Lazy.t;
}

and case = { case_name : string; payload : t list }

and record = {
  record_key : string;
  record_name : string;
  fields : (string * t) list Lazy.t;
}

and collection = {
  collection_key : string;
  collection_name : string;
  keys : keys;
  holds : holds;
}

and keys = Integer_keys | String_keys
and holds = Elements | Bindings of t

type source = Integers | Strings | Lists | Recursion | Hidden

let rec equal a b =
  match (a, b) with
  | Unit, Unit
  | Bool, Bool
  | Int, Int
  | String, String
  | Float, Float
  | Exception, Exception ->
      true
  | Opaque a, Opaque b -> String.equal a.opaque_key b.opaque_key
  | List a, List b -> equal a b
  | Variant a, Variant b -> String.equal a.variant_key b.variant_key
  | Sum a, Sum b -> String.equal a.sum_key b.sum_key
  | Option a, Option b -> equal a b
  | Result a, Result b -> equal a.ok b.ok && equal a.error b.error
  | Row (a, more_a), Row (b, more_b) ->
      let same a b =
        String.equal a.case_name b.case_name
        && List.equal equal a.payload b.payload
      in
      List.equal same (a :: more_a) (b :: more_b)
  | Record a, Record b -> String.equal a.record_key b.record_key
  | Tuple a, Tuple b -> List.equal equal a b
  | Collection a, Collection b -> (
      String.equal a.collection_key b.collection_key
      &&
      match (a.holds, b.holds) with
      | Elements, Elements -> true
      | Bindings a, Bindings b -> equal a b
      | (Elements | Bindings _), _ -> false)
  | ( ( Unit | Bool | Int | String | Float | Exception | Opaque _ | List _
      | Variant _ | Sum _ | Option _ | Result _ | Row _ | Record _ | Tuple _
      | Collection _ ),
      _ ) ->
      false

let exception_name = "exn"

let rec key = function
  | Unit -> "unit"
  | Bool -> "bool"
  | Int -> "int"
  | String -> "string"
  | Float -> "float"
  | Exception -> exception_name
  | Opaque { opaque_key; _ } -> opaque_key
  | Variant { variant_key; _ } -> variant_key
  | Sum { sum_key; _ } -> sum_key
  | Record { record_key; _ } -> record_key
  | Option ty -> "option(" ^ key ty ^ ")"
  | Result { ok; error } -> Printf.sprintf "result(%s,%s)" (key ok) (key error)
  | Row (first, rest) ->
      let case { case_name; payload } =
        case_name ^ "(" ^ String.concat "," (List.map key payload) ^ ")"
      in
      "[" ^ String.concat "|" (List.map case (first :: rest)) ^ "]"
  | List ty -> "list(" ^ key ty ^ ")"
  | Tuple types -> "(" ^ String.concat "," (List.map key types) ^ ")"
  | Collection { collection_key; holds = Elements; _ } -> collection_key
  | Collection { collection_key; holds = Bindings value; _ } ->
      collection_key ^ "(" ^ key value ^ ")"

let option_name = "option"

let option_cases ty =
  [
    { case_name = "None"; payload = [] };
    { case_name = "Some"; payload = [ ty ] };
  ]

let row_name = "row"
let row_case tag payload = { case_name = "`" ^ tag; payload }
let result_name = "result"

let result_cases ~ok ~error =
  [
    { case_name = "Ok"; payload = [ ok ] };
    { case_name = "Error"; payload = [ error ] };
  ]

let rec to_string = function
  | Unit -> "unit"
  | Bool -> "bool"
  | Int -> "int"
  | String -> "string"
  | Float -> "float"
  | Exception -> exception_name
  | Opaque { opaque_name; _ } -> opaque_name
  | Variant { variant_name; _ } -> variant_name
  | Sum { sum_name; _ } -> sum_name
  | Record { record_name; _ } -> record_name
  | Option ty -> component ty ^ " option"
  | Result { ok; error } ->
      Printf.sprintf "(%s, %s) result" (to_string ok) (to_string error)
  | Row (first, rest) ->
      let case { case_name; payload } =
        String.concat " of " (case_name :: List.map to_string payload)
      in
      "[ " ^ String.concat " | " (List.map case (first :: rest)) ^ " ]"
  | List ty -> component ty ^ " list"
  | Tuple types -> String.concat " * " (List.map component types)
  | Collection { collection_name; holds = Elements; _ } -> collection_name
  | Collection { collection_name; holds = Bindings value; _ } ->
      component value ^ " " ^ collection_name

and component = function
  | Tuple _ as ty -> "(" ^ to_string ty ^ ")"
  | ( Unit | Bool | Int | String | Float | Exception | Opaque _ | List _
    | Variant _ | Sum _ | Option _ | Result _ | Row _ | Record _ | Collection _
      ) as ty ->
      to_string ty

let children = function
  | Unit | Bool | Int | String | Variant _ | Float | Exception | Opaque _
  | Collection { holds = Elements; _ } ->
      []
  | List ty | Option ty | Collection { holds = Bindings ty; _ } -> [ ty ]
  | Result { ok; error } -> [ ok; error ]
  | Tuple types -> types
  | Record { fields = (lazy fields); _ } -> List.map snd fields
  | Sum { cases = (lazy (first, rest)); _ } | Row (first, rest) ->
      List.concat_map (fun { payload; _ } -> payload) (first :: rest)

let sources ty =
  let seen = Hashtbl.create 16 in
  let rec visit ty =
    match (ty, Hashtbl.find_opt seen (key ty)) with
    | _, Some `Open -> [ Recursion ]
    | _, Some `Closed -> []
    | Int, None -> [ Integers ]
    | String, None -> [ Strings ]
    | (Float | Exception | Opaque _), None -> [ Hidden ]
    | Collection _, None -> [ Lists ]
    | List _, None -> Lists :: inside ty
    | ( ( Unit | Bool | Variant _ | Sum _ | Option _ | Result _ | Row _
        | Record _ | Tuple _ ),
        None ) ->
        inside ty
  and inside ty =
    Hashtbl.replace seen (key ty) `Open;
    let found = List.concat_map visit (children ty) in
    Hashtbl.replace seen (key ty) `Closed;
    found
  in
  List.sort_uniq compare (visit ty)

let multiply a b = if a <> 0 && b > max_int / a then max_int else a * b

let rec size ~count = function
  | Unit -> 1
  | Bool -> 2
  | Int -> count Integers
  | String -> count Strings
  | Float | Exception | Opaque _ -> count Hidden
  | List _ | Collection _ -> count Lists
  | Variant { constructors = _, rest; _ } -> 1 + List.length rest
  | Sum { cases = (lazy (first, rest)); _ } | Row (first, rest) ->
      total ~count (first :: rest)
  | Option ty -> total ~count (option_cases ty)
  | Result { ok; error } -> total ~count (result_cases ~ok ~error)
  | Record { fields = (lazy fields); _ } -> product ~count (List.map snd fields)
  | Tuple types -> product ~count types

and total ~count cases =
  let add a b = if a > max_int - b then max_int else a + b in
  List.fold_left
    (fun total { payload; _ } -> add total (product ~count payload))
    0 cases

and product ~count types =
  List.fold_left (fun total ty -> multiply total (size ~count ty)) 1 types

let rec enumerate ~values = function
  | Unit -> [ Value.Unit ]
  | Bool -> [ Value.Bool false; Value.Bool true ]
  | Int -> values Integers
  | String -> values Strings
  | Float | Exception | Opaque _ -> values Hidden
  | List _ | Collection _ -> values Lists
  | Variant { variant_name; constructors = first, rest; _ } ->
      List.map
        (fun name -> Value.Constructor { type_name = variant_name; name })
        (first :: rest)
  | Sum { sum_name; cases = (lazy (first, rest)); _ } ->
      tagged ~values sum_name (first :: rest)
  | Row (first, rest) -> tagged ~values row_name (first :: rest)
  | Option ty -> tagged ~values option_name (option_cases ty)
  | Result { ok; error } -> tagged ~values result_name (result_cases ~ok ~error)
  | Record { fields = (lazy fields); _ } ->
      List.map
        (fun values -> Value.Record (List.combine (List.map fst fields) values))
        (combinations ~values (List.map snd fields))
  | Tuple types ->
      List.map (fun values -> Value.Tuple values) (combinations ~values types)

and tagged ~values type_name cases =
  List.concat_map
    (fun { case_name = name; payload } ->
      List.map
        (fun arguments -> Value.Tagged { type_name; name; arguments })
        (combinations ~values payload))
    cases

and combinations ~values = function
  | [] -> [ [] ]
  | ty :: rest ->
      let tails = combinations ~values rest in
      List.concat_map
        (fun head -> List.map (fun tail -> head :: tail) tails)
        (enumerate ~values ty)

let part found ty =
  let seen = Hashtbl.create 16 in
  let rec visit ty =
    if Hashtbl.mem seen (key ty) then None
    else (
      Hashtbl.replace seen (key ty) ();
      match found ty with
      | Some _ as name -> name
      | None -> List.find_map visit (children ty))
  in
  visit ty

let hidden_part ty =
  part
    (function
      | (Float | Exception | Opaque _) as ty -> Some (to_string ty) | _ -> None)
    ty

let collection_part ty =
  part (function Collection _ as ty -> Some (to_string ty) | _ -> None) ty

let exception_part ty =
  part (function Exception as ty -> Some (to_string ty) | _ -> None) ty

let key_type = function Integer_keys -> Int | String_keys -> String

let item { keys; holds; _ } =
  match holds with
  | Elements -> key_type keys
  | Bindings value -> Tuple [ key_type keys; value ]
