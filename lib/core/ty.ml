type t =
  | Unit
  | Bool
  | Int
  | Variant of variant
  | Sum of sum
  | Option of t
  | Record of record
  | Tuple of t list

and variant = {
  variant_key : string;
  variant_name : string;
  constructors : string * string list;
}

and sum = { sum_key : string; sum_name : string; cases : case * case list }
and case = { case_name : string; payload : t list }

and record = {
  record_key : string;
  record_name : string;
  fields : (string * t) list;
}

type cardinality = Finite of int | Needs_domain

let rec equal a b =
  match (a, b) with
  | Unit, Unit | Bool, Bool | Int, Int -> true
  | Variant a, Variant b -> String.equal a.variant_key b.variant_key
  | Sum a, Sum b -> String.equal a.sum_key b.sum_key
  | Option a, Option b -> equal a b
  | Record a, Record b -> String.equal a.record_key b.record_key
  | Tuple a, Tuple b -> List.equal equal a b
  | (Unit | Bool | Int | Variant _ | Sum _ | Option _ | Record _ | Tuple _), _
    ->
      false

let rec key = function
  | Unit -> "unit"
  | Bool -> "bool"
  | Int -> "int"
  | Variant { variant_key; _ } -> variant_key
  | Sum { sum_key; _ } -> sum_key
  | Record { record_key; _ } -> record_key
  | Option ty -> "option(" ^ key ty ^ ")"
  | Tuple types -> "(" ^ String.concat "," (List.map key types) ^ ")"

let option_name = "option"

let option_cases ty =
  [
    { case_name = "None"; payload = [] };
    { case_name = "Some"; payload = [ ty ] };
  ]

let rec to_string = function
  | Unit -> "unit"
  | Bool -> "bool"
  | Int -> "int"
  | Variant { variant_name; _ } -> variant_name
  | Sum { sum_name; _ } -> sum_name
  | Record { record_name; _ } -> record_name
  | Option ty -> component ty ^ " option"
  | Tuple types -> String.concat " * " (List.map component types)

and component = function
  | Tuple _ as ty -> "(" ^ to_string ty ^ ")"
  | (Unit | Bool | Int | Variant _ | Sum _ | Option _ | Record _) as ty ->
      to_string ty

let multiply a b = if a <> 0 && b > max_int / a then max_int else a * b

let rec cardinality ~integers = function
  | Unit -> Finite 1
  | Bool -> Finite 2
  | Int -> integers
  | Variant { constructors = _, rest; _ } -> Finite (1 + List.length rest)
  | Sum { cases = first, rest; _ } -> total ~integers (first :: rest)
  | Option ty -> total ~integers (option_cases ty)
  | Record { fields; _ } -> product ~integers (List.map snd fields)
  | Tuple types -> product ~integers types

and total ~integers cases =
  let add a b = if a > max_int - b then max_int else a + b in
  List.fold_left
    (fun total { payload; _ } ->
      match (total, product ~integers payload) with
      | Finite a, Finite b -> Finite (add a b)
      | Needs_domain, _ | _, Needs_domain -> Needs_domain)
    (Finite 0) cases

and product ~integers types =
  List.fold_left
    (fun total ty ->
      match (total, cardinality ~integers ty) with
      | Finite a, Finite b -> Finite (multiply a b)
      | Needs_domain, _ | _, Needs_domain -> Needs_domain)
    (Finite 1) types

let rec enumerate ~integers = function
  | Unit -> [ Value.Unit ]
  | Bool -> [ Value.Bool false; Value.Bool true ]
  | Int -> integers
  | Variant { variant_name; constructors = first, rest; _ } ->
      List.map
        (fun name -> Value.Constructor { type_name = variant_name; name })
        (first :: rest)
  | Sum { sum_name; cases = first, rest; _ } ->
      tagged ~integers sum_name (first :: rest)
  | Option ty -> tagged ~integers option_name (option_cases ty)
  | Record { fields; _ } ->
      List.map
        (fun values -> Value.Record (List.combine (List.map fst fields) values))
        (combinations ~integers (List.map snd fields))
  | Tuple types ->
      List.map (fun values -> Value.Tuple values) (combinations ~integers types)

and tagged ~integers type_name cases =
  List.concat_map
    (fun { case_name = name; payload } ->
      List.map
        (fun arguments -> Value.Tagged { type_name; name; arguments })
        (combinations ~integers payload))
    cases

and combinations ~integers = function
  | [] -> [ [] ]
  | ty :: rest ->
      let tails = combinations ~integers rest in
      List.concat_map
        (fun head -> List.map (fun tail -> head :: tail) tails)
        (enumerate ~integers ty)
