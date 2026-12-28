type t =
  | Unit
  | Bool
  | Int
  | Variant of variant
  | Record of record
  | Tuple of t list

and variant = {
  variant_key : string;
  variant_name : string;
  constructors : string * string list;
}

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
  | Record a, Record b -> String.equal a.record_key b.record_key
  | Tuple a, Tuple b -> List.equal equal a b
  | (Unit | Bool | Int | Variant _ | Record _ | Tuple _), _ -> false

let rec to_string = function
  | Unit -> "unit"
  | Bool -> "bool"
  | Int -> "int"
  | Variant { variant_name; _ } -> variant_name
  | Record { record_name; _ } -> record_name
  | Tuple types ->
      let component ty =
        match ty with
        | Tuple _ -> "(" ^ to_string ty ^ ")"
        | Unit | Bool | Int | Variant _ | Record _ -> to_string ty
      in
      String.concat " * " (List.map component types)

let multiply a b = if a <> 0 && b > max_int / a then max_int else a * b

let rec cardinality = function
  | Unit -> Finite 1
  | Bool -> Finite 2
  | Int -> Needs_domain
  | Variant { constructors = _, rest; _ } -> Finite (1 + List.length rest)
  | Record { fields; _ } -> product (List.map snd fields)
  | Tuple types -> product types

and product types =
  List.fold_left
    (fun total ty ->
      match (total, cardinality ty) with
      | Finite a, Finite b -> Finite (multiply a b)
      | Needs_domain, _ | _, Needs_domain -> Needs_domain)
    (Finite 1) types

let rec enumerate = function
  | Unit -> [ Value.Unit ]
  | Bool -> [ Value.Bool false; Value.Bool true ]
  | Int -> []
  | Variant { variant_name; constructors = first, rest; _ } ->
      List.map
        (fun name -> Value.Constructor { type_name = variant_name; name })
        (first :: rest)
  | Record { fields; _ } ->
      List.map
        (fun values -> Value.Record (List.combine (List.map fst fields) values))
        (combinations (List.map snd fields))
  | Tuple types ->
      List.map (fun values -> Value.Tuple values) (combinations types)

and combinations = function
  | [] -> [ [] ]
  | ty :: rest ->
      let tails = combinations rest in
      List.concat_map
        (fun head -> List.map (fun tail -> head :: tail) tails)
        (enumerate ty)
