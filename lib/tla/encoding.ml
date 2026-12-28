open Ocaml_tla_core

let field_names fields =
  let names = Names.create () in
  List.map
    (fun field ->
      let letters =
        String.exists (fun c -> c <> '_' && (c < '0' || c > '9')) field
      in
      (field, Names.fresh names (if letters then field else "f" ^ field)))
    fields

let tag ~type_name name = Names.sanitize type_name ^ "." ^ Names.sanitize name
let unit_tag = "unit"

let rec value : Value.t -> Syntax.t = function
  | Unit -> Text unit_tag
  | Bool b -> Truth b
  | Int n -> Integer (n :> int)
  | Constructor { type_name; name } -> Text (tag ~type_name name)
  | Tuple values -> Sequence (List.map value values)
  | Record fields ->
      let names = field_names (List.map fst fields) in
      Record
        (List.map
           (fun (name, field) -> (List.assoc name names, value field))
           fields)

let rec of_json (ty : Ty.t) (json : Yojson.Safe.t) =
  let ( let* ) = Result.bind in
  let mismatch () =
    Error
      (Printf.sprintf "%s is not a %s"
         (Yojson.Safe.to_string json)
         (Ty.to_string ty))
  in
  let rec all = function
    | [] -> Ok []
    | (ty, json) :: rest ->
        let* value = of_json ty json in
        let* values = all rest in
        Ok (value :: values)
  in
  match (ty, json) with
  | Unit, `String text when String.equal text unit_tag -> Ok Value.Unit
  | Bool, `Bool b -> Ok (Bool b)
  | Int, `Int n ->
      Option.fold ~none:(mismatch ())
        ~some:(fun n -> Ok (Value.Int n))
        (Safe_int.of_int n)
  | ( Variant { variant_name = type_name; constructors = first, rest; _ },
      `String text ) ->
      Option.fold ~none:(mismatch ())
        ~some:(fun name -> Ok (Value.Constructor { type_name; name }))
        (List.find_opt
           (fun name -> String.equal text (tag ~type_name name))
           (first :: rest))
  | Tuple types, `List items when List.compare_lengths types items = 0 ->
      let* values = all (List.combine types items) in
      Ok (Value.Tuple values)
  | Record { fields; _ }, `Assoc members
    when List.compare_lengths fields members = 0 ->
      let names = field_names (List.map fst fields) in
      let found =
        List.filter_map
          (fun (name, ty) ->
            Option.map
              (fun json -> (ty, json))
              (List.assoc_opt (List.assoc name names) members))
          fields
      in
      if List.compare_lengths found fields <> 0 then mismatch ()
      else
        let* values = all found in
        Ok (Value.Record (List.combine (List.map fst fields) values))
  | (Unit | Bool | Int | Variant _ | Tuple _ | Record _), _ -> mismatch ()
