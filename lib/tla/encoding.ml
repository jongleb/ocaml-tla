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

let unit_tag = "unit"
let opaque_tag = "opaque"

let escape text =
  let encode = function
    | ('"' | '\\' | '%') as c -> Printf.sprintf "%%%02x" (Char.code c)
    | ' ' .. '~' as c -> String.make 1 c
    | c -> Printf.sprintf "%%%02x" (Char.code c)
  in
  String.concat "" (List.map encode (List.of_seq (String.to_seq text)))

let tag ~type_name name =
  if String.equal type_name Ty.exception_name then type_name ^ "." ^ escape name
  else Names.sanitize type_name ^ "." ^ Names.sanitize name

let unescape text =
  match String.split_on_char '%' text with
  | [] -> Some text
  | plain :: escaped ->
      let decode part =
        if String.length part < 2 then None
        else
          Option.map
            (fun code ->
              String.make 1 (Char.chr code)
              ^ String.sub part 2 (String.length part - 2))
            (int_of_string_opt ("0x" ^ String.sub part 0 2))
      in
      let parts = List.filter_map decode escaped in
      if List.compare_lengths parts escaped = 0 then
        Some (String.concat "" (plain :: parts))
      else None

let rec value : Value.t -> Syntax.t = function
  | Unit -> Text unit_tag
  | Bool b -> Truth b
  | Int n -> Integer (n :> int)
  | String text -> Text (escape text)
  | Opaque _ -> Text opaque_tag
  | List values -> Sequence (List.map value values)
  | Constructor { type_name; name } -> Text (tag ~type_name name)
  | Tagged { type_name; name; arguments } ->
      Sequence (Text (tag ~type_name name) :: List.map value arguments)
  | Tuple values | Set values -> Sequence (List.map value values)
  | Map bindings ->
      Sequence
        (List.map
           (fun (key, held) -> Syntax.Sequence [ value key; value held ])
           bindings)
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
  let tagged type_name cases text items =
    let named (case : Ty.case) =
      String.equal text (tag ~type_name case.case_name)
      && List.compare_lengths case.payload items = 0
    in
    Option.fold ~none:(mismatch ())
      ~some:(fun ({ case_name = name; payload } : Ty.case) ->
        let* arguments = all (List.combine payload items) in
        Ok (Value.Tagged { type_name; name; arguments }))
      (List.find_opt named cases)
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
  | ( Sum { sum_name; cases = (lazy (first, rest)); _ },
      `List (`String text :: items) ) ->
      tagged sum_name (first :: rest) text items
  | Row (first, rest), `List (`String text :: items) ->
      tagged Ty.row_name (first :: rest) text items
  | Option ty, `List (`String text :: items) ->
      tagged Ty.option_name (Ty.option_cases ty) text items
  | Result { ok; error }, `List (`String text :: items) ->
      tagged Ty.result_name (Ty.result_cases ~ok ~error) text items
  | String, `String text ->
      Option.fold ~none:(mismatch ())
        ~some:(fun text -> Ok (Value.String text))
        (unescape text)
  | (Float | Opaque _), `String text when String.equal text opaque_tag ->
      Ok (Opaque (Ty.to_string ty))
  | List ty, `List items ->
      let* values = all (List.map (fun item -> (ty, item)) items) in
      Ok (Value.List values)
  | Collection ({ holds = Elements; _ } as collection), `List items ->
      let* values =
        all (List.map (fun item -> (Ty.item collection, item)) items)
      in
      Ok (Value.Set values)
  | Collection { keys; holds = Bindings held; _ }, `List items ->
      let rec bindings = function
        | [] -> Ok []
        | `List [ key; value ] :: rest ->
            let* key = of_json (Ty.key_type keys) key in
            let* value = of_json held value in
            let* rest = bindings rest in
            Ok ((key, value) :: rest)
        | _ :: _ -> mismatch ()
      in
      let* bindings = bindings items in
      Ok (Value.Map bindings)
  | Tuple types, `List items when List.compare_lengths types items = 0 ->
      let* values = all (List.combine types items) in
      Ok (Value.Tuple values)
  | Record { fields = (lazy fields); _ }, `Assoc members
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
  | ( ( Unit | Bool | Int | String | Float | Exception | Opaque _ | List _
      | Variant _ | Sum _ | Option _ | Result _ | Row _ | Tuple _ | Record _
      | Collection _ ),
      _ ) ->
      mismatch ()
