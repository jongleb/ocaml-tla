exception Ill_typed of string

module Bindings = Map.Make (Int)

let ill_typed message = raise (Ill_typed message)

let rec bind pattern value env =
  let all patterns values =
    List.fold_left2
      (fun env pattern value ->
        Option.bind env (fun env -> bind pattern value env))
      (Some env) patterns values
  in
  match ((pattern : Expr.pattern), (value : Value.t)) with
  | Wildcard, _ -> Some env
  | Bind { id; _ }, _ -> Some (Bindings.add id value env)
  | Boolean expected, Bool actual ->
      if Bool.equal expected actual then Some env else None
  | Integer expected, Int actual -> if expected = actual then Some env else None
  | Named (inner, { id; _ }), _ ->
      Option.map (Bindings.add id value) (bind inner value env)
  | Either (first, second), _ -> (
      match bind first value env with
      | Some env -> Some env
      | None -> bind second value env)
  | Text expected, String actual ->
      if String.equal expected actual then Some env else None
  | Empty_list, List [] -> Some env
  | Empty_list, List (_ :: _) | Cons _, List [] -> None
  | Cons (head, tail), List (first :: rest) ->
      all [ head; tail ] [ first; List rest ]
  | Nullary { name; _ }, Constructor actual ->
      if String.equal name actual.name then Some env else None
  | Tagged { name; arguments; _ }, Tagged actual ->
      if String.equal name actual.name then all arguments actual.arguments
      else None
  | Components patterns, Tuple values -> all patterns values
  | Fields (_, fields), Record values ->
      all (List.map snd fields)
        (List.map (fun (name, _) -> List.assoc name values) fields)
  | ( ( Boolean _ | Integer _ | Text _ | Empty_list | Cons _ | Nullary _
      | Tagged _ | Components _ | Fields _ ),
      _ ) ->
      ill_typed "pattern does not fit its value"

let rec call functions id arguments =
  let func =
    match
      List.find_opt (fun (f : Model.func) -> String.equal f.id id) functions
    with
    | Some func -> func
    | None -> ill_typed ("unknown function " ^ id)
  in
  let env =
    List.fold_left2
      (fun env (binder : Expr.binder) value -> Bindings.add binder.id value env)
      Bindings.empty
      (func.params @ List.map (fun (c : Model.choice) -> c.binder) func.choices)
      arguments
  in
  eval functions env func.body

and eval functions env (expr : Expr.t) : (Value.t, Fault.t) result =
  let ( let* ) = Result.bind in
  let truth expr =
    let* value = eval functions env expr in
    match value with
    | Bool b -> Ok b
    | Unit | Int _ | String _ | Opaque _ | List _ | Constructor _ | Tagged _
    | Tuple _ | Record _ | Set _ | Map _ ->
        ill_typed "expected a boolean"
  in
  let siblings exprs =
    List.fold_right
      (fun result rest ->
        match (result, rest) with
        | Ok value, Ok values -> Ok (value :: values)
        | Error fault, Error other -> Error (Fault.merge fault other)
        | Error fault, Ok _ | Ok _, Error fault -> Error fault)
      (List.map (eval functions env) exprs)
      (Ok [])
  in
  let integers a b combine =
    let* values = siblings [ a; b ] in
    match values with
    | [ Int a; Int b ] -> combine a b
    | _ -> ill_typed "expected two integers"
  in
  let arithmetic (site : Site.t) operation a b =
    integers a b (fun a b ->
        Option.fold ~none:(Error (Fault.At site))
          ~some:(fun n -> Ok (Value.Int n))
          (operation a b))
  in
  let ordered a b holds =
    let* values = siblings [ a; b ] in
    match values with
    | [ Int a; Int b ] ->
        Ok (Value.Bool (holds (Int.compare (a :> int) (b :> int))))
    | [ String a; String b ] -> Ok (Value.Bool (holds (String.compare a b)))
    | _ -> ill_typed "expected two integers or strings"
  in
  match expr.desc with
  | Constant value -> Ok value
  | Variable { id; _ } -> Ok (Bindings.find id env)
  | Let (bindings, body) ->
      let* values = siblings (List.map snd bindings) in
      let env =
        List.fold_left2
          (fun env (pattern, _) value ->
            match bind pattern value env with
            | Some env -> env
            | None -> ill_typed "refutable let")
          env bindings values
      in
      eval functions env body
  | If (condition, yes, no) ->
      let* condition = truth condition in
      eval functions env (if condition then yes else no)
  | Match (scrutinee, cases) ->
      let* value = eval functions env scrutinee in
      let rec choose = function
        | [] -> ill_typed "partial match"
        | ({ pattern; guard; body } : Expr.case) :: rest -> (
            match (bind pattern value env, guard) with
            | None, _ -> choose rest
            | Some env, None -> eval functions env body
            | Some env, Some guard -> (
                let* holds = eval functions env guard in
                match holds with
                | Bool true -> eval functions env body
                | Bool false -> choose rest
                | Unit | Int _ | String _ | Opaque _ | List _ | Constructor _
                | Tagged _ | Tuple _ | Record _ | Set _ | Map _ ->
                    ill_typed "expected a boolean"))
      in
      choose cases
  | Construct { type_name; name; arguments } ->
      Result.map
        (fun arguments -> Value.Tagged { type_name; name; arguments })
        (siblings arguments)
  | List exprs -> Result.map (fun values -> Value.List values) (siblings exprs)
  | Append (a, b) -> (
      let* values = siblings [ a; b ] in
      match values with
      | [ List a; List b ] -> Ok (Value.List (a @ b))
      | _ -> ill_typed "expected two lists")
  | Length list -> (
      let* value = eval functions env list in
      match value with
      | List values ->
          Option.fold
            ~none:(fun () -> ill_typed "a list this long")
            ~some:(fun n () -> Ok (Value.Int n))
            (Safe_int.of_int (List.length values))
            ()
      | _ -> ill_typed "expected a list")
  | Fold { list; initial; accumulator; item; step } -> (
      let* values = siblings [ list; initial ] in
      match values with
      | [ List items; initial ] ->
          List.fold_left
            (fun reached value ->
              let* reached = reached in
              eval functions
                (Bindings.add item.id value
                   (Bindings.add accumulator.id reached env))
                step)
            (Ok initial) items
      | _ -> ill_typed "expected a list")
  | Items collection -> (
      let* value = eval functions env collection in
      match value with
      | Set values -> Ok (Value.List values)
      | Map bindings ->
          Ok
            (List
               (List.map
                  (fun (key, value) -> Value.Tuple [ key; value ])
                  bindings))
      | _ -> ill_typed "expected a map or set")
  | Collect list -> (
      let* value = eval functions env list in
      match (value, expr.ty) with
      | List values, Collection { holds = Elements; _ } -> Ok (Value.Set values)
      | List items, Collection { holds = Bindings _; _ } ->
          let binding = function
            | Value.Tuple [ key; value ] -> (key, value)
            | _ -> ill_typed "expected a key and a value"
          in
          Ok (Map (List.map binding items))
      | _ -> ill_typed "expected a list of items")
  | Tuple exprs ->
      Result.map (fun values -> Value.Tuple values) (siblings exprs)
  | Record fields ->
      Result.map
        (fun values -> Value.Record (List.combine (List.map fst fields) values))
        (siblings (List.map snd fields))
  | Update (base, updates) -> (
      let* values = siblings (base :: List.map snd updates) in
      match values with
      | Record fields :: values ->
          let replacements = List.combine (List.map fst updates) values in
          let replace (name, old) =
            (name, Option.value ~default:old (List.assoc_opt name replacements))
          in
          Ok (Value.Record (List.map replace fields))
      | _ -> ill_typed "expected a record")
  | Field (record, name) -> (
      let* value = eval functions env record in
      match value with
      | Record fields -> Ok (List.assoc name fields)
      | Unit | Bool _ | Int _ | String _ | Opaque _ | List _ | Constructor _
      | Tagged _ | Tuple _ | Set _ | Map _ ->
          ill_typed "expected a record")
  | Add (site, a, b) -> arithmetic site Safe_int.add a b
  | Subtract (site, a, b) -> arithmetic site Safe_int.subtract a b
  | Negate operand -> (
      let* value = eval functions env operand in
      match value with
      | Int n -> Ok (Value.Int (Safe_int.negate n))
      | Unit | Bool _ | String _ | Opaque _ | List _ | Constructor _ | Tagged _
      | Tuple _ | Record _ | Set _ | Map _ ->
          ill_typed "expected an integer")
  | Compare (Equal, a, b) ->
      let* values = siblings [ a; b ] in
      Ok (Value.Bool (List.nth values 0 = List.nth values 1))
  | Compare (Different, a, b) ->
      let* values = siblings [ a; b ] in
      Ok (Value.Bool (List.nth values 0 <> List.nth values 1))
  | Compare (Less, a, b) -> ordered a b (fun order -> order < 0)
  | Compare (Less_equal, a, b) -> ordered a b (fun order -> order <= 0)
  | Compare (Greater, a, b) -> ordered a b (fun order -> order > 0)
  | Compare (Greater_equal, a, b) -> ordered a b (fun order -> order >= 0)
  | Not operand -> Result.map (fun b -> Value.Bool (not b)) (truth operand)
  | And (a, b) ->
      let* a = truth a in
      if a then eval functions env b else Ok (Value.Bool false)
  | Or (a, b) ->
      let* a = truth a in
      if a then Ok (Value.Bool true) else eval functions env b
  | Call (id, arguments) ->
      let* values = siblings arguments in
      call functions id values
  | Assert (site, condition) ->
      let* condition = truth condition in
      if condition then Ok Value.Unit else Error (At site)
  | Fail site -> Error (At site)
