open Ocaml_tla_core

type check = Holds of Model.property | Evaluates of Model.property | No_fault
type fault_variable = Tracked | Absent

type t = {
  model : Model.t;
  tla : string;
  cfg : string;
  map : Yojson.Safe.t;
  actions : (string * Model.action) list;
  checks : (string * check) list;
  fault_variable : fault_variable;
}

(** Code for an expression. [Checked] code yields <<"ok", v>> or <<"fault",
    tag>>. *)
type code = Pure of Syntax.t | Checked of Syntax.t

(** Whether calling a function can fail. *)
type totality = Total | Partial

type operator = {
  operator_name : string;
  totality : totality;
  cycle : Site.t option;
}
(** One in a circle takes the depth of the call first. *)

let no_fault = "none"

let of_model (model : Model.t) =
  let open Syntax in
  let names = Names.create () in
  let reserve text = Names.fresh names text in
  let state = reserve "s" and fault = reserve "fault" in
  let ok = reserve "Ok" and failed = reserve "Fault" in
  let raised = reserve "Raised" in
  let ranged = reserve "InRange" and merge = reserve "Merge" in
  let range_faults = reserve "RangeFaults" in
  let rank = reserve "Rank" and depth = reserve "depth" in
  let fits = reserve "Fits" in
  let quotient = reserve "Quotient" and remainder = reserve "Remainder" in
  let helpers = ref [] in
  let ranked = ref [] and ordering = ref `Unused in
  let spellings = ref [] in
  let init = reserve "Init" and next = reserve "Next" in
  let specification = reserve "Spec" in
  let operators = Hashtbl.create 16 in
  let binders = Hashtbl.create 64 in
  let binder (b : Expr.binder) =
    match Hashtbl.find_opt binders b.id with
    | Some name -> name
    | None ->
        let name = reserve ("v_" ^ b.name) in
        Hashtbl.replace binders b.id name;
        name
  in
  let succeeded result = Infix ("=", Item (result, 1), Text "ok") in
  let is_raised result = Infix ("=", Item (result, 1), Text "raise") in
  let as_checked = function
    | Checked code -> code
    | Pure value -> Apply (ok, [ value ])
  in
  let branches a b make =
    match (a, b) with
    | Pure a, Pure b -> Pure (make a b)
    | (Pure _ | Checked _), _ -> Checked (make (as_checked a) (as_checked b))
  in
  let simple = function
    | Name _ | Integer _ | Text _ | Truth _ -> `Simple
    | _ -> `Compound
  in
  let named label value body =
    match simple value with
    | `Simple -> body value
    | `Compound ->
        let name = reserve label in
        let wrap = function
          | Pure code -> Pure (Let ([ (name, value) ], code))
          | Checked code -> Checked (Let ([ (name, value) ], code))
        in
        wrap (body (Name name))
  in
  let siblings codes body =
    let results =
      List.map
        (function
          | Pure value -> (value, None)
          | Checked code ->
              let name = reserve "r" in
              (Item (Name name, 2), Some (name, code)))
        codes
    in
    let values = List.map fst results in
    match List.filter_map snd results with
    | [] -> body values
    | (first, _) :: rest as definitions ->
        let merged =
          List.fold_left
            (fun merged (name, _) -> Apply (merge, [ merged; Name name ]))
            (Name first) rest
        in
        let guarded combined =
          If (succeeded combined, as_checked (body values), combined)
        in
        Checked
          (Let
             ( definitions,
               match merged with
               | Name _ -> guarded merged
               | _ ->
                   let name = reserve "r" in
                   Let ([ (name, merged) ], guarded (Name name)) ))
  in
  let field_name (record : Ty.record) name =
    List.assoc name
      (Encoding.field_names (List.map fst (Lazy.force record.fields)))
  in
  let record_field (expr : Expr.t) name =
    match expr.ty with
    | Record record -> field_name record name
    | Unit | Bool | Int | String | Float | Exception | Opaque _ | List _
    | Variant _ | Sum _ | Option _ | Result _ | Row _ | Tuple _ | Collection _
      ->
        Names.sanitize name
  in
  let conjunction a b = Infix ("/\\", a, b) in
  let all_of = function
    | [] -> Truth true
    | first :: others -> List.fold_left conjunction first others
  in
  let rec tests (pattern : Expr.pattern) value =
    match pattern with
    | Wildcard | Bind _ -> []
    | Boolean true -> [ value ]
    | Boolean false -> [ Prefix ("~", value) ]
    | Integer n -> [ Infix ("=", value, Encoding.value (Int n)) ]
    | Text text -> [ Infix ("=", value, Encoding.value (Value.String text)) ]
    | Empty_list -> [ Infix ("=", value, Sequence []) ]
    | Cons (head, tail) ->
        (Infix ("#", value, Sequence []) :: tests head (Item (value, 1)))
        @ tests tail (Apply ("Tail", [ value ]))
    | Named (inner, _) -> tests inner value
    | Either (first, second) -> (
        match (tests first value, tests second value) with
        | [], _ | _, [] -> []
        | first, second -> [ Infix ("\\/", all_of first, all_of second) ])
    | Nullary { type_name; name } ->
        [ Infix ("=", value, Text (Encoding.tag ~type_name name)) ]
    | Tagged { type_name; name; arguments } ->
        Infix ("=", Item (value, 1), Text (Encoding.tag ~type_name name))
        :: components ~from:2 tests arguments value
    | Components patterns -> components ~from:1 tests patterns value
    | Fields (record, fields) -> members tests record fields value
  and bound (pattern : Expr.pattern) value =
    match pattern with
    | Wildcard | Boolean _ | Integer _ | Text _ | Empty_list | Nullary _ -> []
    | Cons (head, tail) ->
        bound head (Item (value, 1)) @ bound tail (Apply ("Tail", [ value ]))
    | Named (inner, b) -> (binder b, value) :: bound inner value
    | Either (first, second) -> (
        match tests first value with
        | [] -> bound first value
        | matches ->
            let others = bound second value in
            List.map
              (fun (name, value) ->
                (name, If (all_of matches, value, List.assoc name others)))
              (bound first value))
    | Bind b -> [ (binder b, value) ]
    | Tagged { arguments; _ } -> components ~from:2 bound arguments value
    | Components patterns -> components ~from:1 bound patterns value
    | Fields (record, fields) -> members bound record fields value
  and components :
      'a. from:int -> (Expr.pattern -> Syntax.t -> 'a list) -> _ -> _ -> 'a list
      =
   fun ~from visit patterns value ->
    List.concat
      (List.mapi (fun i p -> visit p (Item (value, i + from))) patterns)
  and members :
      'a. (Expr.pattern -> Syntax.t -> 'a list) -> _ -> _ -> _ -> 'a list =
   fun visit record fields value ->
    List.concat_map
      (fun (name, p) -> visit p (Member (value, field_name record name)))
      fields
  in
  let binding definitions body =
    match (definitions, body) with
    | [], _ -> body
    | _, Pure code -> Pure (Let (definitions, code))
    | _, Checked code -> Checked (Let (definitions, code))
  in
  let reach operator ~depth arguments =
    Apply
      ( operator.operator_name,
        Option.to_list (Option.map (fun _ -> depth) operator.cycle) @ arguments
      )
  in
  let translate_in cycle =
    let rec choose value cases ~otherwise =
      match ((cases : Expr.case list), otherwise) with
      | [], `Unreachable -> Pure (Text "unreachable")
      | [], `Give result -> Checked result
      | { pattern; guard; body } :: rest, _ -> (
          let matches = tests pattern value in
          let inside code = binding (bound pattern value) code in
          let either_way others =
            branches
              (inside
                 (siblings
                    (List.map translate (Option.to_list guard))
                    (fun holds ->
                      branches (translate body) others (fun yes no ->
                          If (all_of holds, yes, no)))))
              others
              (fun yes no ->
                match matches with
                | [] -> yes
                | _ -> If (all_of matches, yes, no))
          in
          match (guard, matches, rest, otherwise) with
          | None, [], _, _ | None, _, [], `Unreachable ->
              inside (translate body)
          | None, _, _, _ ->
              branches
                (inside (translate body))
                (choose value rest ~otherwise)
                (fun yes no -> If (all_of matches, yes, no))
          | Some _, _, _, _ -> (
              let name = reserve "rest" in
              let define code body = binding [ (name, code) ] body in
              match choose value rest ~otherwise with
              | Pure code -> define code (either_way (Pure (Name name)))
              | Checked code -> define code (either_way (Checked (Name name)))))
    and translate (expr : Expr.t) =
      match expr.desc with
      | Constant value ->
          ranked := Value.strings value @ !ranked;
          Pure (Encoding.value value)
      | Items inner | Collect inner -> translate inner
      | Variable b -> Pure (Name (binder b))
      | Let (bindings, body) ->
          siblings
            (List.map (fun (_, value) -> translate value) bindings)
            (fun values ->
              let rec destructure bindings values =
                match (bindings, values) with
                | (pattern, _) :: bindings, value :: values -> (
                    let rest () = destructure bindings values in
                    match (pattern : Expr.pattern) with
                    | Bind b -> binding [ (binder b, value) ] (rest ())
                    | Wildcard | Boolean _ | Integer _ | Text _ | Empty_list
                    | Nullary _ ->
                        rest ()
                    | Cons _ | Named _ | Either _ | Tagged _ | Components _
                    | Fields _ ->
                        named "m" value (fun value ->
                            binding (bound pattern value) (rest ())))
                | _ -> translate body
              in
              destructure bindings values)
      | If (condition, yes, no) ->
          siblings
            [ translate condition ]
            (fun values ->
              branches (translate yes) (translate no) (fun yes no ->
                  If (List.hd values, yes, no)))
      | Match (scrutinee, cases) ->
          siblings
            [ translate scrutinee ]
            (fun values ->
              named "m" (List.hd values) (fun value ->
                  choose value cases ~otherwise:`Unreachable))
      | Raise (site, exception_) ->
          siblings
            [ translate exception_ ]
            (fun values -> Checked (Apply (raised, Text site.tag :: values)))
      | Try (body, cases) -> (
          match translate body with
          | Pure body -> Pure body
          | Checked body ->
              named "r" body (fun result ->
                  branches
                    (choose (Item (result, 3)) cases ~otherwise:(`Give result))
                    (Checked result)
                    (fun handled result ->
                      If (is_raised result, handled, result))))
      | Construct { type_name; name; arguments } ->
          siblings (List.map translate arguments) (fun values ->
              Pure (Sequence (Text (Encoding.tag ~type_name name) :: values)))
      | List exprs ->
          siblings (List.map translate exprs) (fun values ->
              Pure (Sequence values))
      | Append (a, b) -> infix "\\o" a b (fun result -> Pure result)
      | Indices count ->
          let index = reserve "i" in
          siblings
            [ translate count ]
            (fun values ->
              Pure
                (Function
                   {
                     index;
                     domain = Infix ("..", Integer 1, List.hd values);
                     body = Infix ("-", Name index, Integer 1);
                   }))
      | Length list ->
          siblings
            [ translate list ]
            (fun values -> Pure (Apply ("Len", values)))
      | Fold { list; initial; accumulator; item; step } ->
          siblings
            [ translate list; translate initial ]
            (fun values ->
              let initial = List.nth values 1 in
              named "l" (List.hd values) (fun list ->
                  let name = reserve "fold" and index = reserve "i" in
                  let earlier =
                    At (Name name, Infix ("-", Name index, Integer 1))
                  in
                  let iterate start next =
                    Iterate
                      {
                        name;
                        index;
                        last = Apply ("Len", [ list ]);
                        body =
                          If (Infix ("=", Name index, Integer 0), start, next);
                      }
                  in
                  let inside reached code =
                    Let
                      ( [
                          (binder accumulator, reached);
                          (binder item, At (list, Name index));
                        ],
                        code )
                  in
                  match translate step with
                  | Pure code -> Pure (iterate initial (inside earlier code))
                  | Checked code ->
                      let result = reserve "r" in
                      Checked
                        (iterate
                           (Apply (ok, [ initial ]))
                           (Let
                              ( [ (result, earlier) ],
                                If
                                  ( succeeded (Name result),
                                    inside (Item (Name result, 2)) code,
                                    Name result ) )))))
      | Tuple exprs ->
          siblings (List.map translate exprs) (fun values ->
              Pure (Sequence values))
      | Record fields ->
          siblings
            (List.map (fun (_, value) -> translate value) fields)
            (fun values ->
              let name (field, _) = record_field expr field in
              Pure (Record (List.combine (List.map name fields) values)))
      | Update (base, updates) ->
          siblings
            (translate base
            :: List.map (fun (_, value) -> translate value) updates)
            (fun values ->
              let name (field, _) = record_field expr field in
              named "m" (List.hd values) (fun base ->
                  Pure
                    (Except
                       ( base,
                         List.combine (List.map name updates) (List.tl values)
                       ))))
      | Field (record, name) ->
          siblings
            [ translate record ]
            (fun values ->
              Pure (Member (List.hd values, record_field record name)))
      | Add (site, a, b) -> arithmetic "+" site a b
      | Subtract (site, a, b) -> arithmetic "-" site a b
      | Multiply (site, a, b) ->
          operands a b (fun a b ->
              Checked
                (If
                   ( helper fits a b,
                     Apply (ok, [ Infix ("*", a, b) ]),
                     Apply (failed, [ Text site.tag ]) )))
      | Divide (division, a, b) ->
          let name =
            match division with Quotient -> quotient | Remainder -> remainder
          in
          operands a b (fun a b -> Pure (helper name a b))
      | Negate operand ->
          siblings
            [ translate operand ]
            (fun values -> Pure (Prefix ("-", List.hd values)))
      | Spell (spelling, operand) ->
          let table =
            match List.assoc_opt spelling !spellings with
            | Some table -> table
            | None ->
                let table = reserve "Spell" in
                spellings := (spelling, table) :: !spellings;
                table
          in
          siblings
            [ translate operand ]
            (fun values -> Pure (At (Name table, List.hd values)))
      | Compare (comparison, a, b) ->
          let operator =
            match comparison with
            | Less -> "<"
            | Less_equal -> "<="
            | Greater -> ">"
            | Greater_equal -> ">="
            | Equal -> "="
            | Different -> "#"
          in
          siblings
            [ translate a; translate b ]
            (fun values ->
              let place value =
                match (comparison, a.ty) with
                | (Less | Less_equal | Greater | Greater_equal), String ->
                    ordering := `Used;
                    At (Name rank, value)
                | _ -> value
              in
              Pure
                (Infix
                   (operator, place (List.hd values), place (List.nth values 1))))
      | Not operand ->
          siblings
            [ translate operand ]
            (fun values -> Pure (Prefix ("~", List.hd values)))
      | And (a, b) ->
          siblings
            [ translate a ]
            (fun values ->
              branches (translate b) (Pure (Truth false)) (fun yes no ->
                  If (List.hd values, yes, no)))
      | Or (a, b) ->
          siblings
            [ translate a ]
            (fun values ->
              branches (Pure (Truth true)) (translate b) (fun yes no ->
                  If (List.hd values, yes, no)))
      | Call (id, arguments) ->
          let operator = Hashtbl.find operators id in
          let depth =
            if operator.cycle = cycle then Infix ("+", Name depth, Integer 1)
            else Integer 0
          in
          siblings (List.map translate arguments) (fun values ->
              let call = reach operator ~depth values in
              match operator.totality with
              | Total -> Pure call
              | Partial -> Checked call)
      | Fail site -> Checked (Apply (failed, [ Text site.tag ]))
    and infix operator a b body =
      siblings
        [ translate a; translate b ]
        (fun values ->
          body (Infix (operator, List.hd values, List.nth values 1)))
    and operands a b body =
      siblings
        [ translate a; translate b ]
        (fun values ->
          named "a" (List.hd values) (fun a ->
              named "b" (List.nth values 1) (body a)))
    and helper name a b =
      helpers := name :: !helpers;
      Apply (name, [ a; b ])
    and arithmetic operator (site : Site.t) a b =
      infix operator a b (fun result ->
          named "n" result (fun n ->
              Checked
                (If
                   ( Apply (ranged, [ n ]),
                     Apply (ok, [ n ]),
                     Apply (failed, [ Text site.tag ]) ))))
    in
    translate
  in
  let define ppf name parameters body =
    Format.fprintf ppf "@[<v 2>%s ==@ %a@]@.@."
      (match parameters with
      | [] -> name
      | parameters -> name ^ "(" ^ String.concat ", " parameters ^ ")")
      print body
  in
  let buffer = Buffer.create 4096 in
  let ppf = Format.formatter_of_buffer buffer in
  Format.pp_set_geometry ppf ~max_indent:90 ~margin:110;
  let circular =
    List.filter
      (fun (func : Model.func) -> Option.is_some func.cycle)
      model.functions
  in
  List.iter
    (fun (func : Model.func) ->
      let operator_name = reserve ("Fn_" ^ func.id) in
      let places =
        "_" :: List.map (fun _ -> "_") func.params |> String.concat ", "
      in
      Format.fprintf ppf "RECURSIVE %s(%s)@.@." operator_name places;
      Hashtbl.replace operators func.id
        { operator_name; totality = Partial; cycle = func.cycle })
    circular;
  List.iter
    (fun (func : Model.func) ->
      let code = translate_in func.cycle func.body in
      let parameters =
        List.map binder
          (func.params
          @ List.map (fun (c : Model.choice) -> c.binder) func.choices)
      in
      match func.cycle with
      | Some site ->
          define ppf (Hashtbl.find operators func.id).operator_name
            (depth :: parameters)
            (If
               ( Infix (">", Name depth, Integer Model.deepest),
                 Apply (failed, [ Text site.tag ]),
                 as_checked code ))
      | None ->
          let operator_name = reserve ("Fn_" ^ func.id) in
          let code, totality =
            match code with
            | Pure code -> (code, Total)
            | Checked code -> (code, Partial)
          in
          Hashtbl.replace operators func.id
            { operator_name; totality; cycle = None };
          define ppf operator_name parameters code)
    model.functions;
  let totality func = (Hashtbl.find operators func).totality in
  let call func arguments =
    reach (Hashtbl.find operators func) ~depth:(Integer 0) arguments
  in
  let entry_points =
    model.init :: List.map (fun (a : Model.action) -> a.func) model.actions
  in
  let fault_variable =
    if List.exists (fun func -> totality func = Partial) entry_points then
      Tracked
    else Absent
  in
  let assign name value = Infix ("=", Name name, value) in
  let fault_is name value =
    match fault_variable with
    | Tracked -> fun rest -> conjunction rest (assign name value)
    | Absent -> Fun.id
  in
  let outcome func arguments ~state ~fault ~otherwise =
    match totality func with
    | Total ->
        fault_is fault (Text no_fault) (assign state (call func arguments))
    | Partial ->
        let r = reserve "r" in
        let result = Name r in
        Let
          ( [ (r, call func arguments) ],
            If
              ( succeeded result,
                fault_is fault (Text no_fault) (assign state (Item (result, 2))),
                fault_is fault (Item (result, 2)) (assign state otherwise) ) )
  in
  define ppf init []
    (outcome model.init [] ~state ~fault ~otherwise:(Text "no_state"));
  let running body =
    match fault_variable with
    | Tracked -> conjunction (assign fault (Text no_fault)) body
    | Absent -> body
  in
  let actions =
    List.map
      (fun (action : Model.action) ->
        let operator = reserve ("Act_" ^ action.name) in
        let parameters =
          List.map
            (fun (p : Model.parameter) -> reserve ("p_" ^ p.name))
            action.parameters
          @ List.map (fun _ -> reserve "p_either") (Model.choices model action)
        in
        define ppf operator parameters
          (running
             (outcome action.func
                (Name state :: List.map (fun name -> Name name) parameters)
                ~state:(state ^ "'") ~fault:(fault ^ "'")
                ~otherwise:(Name state)));
        (operator, action))
      model.actions
  in
  let step (operator, (action : Model.action)) =
    let bounds =
      List.map
        (fun (p : Model.parameter) ->
          (reserve ("p_" ^ p.name), Set (List.map Encoding.value p.domain)))
        action.parameters
      @ List.map
          (fun _ -> (reserve "p_either", Set [ Truth false; Truth true ]))
          (Model.choices model action)
    in
    match bounds with
    | [] -> Name operator
    | bounds ->
        Exists
          ( bounds,
            Apply (operator, List.map (fun (name, _) -> Name name) bounds) )
  in
  let steps =
    List.map (fun ((_, action) as named) -> (action, step named)) actions
  in
  (match List.map snd steps with
  | [] -> define ppf next [] (Truth false)
  | first :: rest ->
      define ppf next []
        (List.fold_left (fun all step -> Infix ("\\/", all, step)) first rest));
  let guarded body =
    match fault_variable with
    | Tracked -> If (assign fault (Text no_fault), body, Truth true)
    | Absent -> body
  in
  let asked =
    match Model.temporal model.properties with
    | [] -> `Plainly
    | _ :: _ -> `Temporally
  in
  (match asked with
  | `Plainly -> ()
  | `Temporally ->
      let unless_same =
        match fault_variable with
        | Tracked -> Sequence [ Name state; Name fault ]
        | Absent -> Name state
      in
      define ppf specification []
        (all_of
           (Name init
           :: Always { action = Name next; unless_same }
           :: List.filter_map
                (fun ((action : Model.action), step) ->
                  Option.map
                    (fun strength ->
                      Fair { strength; action = step; unless_same })
                    action.fairness)
                steps)));
  let property_checks (property : Model.property) =
    let result =
      call property.func
        (match property.scope with
        | Every_step -> [ Name state; Name (state ^ "'") ]
        | Every_state | Eventually | Leads_to -> [ Name state ])
    in
    let always =
      match property.scope with
      | Every_step -> fun action -> Always { action; unless_same = Name state }
      | Every_state | Eventually | Leads_to -> guarded
    in
    let answered read =
      always
        (match totality property.func with
        | Total -> read result
        | Partial ->
            let r = reserve "r" in
            Let
              ( [ (r, result) ],
                If (succeeded (Name r), read (Item (Name r, 2)), Truth true) ))
    in
    let prefix, formula =
      match property.scope with
      | Every_state -> ("Inv_", answered Fun.id)
      | Every_step -> ("Step_", answered Fun.id)
      | Eventually -> ("Eventually_", Prefix ("<>", answered Fun.id))
      | Leads_to ->
          let no_cause = answered (fun both -> Prefix ("~", Item (both, 1))) in
          ( "LeadsTo_",
            Infix
              ( "~>",
                Prefix ("~", no_cause),
                answered (fun both -> Item (both, 2)) ) )
    in
    let holds = reserve (prefix ^ property.name) in
    define ppf holds [] formula;
    match totality property.func with
    | Total -> [ (holds, Holds property) ]
    | Partial ->
        let evaluates = reserve ("Def_" ^ property.name) in
        define ppf evaluates [] (always (succeeded result));
        [ (holds, Holds property); (evaluates, Evaluates property) ]
  in
  let checks = List.concat_map property_checks model.properties in
  let checks =
    match fault_variable with
    | Absent -> checks
    | Tracked ->
        let name = reserve "NoFault" in
        define ppf name [] (assign fault (Text no_fault));
        checks @ [ (name, No_fault) ]
  in
  Format.pp_print_flush ppf ();
  let header = Buffer.create 1024 in
  let ppf = Format.formatter_of_buffer header in
  Format.fprintf ppf
    "---- MODULE Model ----@.EXTENDS Integers, Sequences@.VARIABLES %s@.@."
    (match fault_variable with
    | Tracked -> state ^ ", " ^ fault
    | Absent -> state);
  let a = Name "a" and b = Name "b" and v = Name "v" in
  define ppf ok [ "v" ] (Sequence [ Text "ok"; v ]);
  define ppf failed [ "v" ] (Sequence [ Text "fault"; v ]);
  define ppf raised [ "a"; "v" ] (Sequence [ Text "raise"; a; v ]);
  define ppf ranged [ "v" ]
    (conjunction
       (Infix (">=", v, Integer Safe_int.minimum))
       (Infix ("<=", v, Integer Safe_int.maximum)));
  let zero = Integer 0 in
  let opposite value = Prefix ("-", value) in
  let size value = If (Infix (">=", value, zero), value, opposite value) in
  List.iter
    (fun (name, body) ->
      if List.mem name !helpers then define ppf name [ "a"; "b" ] body)
    [
      ( fits,
        If
          ( Infix ("=", a, zero),
            Truth true,
            Infix
              ("<=", size b, Infix ("\\div", Integer Safe_int.maximum, size a))
          ) );
      ( quotient,
        let whole = Infix ("\\div", size a, size b) in
        If
          ( Infix ("=", Infix (">=", a, zero), Infix (">", b, zero)),
            whole,
            opposite whole ) );
      ( remainder,
        let rest = Infix ("%", size a, size b) in
        If (Infix (">=", a, zero), rest, opposite rest) );
    ];
  define ppf range_faults []
    (Set
       (List.filter_map
          (fun (site : Site.t) ->
            match site.kind with
            | Range | Items | Depth -> Some (Text site.tag)
            | Assertion | Raise -> None)
          model.sites));
  let texts =
    let given =
      List.concat_map
        (fun (action : Model.action) ->
          List.concat_map
            (fun (p : Model.parameter) ->
              List.concat_map Value.strings p.domain)
            action.parameters)
        model.actions
    in
    let rec closed texts =
      let spelled =
        List.concat_map
          (fun (spelling, _) -> List.map (Expr.spell spelling) texts)
          !spellings
      in
      let wider = List.sort_uniq String.compare (spelled @ texts) in
      if List.compare_lengths wider texts = 0 then texts else closed wider
    in
    closed (List.sort_uniq String.compare (given @ !ranked))
  in
  let tabulate name image ~otherwise =
    let text value = Encoding.value (String value) in
    define ppf name []
      (Function
         {
           index = "v";
           domain = Set (List.map text texts);
           body =
             List.fold_right
               (fun (place, value) rest ->
                 If (Infix ("=", v, text value), image place value, rest))
               (List.mapi (fun place value -> (place, value)) texts)
               otherwise;
         })
  in
  (match !ordering with
  | `Unused -> ()
  | `Used -> tabulate rank (fun place _ -> Integer place) ~otherwise:(Integer 0));
  List.iter
    (fun (spelling, table) ->
      tabulate table
        (fun _ value -> Encoding.value (String (Expr.spell spelling value)))
        ~otherwise:v)
    !spellings;
  let is_range x = Infix ("\\in", Item (x, 2), Name range_faults) in
  define ppf merge [ "a"; "b" ]
    (If
       ( succeeded a,
         b,
         If
           ( succeeded b,
             a,
             If
               ( conjunction (is_range a) (is_range b),
                 a,
                 If
                   ( all_of
                       [
                         is_raised a;
                         is_raised b;
                         Infix ("=", Item (a, 3), Item (b, 3));
                       ],
                     a,
                     Apply (failed, [ Text Fault.unordered_tag ]) ) ) ) ));
  Format.pp_print_flush ppf ();
  let cfg =
    String.concat ""
      ((match asked with
         | `Plainly -> [ "INIT "; init; "\nNEXT "; next; "\n" ]
         | `Temporally -> [ "SPECIFICATION "; specification; "\n" ])
      @ List.map
          (fun (name, check) ->
            match check with
            | Holds { scope = Every_step | Eventually | Leads_to; _ }
            | Evaluates { scope = Every_step; _ } ->
                "PROPERTY " ^ name ^ "\n"
            | Holds { scope = Every_state; _ }
            | Evaluates { scope = Every_state | Eventually | Leads_to; _ }
            | No_fault ->
                "INVARIANT " ^ name ^ "\n")
          checks
      @ [ "CHECK_DEADLOCK FALSE\n" ])
  in
  let map =
    let text value = `String value in
    let shown = Hashtbl.create 16 in
    let rec type_map (ty : Ty.t) : Yojson.Safe.t =
      match ty with
      | (Sum _ | Record _) when List.mem Ty.Recursion (Ty.sources ty) ->
          let key = Ty.key ty in
          if Hashtbl.mem shown key then
            `Assoc
              [ ("kind", text "reference"); ("name", text (Ty.to_string ty)) ]
          else (
            Hashtbl.replace shown key ();
            describe ty)
      | _ -> describe ty
    and describe ty =
      let named kind name details =
        `Assoc ([ ("kind", text kind); ("name", text name) ] @ details)
      in
      let tagged type_name cases =
        named "variant" type_name
          [
            ( "constructors",
              `Assoc
                (List.map
                   (fun ({ case_name = name; payload } : Ty.case) ->
                     ( Encoding.tag ~type_name name,
                       `Assoc
                         [
                           ("name", text name);
                           ("payload", `List (List.map type_map payload));
                         ] ))
                   cases) );
          ]
      in
      match ty with
      | Sum { sum_name; cases = (lazy (first, rest)); _ } ->
          tagged sum_name (first :: rest)
      | Row (first, rest) -> tagged Ty.row_name (first :: rest)
      | Option ty -> tagged Ty.option_name (Ty.option_cases ty)
      | Result { ok; error } ->
          tagged Ty.result_name (Ty.result_cases ~ok ~error)
      | List ty -> `Assoc [ ("kind", text "list"); ("items", type_map ty) ]
      | Collection ({ collection_name; holds; _ } as collection) ->
          named
            (match holds with Elements -> "set" | Bindings _ -> "map")
            collection_name
            [ ("items", type_map (Ty.item collection)) ]
      | Opaque { opaque_name; _ } ->
          `Assoc [ ("kind", text "opaque"); ("name", text opaque_name) ]
      | Unit | Bool | Int | String | Float | Exception ->
          `Assoc [ ("kind", text (Ty.to_string ty)) ]
      | Tuple types ->
          `Assoc
            [
              ("kind", text "tuple");
              ("components", `List (List.map type_map types));
            ]
      | Variant { variant_name = type_name; constructors = first, rest; _ } ->
          named "variant" type_name
            [
              ( "constructors",
                `Assoc
                  (List.map
                     (fun name -> (Encoding.tag ~type_name name, text name))
                     (first :: rest)) );
            ]
      | Record ({ record_name; fields = (lazy fields); _ } as record) ->
          named "record" record_name
            [
              ( "fields",
                `Assoc
                  (List.map
                     (fun (name, ty) ->
                       ( field_name record name,
                         `Assoc [ ("name", text name); ("type", type_map ty) ]
                       ))
                     fields) );
            ]
    in
    let action (operator, (action : Model.action)) =
      ( operator,
        `Assoc
          [
            ("name", text action.name);
            ("function", text action.func);
            ("source", Span.to_json action.span);
            ( "parameters",
              `List
                (List.map
                   (fun (p : Model.parameter) ->
                     `Assoc
                       [
                         ("name", text p.name);
                         ("type", type_map p.ty);
                         ("values", `List (List.map Value.to_json p.domain));
                       ])
                   action.parameters) );
            ( "fairness",
              Option.fold ~none:`Null
                ~some:(fun (strength : Model.fairness) ->
                  text
                    (match strength with Weak -> "weak" | Strong -> "strong"))
                action.fairness );
            ( "choices",
              `List
                (List.map
                   (fun (c : Model.choice) ->
                     `Assoc
                       [
                         ("expression", text c.text);
                         ("source", Span.to_json c.span);
                       ])
                   (Model.choices model action)) );
          ] )
    in
    let check (operator, check) =
      let of_property suffix (p : Model.property) =
        `Assoc
          [
            ("kind", text (Model.scope_name p.scope ^ suffix));
            ("name", text p.name);
            ("source", Span.to_json p.span);
          ]
      in
      ( operator,
        match check with
        | Holds p -> of_property "" p
        | Evaluates p -> of_property "_evaluates" p
        | No_fault -> `Assoc [ ("kind", text "no_fault") ] )
    in
    let site (site : Site.t) =
      ( site.tag,
        `Assoc
          [
            ( "kind",
              text
                (match site.kind with
                | Assertion -> "assertion"
                | Raise -> "exception"
                | Range -> "range"
                | Items -> "items"
                | Depth -> "depth") );
            ("function", text site.owner);
            ("source", Span.to_json site.span);
          ] )
    in
    let func (f : Model.func) =
      ( (Hashtbl.find operators f.id).operator_name,
        `Assoc [ ("name", text f.id); ("source", Span.to_json f.span) ] )
    in
    `Assoc
      [
        ("generator", text "ocaml-tla");
        ("schema_version", `Int 1);
        ("root", text model.root);
        ( "variables",
          `Assoc
            (( state,
               `Assoc [ ("role", text "state"); ("type", type_map model.state) ]
             )
            ::
            (match fault_variable with
            | Tracked -> [ (fault, `Assoc [ ("role", text "fault") ]) ]
            | Absent -> [])) );
        ( "init",
          `Assoc
            [
              ("function", text model.init);
              ("source", Span.to_json model.init_span);
            ] );
        ("functions", `Assoc (List.map func model.functions));
        ("actions", `Assoc (List.map action actions));
        ("properties", `Assoc (List.map check checks));
        ("errors", `Assoc (List.map site model.sites));
      ]
  in
  {
    model;
    tla = Buffer.contents header ^ Buffer.contents buffer ^ "====\n";
    cfg;
    map;
    actions;
    checks;
    fault_variable;
  }
