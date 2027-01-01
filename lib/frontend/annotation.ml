open Ocaml_tla_core

type literal = Number of int | Text of string
type role = Automatic | Action | Property of Model.scope | Init | Ignored

type domain = {
  parameter : string;
  values : Value.t list;
  location : Location.t option;
}

type fairness = { strength : Model.fairness; marked_at : Location.t }

type binding = {
  role : role;
  domains : domain list;
  fairness : fairness option;
}

type mark = Marked | Unmarked
type opaque = { type_name : string; declared_at : Location.t }
type startup = Proven | Trusted

let ours attributes =
  List.filter
    (fun (attribute : Parsetree.attribute) ->
      String.starts_with ~prefix:"tla." attribute.attr_name.txt)
    attributes

let require_empty (attribute : Parsetree.attribute) =
  match attribute.attr_payload with
  | PStr [] -> ()
  | PStr _ | PSig _ | PTyp _ | PPat _ ->
      Reject.fail ~location:attribute.attr_loc "malformed_attribute"
        (Printf.sprintf "[@%s] takes no payload" attribute.attr_name.txt)

let unsupported (attribute : Parsetree.attribute) expected =
  Reject.fail ~location:attribute.attr_loc "unsupported_attribute"
    (Printf.sprintf "[@%s] is not supported here; expected %s"
       attribute.attr_name.txt expected)

let checked_values ?location subject literals =
  if literals = [] then
    Reject.fail ?location "empty_domain"
      (Printf.sprintf "the domain of %s is empty" subject);
  let checked = function
    | Text text -> Value.String text
    | Number n -> (
        match Safe_int.of_int n with
        | Some n -> Value.Int n
        | None ->
            Reject.fail ?location "literal_out_of_range"
              (Printf.sprintf "%d in the domain of %s is outside %d..%d" n
                 subject Safe_int.minimum Safe_int.maximum))
  in
  List.rev
    (List.fold_left
       (fun kept value -> if List.mem value kept then kept else value :: kept)
       []
       (List.map checked literals))

let binding attributes =
  let domain (attribute : Parsetree.attribute) =
    let location = attribute.attr_loc in
    let malformed () =
      Reject.fail ~location "malformed_attribute"
        "expected [@@tla.domain (\"parameter\", [1; 2; 3])] with integer or \
         string literals"
    in
    let literal (expression : Parsetree.expression) =
      match expression.pexp_desc with
      | Pexp_constant { pconst_desc = Pconst_integer (digits, None); _ } -> (
          match int_of_string_opt digits with
          | Some n -> Number n
          | None -> malformed ())
      | Pexp_constant { pconst_desc = Pconst_string (text, _, _); _ } ->
          Text text
      | _ -> malformed ()
    in
    let rec elements (expression : Parsetree.expression) =
      match expression.pexp_desc with
      | Pexp_construct ({ txt = Lident "[]"; _ }, None) -> []
      | Pexp_construct ({ txt = Lident "::"; _ }, Some cell) -> (
          match Compat.tuple_syntax cell with
          | Some (Unlabeled [ head; tail ]) -> literal head :: elements tail
          | Some _ | None -> malformed ())
      | _ -> malformed ()
    in
    let pair (tuple : Parsetree.expression list) =
      match tuple with
      | [
       {
         pexp_desc =
           Pexp_constant { pconst_desc = Pconst_string (parameter, _, _); _ };
         _;
       };
       values;
      ] ->
          {
            parameter;
            values = checked_values ~location parameter (elements values);
            location = Some location;
          }
      | _ -> malformed ()
    in
    match attribute.attr_payload with
    | PStr [ { pstr_desc = Pstr_eval (expression, []); _ } ] -> (
        match Compat.tuple_syntax expression with
        | Some (Unlabeled parts) -> pair parts
        | Some (Labeled _) | None -> malformed ())
    | PStr _ | PSig _ | PTyp _ | PPat _ -> malformed ()
  in
  let assign current role (attribute : Parsetree.attribute) =
    require_empty attribute;
    match current.role with
    | Automatic -> { current with role }
    | Action | Property _ | Init | Ignored ->
        Reject.fail ~location:attribute.attr_loc "conflicting_attributes"
          (Printf.sprintf "[@%s] conflicts with an earlier role"
             attribute.attr_name.txt)
  in
  let assume current strength (attribute : Parsetree.attribute) =
    require_empty attribute;
    if Option.is_some current.fairness then
      Reject.fail ~location:attribute.attr_loc "conflicting_attributes"
        (Printf.sprintf "[@%s] conflicts with an earlier fairness"
           attribute.attr_name.txt);
    {
      current with
      fairness = Some { strength; marked_at = attribute.attr_loc };
    }
  in
  let add current (attribute : Parsetree.attribute) =
    match attribute.attr_name.txt with
    | "tla.action" -> assign current Action attribute
    | "tla.invariant" -> assign current (Property Every_state) attribute
    | "tla.step" -> assign current (Property Every_step) attribute
    | "tla.eventually" -> assign current (Property Eventually) attribute
    | "tla.leads_to" -> assign current (Property Leads_to) attribute
    | "tla.fair" -> assume current Model.Weak attribute
    | "tla.strongly_fair" -> assume current Model.Strong attribute
    | "tla.init" -> assign current Init attribute
    | "tla.ignore" -> assign current Ignored attribute
    | "tla.domain" ->
        let domain = domain attribute in
        if
          List.exists
            (fun other -> String.equal other.parameter domain.parameter)
            current.domains
        then
          Reject.fail ~location:attribute.attr_loc "conflicting_attributes"
            (Printf.sprintf "%s already has a domain" domain.parameter);
        { current with domains = current.domains @ [ domain ] }
    | _ ->
        unsupported attribute
          "tla.action, tla.invariant, tla.step, tla.eventually, tla.leads_to, \
           tla.fair, tla.strongly_fair, tla.init, tla.ignore or tla.domain"
  in
  let result =
    List.fold_left add
      { role = Automatic; domains = []; fairness = None }
      (ours attributes)
  in
  match (result.role, result.domains, result.fairness) with
  | (Property _ | Init | Ignored), { parameter; location; _ } :: _, _ ->
      Reject.fail ?location "conflicting_attributes"
        (Printf.sprintf "the domain of %s has no effect: this is not an action"
           parameter)
  | (Property _ | Init | Ignored), [], Some { marked_at; _ } ->
      Reject.fail ~location:marked_at "conflicting_attributes"
        "fairness has no effect: this is not an action"
  | (Automatic | Action | Property _ | Init | Ignored), _, _ -> result

let single expected attributes =
  match ours attributes with
  | [] -> Unmarked
  | [ attribute ] when String.equal attribute.attr_name.txt expected ->
      require_empty attribute;
      Marked
  | attributes ->
      let offending =
        match
          List.filter
            (fun (attribute : Parsetree.attribute) ->
              not (String.equal attribute.attr_name.txt expected))
            attributes
        with
        | attribute :: _ -> attribute
        | [] -> List.nth attributes 1
      in
      unsupported offending ("a single " ^ expected)

let opaque (item : Typedtree.structure_item) =
  match item.str_desc with
  | Tstr_attribute
      { attr_name = { txt = "tla.opaque"; _ }; attr_payload; attr_loc } -> (
      match attr_payload with
      | PTyp { ptyp_desc = Ptyp_constr ({ txt; _ }, []); _ } ->
          Some
            {
              type_name = String.concat "." (Longident.flatten txt);
              declared_at = attr_loc;
            }
      | PTyp _ | PStr _ | PSig _ | PPat _ ->
          Reject.fail ~location:attr_loc "malformed_attribute"
            "expected [@@@tla.opaque: Module.type]")
  | _ -> None

let opaques (unit : Compiled_unit.t) =
  List.filter_map opaque unit.structure.str_items

let trust (item : Typedtree.structure_item) =
  match item.str_desc with
  | Tstr_attribute
      ({ attr_name = { txt = "tla.trust_startup"; _ }; _ } as attribute) ->
      require_empty attribute;
      Some attribute.attr_loc
  | _ -> None

let startup (unit : Compiled_unit.t) =
  Option.fold ~none:Proven
    ~some:(fun _ -> Trusted)
    (List.find_map trust unit.structure.str_items)

type decision = Decided | Either of { items : int }

let either (expression : Typedtree.expression) =
  let attributes =
    List.concat
      (expression.exp_attributes
      :: List.map (fun (_, _, attributes) -> attributes) expression.exp_extra)
  in
  match
    List.partition
      (fun (attribute : Parsetree.attribute) ->
        String.equal attribute.attr_name.txt "tla.either")
      (ours attributes)
  with
  | [], _ -> Decided
  | _, other :: _ | _ :: other :: _, [] ->
      unsupported other "a single tla.either"
  | [ { attr_payload; attr_loc; _ } ], [] -> (
      let malformed () =
        Reject.fail ~location:attr_loc "malformed_attribute"
          "expected [@tla.either], or [@tla.either 6] for lists of up to 6 \
           items; the limit is 10"
      in
      match attr_payload with
      | PStr [] -> Either { items = 4 }
      | PStr
          [
            {
              pstr_desc =
                Pstr_eval
                  ( {
                      pexp_desc =
                        Pexp_constant
                          { pconst_desc = Pconst_integer (digits, None); _ };
                      _;
                    },
                    [] );
              _;
            };
          ] -> (
          match int_of_string_opt digits with
          | Some items when items >= 1 && items <= 10 -> Either { items }
          | Some _ | None -> malformed ())
      | PStr _ | PSig _ | PTyp _ | PPat _ -> malformed ())

let state attributes = single "tla.state" attributes
let model attributes = single "tla.model" attributes

let reject_misplaced (unit : Compiled_unit.t) =
  let accepted = Hashtbl.create 16 in
  let accept check attributes =
    ignore (check attributes);
    List.iter
      (fun (attribute : Parsetree.attribute) ->
        Hashtbl.replace accepted attribute.attr_loc ())
      (ours attributes)
  in
  let rec visit_item (item : Typedtree.structure_item) =
    match item.str_desc with
    | Tstr_value (_, bindings) ->
        List.iter
          (fun (value : Typedtree.value_binding) ->
            if Pattern_name.of_pattern value.vb_pat <> None then
              accept binding value.vb_attributes)
          bindings
    | Tstr_type (_, declarations) ->
        List.iter
          (fun (declaration : Typedtree.type_declaration) ->
            accept state declaration.typ_attributes)
          declarations
    | Tstr_module declaration -> visit_module declaration
    | Tstr_recmodule declarations -> List.iter visit_module declarations
    | Tstr_include { incl_mod; _ } -> visit_expression incl_mod
    | _ -> ()
  and visit_module (declaration : Typedtree.module_binding) =
    accept model declaration.mb_attributes;
    visit_expression declaration.mb_expr
  and visit_expression (expression : Typedtree.module_expr) =
    match expression.mod_desc with
    | Tmod_structure structure -> List.iter visit_item structure.str_items
    | Tmod_constraint (inner, _, _, _) -> visit_expression inner
    | Tmod_ident _ | Tmod_functor _ | Tmod_apply _ | Tmod_apply_unit _
    | Tmod_unpack _ ->
        ()
  in
  List.iter
    (fun item ->
      Option.iter
        (fun { declared_at; _ } -> Hashtbl.replace accepted declared_at ())
        (opaque item);
      Option.iter
        (fun location -> Hashtbl.replace accepted location ())
        (trust item);
      visit_item item)
    unit.structure.str_items;
  let choices =
    {
      Tast_iterator.default_iterator with
      expr =
        (fun self source ->
          (match (either source, Types.get_desc source.exp_type) with
          | Decided, _ -> ()
          | Either _, Tconstr (path, [], _) when Path.same path Predef.path_bool
            ->
              accept (fun _ -> ()) source.exp_attributes;
              List.iter
                (fun (_, _, attributes) -> accept (fun _ -> ()) attributes)
                source.exp_extra
          | Either _, _ ->
              Reject.fail ~location:source.exp_loc "unsupported_attribute"
                "[@tla.either] goes on a bool, after its parentheses: (a > b) \
                 [@tla.either]");
          Tast_iterator.default_iterator.expr self source);
    }
  in
  choices.structure choices unit.structure;
  let iterator place =
    {
      Tast_iterator.default_iterator with
      attributes =
        (fun _ attributes ->
          List.iter
            (fun (attribute : Parsetree.attribute) ->
              if not (Hashtbl.mem accepted attribute.attr_loc) then
                unsupported attribute place)
            (ours attributes));
      attribute = (fun self attribute -> self.attributes self [ attribute ]);
    }
  in
  let implementation =
    iterator
      "tla attributes on named structure-level let, type or module bindings"
  in
  implementation.structure implementation unit.structure;
  let interface = Filename.remove_extension unit.artifact ^ ".cmti" in
  if Sys.file_exists interface then
    match (Cmt_format.read_cmt interface).cmt_annots with
    | Interface signature ->
        let iterator =
          iterator "tla attributes in the .ml, not the interface"
        in
        iterator.signature iterator signature
    | _ -> ()
    | exception
        (Cmt_format.Error _ | Cmi_format.Error _ | End_of_file | Failure _) ->
        Reject.fail "incompatible_artifact"
          (Reject.relative interface ^ ": unreadable interface annotations")
