(** The typed tree of OCaml 5.5. *)

type 'a tuple = Unlabeled of 'a list | Labeled of 'a list

let components = function Unlabeled parts | Labeled parts -> parts

let tuple parts =
  let values = List.map snd parts in
  if List.exists (fun (label, _) -> Option.is_some label) parts then
    Labeled values
  else Unlabeled values

let tuple_type expression =
  match Types.get_desc expression with
  | Ttuple parts -> Some (tuple parts)
  | _ -> None

let tuple_pattern (pattern : Typedtree.pattern) =
  match pattern.pat_desc with
  | Tpat_tuple parts -> Some (tuple parts)
  | _ -> None

let tuple_expression (expression : Typedtree.expression) =
  match expression.exp_desc with
  | Texp_tuple parts -> Some (tuple parts)
  | _ -> None

let tuple_syntax (expression : Parsetree.expression) =
  match expression.pexp_desc with
  | Pexp_tuple parts -> Some (tuple parts)
  | _ -> None

let alias_pattern (pattern : Typedtree.pattern) =
  match pattern.pat_desc with
  | Tpat_alias (inner, id, _, _, _) -> Some (inner, id)
  | _ -> None

let record_pattern (pattern : Typedtree.pattern) =
  match pattern.pat_desc with
  | Tpat_record (fields, _) ->
      Some
        (List.map
           (fun (_, (label : Data_types.label_description), inner) ->
             (label.lbl_name, inner))
           fields)
  | _ -> None

let record_expression (expression : Typedtree.expression) =
  match expression.exp_desc with
  | Texp_record { fields; extended_expression; _ } ->
      let written
          ( (label : Data_types.label_description),
            (definition : Typedtree.record_label_definition) ) =
        match definition with
        | Overridden (_, value) -> Some (label.lbl_name, value)
        | Kept _ -> None
      in
      Some (List.filter_map written (Array.to_list fields), extended_expression)
  | _ -> None

let field_expression (expression : Typedtree.expression) =
  match expression.exp_desc with
  | Texp_field (record, _, label) -> Some (record, label.lbl_name)
  | _ -> None

let application (expression : Typedtree.expression) =
  match expression.exp_desc with
  | Texp_apply (callee, arguments) ->
      let argument : Typedtree.apply_arg -> _ = function
        | Arg argument -> Some argument
        | Omitted () -> None
      in
      Some
        ( callee,
          List.map (fun (label, value) -> (label, argument value)) arguments )
  | _ -> None

let local_open (expression : Typedtree.expression) =
  match expression.exp_desc with
  | Texp_struct_item ({ str_desc = Tstr_open declaration; _ }, body) ->
      Some (declaration, body)
  | _ -> None

let file_digest path = Digest.BLAKE128.file path
let negative_count = `Counts_as_zero
