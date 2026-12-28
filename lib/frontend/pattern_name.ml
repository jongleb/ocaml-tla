let rec of_pattern : type k. k Typedtree.general_pattern -> Ident.t option =
 fun pattern ->
  match pattern.pat_desc with
  | Tpat_var (id, _, _) -> Some id
  | Tpat_alias _ as pat_desc ->
      Option.bind
        (Compat.alias_pattern { pattern with pat_desc })
        (fun ((inner : Typedtree.pattern), id) ->
          match inner.pat_desc with Tpat_any -> Some id | _ -> None)
  | Tpat_value value -> of_pattern (value :> Typedtree.pattern)
  | _ -> None
