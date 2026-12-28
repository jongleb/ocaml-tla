let rec of_pattern : type k. k Typedtree.general_pattern -> Ident.t option =
 fun pattern ->
  match pattern.pat_desc with
  | Tpat_var (id, _, _) | Tpat_alias ({ pat_desc = Tpat_any; _ }, id, _, _) ->
      Some id
  | Tpat_value value -> of_pattern (value :> Typedtree.pattern)
  | _ -> None
