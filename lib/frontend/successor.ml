type t =
  | Whole
  | Component of { position : int; holds : t }
  | Some_of of t
  | Ok_of of t

let rec find (state : State.t) result =
  let elsewhere parts =
    List.concat_map
      (Type_lowering.state_occurrences ~state:state.ty ~identity:state.identity)
      parts
  in
  match
    ( Type_lowering.compare_state ~state:state.ty ~identity:state.identity result,
      Type_lowering.carried result )
  with
  | Same, _ -> Some Whole
  | Other, Nothing -> None
  | Other, Maybe present ->
      Option.map (fun holds -> Some_of holds) (find state present)
  | Other, Either { ok; error } when elsewhere [ error ] = [] ->
      Option.map (fun holds -> Ok_of holds) (find state ok)
  | Other, Either _ -> None
  | Other, Product components -> (
      let holding position component =
        Option.map
          (fun holds -> (component, Component { position; holds }))
          (find state component)
      in
      match List.filter_map Fun.id (List.mapi holding components) with
      | [ (chosen, only) ]
        when elsewhere (List.filter (fun other -> other != chosen) components)
             = [] ->
          Some only
      | [] | _ :: _ -> None)
