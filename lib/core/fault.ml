type t = At of Site.t | Unordered of Site.t * Site.t

let unordered_tag = "unordered"
let tag = function At site -> site.tag | Unordered _ -> unordered_tag

let merge a b =
  match (a, b) with
  | ( At { kind = Range | Items | Depth; _ },
      At { kind = Range | Items | Depth; _ } ) ->
      a
  | (Unordered _ as fault), _ | _, (Unordered _ as fault) -> fault
  | At a, At b -> Unordered (a, b)
