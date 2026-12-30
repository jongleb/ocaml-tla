type t =
  | At of Site.t
  | Raised of { site : Site.t; exception_ : Value.t }
  | Unordered of Site.t * Site.t

let unordered_tag = "unordered"

let tag = function
  | At site | Raised { site; _ } -> site.tag
  | Unordered _ -> unordered_tag

let merge a b =
  match (a, b) with
  | At _, At _ -> a
  | Raised first, Raised second when first.exception_ = second.exception_ -> a
  | (Unordered _ as fault), _ | _, (Unordered _ as fault) -> fault
  | ( (At first | Raised { site = first; _ }),
      (At second | Raised { site = second; _ }) ) ->
      Unordered (first, second)
