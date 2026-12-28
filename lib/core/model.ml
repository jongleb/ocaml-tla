type func = {
  id : string;
  params : Expr.binder list;
  body : Expr.t;
  span : Span.t;
}

type parameter = { name : string; ty : Ty.t; domain : Value.t list }

type action = {
  name : string;
  func : string;
  parameters : parameter list;
  span : Span.t;
}

type property = { name : string; func : string; span : Span.t }

type t = {
  root : string;
  state : Ty.t;
  init : string;
  init_span : Span.t;
  actions : action list;
  properties : property list;
  functions : func list;
  sites : Site.t list;
}

let arguments action =
  List.fold_right
    (fun { domain; _ } tails ->
      List.concat_map
        (fun value -> List.map (fun tail -> value :: tail) tails)
        domain)
    action.parameters [ [] ]
