type extent = Once of { items : int } | Item of int | Item_from_end of int

type choice = {
  binder : Expr.binder;
  text : string;
  extent : extent;
  span : Span.t;
}

type func = {
  id : string;
  params : Expr.binder list;
  choices : choice list;
  cycle : Site.t option;
  body : Expr.t;
  span : Span.t;
}

let deepest = 1000

type parameter = { name : string; ty : Ty.t; domain : Value.t list }
type fairness = Weak | Strong

type action = {
  name : string;
  func : string;
  parameters : parameter list;
  fairness : fairness option;
  span : Span.t;
}

type scope = Every_state | Every_step | Eventually | Leads_to
type property = { name : string; func : string; scope : scope; span : Span.t }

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

let scope_name = function
  | Every_state -> "invariant"
  | Every_step -> "step"
  | Eventually -> "eventually"
  | Leads_to -> "leads_to"

let temporal properties =
  List.filter
    (fun (property : property) ->
      match property.scope with
      | Every_state | Every_step -> false
      | Eventually | Leads_to -> true)
    properties

type input = { arguments : Value.t list; decisions : bool list }

let choices model (action : action) =
  (List.find (fun (f : func) -> String.equal f.id action.func) model.functions)
    .choices

let inputs model action =
  let every domains =
    List.fold_right
      (fun domain tails ->
        List.concat_map
          (fun value -> List.map (fun tail -> value :: tail) tails)
          domain)
      domains [ [] ]
  in
  let decided =
    every (List.map (fun _ -> [ false; true ]) (choices model action))
  in
  List.concat_map
    (fun arguments ->
      List.map (fun decisions -> { arguments; decisions }) decided)
    (every (List.map (fun (p : parameter) -> p.domain) action.parameters))

let values { arguments; decisions } =
  arguments @ List.map (fun decision -> Value.Bool decision) decisions
