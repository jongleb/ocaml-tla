open Ocaml_tla_core

type t =
  | Name of string
  | Integer of int
  | Text of string
  | Truth of bool
  | Let of (string * t) list * t
  | If of t * t * t
  | Infix of string * t * t
  | Prefix of string * t
  | Apply of string * t list
  | Sequence of t list
  | Record of (string * t) list
  | Except of t * (string * t) list
  | Member of t * string
  | Item of t * int
  | At of t * t
  | Iterate of { name : string; index : string; last : t; body : t }
  | Set of t list
  | Function of { index : string; domain : t; body : t }
  | Exists of (string * t) list * t
  | Always of { action : t; unless_same : t }
  | Fair of { strength : Model.fairness; action : t; unless_same : t }

let rec print ppf expression =
  let open Format in
  let comma ppf () = fprintf ppf ",@ " in
  let commas print ppf items = pp_print_list ~pp_sep:comma print ppf items in
  match expression with
  | Name name -> pp_print_string ppf name
  | Integer n when n < 0 -> fprintf ppf "(-%d)" (-n)
  | Integer n -> pp_print_int ppf n
  | Text text -> fprintf ppf "\"%s\"" text
  | Truth true -> pp_print_string ppf "TRUE"
  | Truth false -> pp_print_string ppf "FALSE"
  | Let (definitions, body) ->
      let definition ppf (name, value) =
        fprintf ppf "@[<hov 2>%s ==@ %a@]" name print value
      in
      fprintf ppf "@[<v>(LET @[<v>%a@]@ IN  %a)@]" (pp_print_list definition)
        definitions print body
  | If (condition, yes, no) ->
      fprintf ppf "@[<hv>(IF %a@ THEN %a@ ELSE %a)@]" print condition print yes
        print no
  | Infix (operator, a, b) ->
      fprintf ppf "@[<hov 1>(%a@ %s %a)@]" print a operator print b
  | Prefix (operator, a) -> fprintf ppf "(%s(%a))" operator print a
  | Apply (name, []) -> pp_print_string ppf name
  | Apply (name, arguments) ->
      fprintf ppf "@[<hov 2>%s(%a)@]" name (commas print) arguments
  | Sequence items -> fprintf ppf "@[<hov 2><<%a>>@]" (commas print) items
  | Record fields ->
      let field ppf (name, value) = fprintf ppf "%s |-> %a" name print value in
      fprintf ppf "@[<hov 1>[%a]@]" (commas field) fields
  | Except (base, updates) ->
      let update ppf (name, value) = fprintf ppf "!.%s = %a" name print value in
      fprintf ppf "@[<hov 1>[%a EXCEPT@ %a]@]" print base (commas update)
        updates
  | Member (record, name) -> fprintf ppf "%a.%s" print record name
  | Item (sequence, index) -> fprintf ppf "%a[%d]" print sequence index
  | At (sequence, index) -> fprintf ppf "%a[%a]" print sequence print index
  | Iterate { name; index; last; body } ->
      fprintf ppf "@[<v>(LET @[<hov 2>%s[%s \\in 0..%a] ==@ %a@]@ IN  %s[%a])@]"
        name index print last print body name print last
  | Set items -> fprintf ppf "@[<hov 1>{%a}@]" (commas print) items
  | Function { index; domain; body } ->
      fprintf ppf "@[<hov 1>[%s \\in %a |->@ %a]@]" index print domain print
        body
  | Exists (bounds, body) ->
      let bound ppf (name, set) = fprintf ppf "%s \\in %a" name print set in
      fprintf ppf "@[<hov 2>(\\E %a :@ %a)@]" (commas bound) bounds print body
  | Always { action; unless_same } ->
      fprintf ppf "@[<hov 2>[][%a]_%a@]" print action print unless_same
  | Fair { strength; action; unless_same } ->
      fprintf ppf "@[<hov 2>%s_%a(%a)@]"
        (match strength with Weak -> "WF" | Strong -> "SF")
        print unless_same print action
