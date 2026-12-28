open Ocaml_tla_core

exception Rejected of Diagnostic.t

let relative path =
  let base = Sys.getcwd () ^ "/" in
  if String.starts_with ~prefix:base path then
    String.sub path (String.length base)
      (String.length path - String.length base)
  else path

let span (location : Location.t) : Span.t =
  let column (position : Lexing.position) =
    position.pos_cnum - position.pos_bol
  in
  {
    file = relative location.loc_start.pos_fname;
    start_line = location.loc_start.pos_lnum;
    start_column = column location.loc_start;
    end_line = location.loc_end.pos_lnum;
    end_column = column location.loc_end;
  }

let fail ?location ?call_chain code message =
  raise
    (Rejected
       (Diagnostic.error ?span:(Option.map span location) ?call_chain code
          message))
