type t = {
  file : string;
  start_line : int;
  start_column : int;
  end_line : int;
  end_column : int;
}

let to_string t = Printf.sprintf "%s:%d:%d" t.file t.start_line t.start_column

let to_json t =
  `Assoc
    [
      ("file", `String t.file);
      ("start_line", `Int t.start_line);
      ("start_column", `Int t.start_column);
      ("end_line", `Int t.end_line);
      ("end_column", `Int t.end_column);
    ]
