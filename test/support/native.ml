type 's subject = {
  init : 's;
  actions : (string * ('s -> 's)) list;
  properties : (string * ('s -> bool)) list;
  steps : (string * ('s -> 's -> bool)) list;
  show : 's -> string;
}

type packed = Subject : string * 's subject -> packed

type ending =
  | Safe
  | Broken_property of { depth : int; names : string list }
  | Broken_assertion of { depth : int }

type exploration = {
  states : string list;
  edges : (string * string * string) list;
  ending : ending;
}

let explore subject =
  let seen = Hashtbl.create 64 in
  let queue = Queue.create () in
  let edges = ref [] and failures = ref [] in
  let visit depth state =
    if not (Hashtbl.mem seen state) then (
      Hashtbl.replace seen state ();
      Queue.add (depth, state) queue;
      match
        List.filter_map
          (fun (name, holds) -> if holds state then None else Some name)
          subject.properties
      with
      | [] -> ()
      | names ->
          failures := (depth, Broken_property { depth; names }) :: !failures)
  in
  visit 0 subject.init;
  while not (Queue.is_empty queue) do
    let depth, state = Queue.pop queue in
    List.iter
      (fun (name, action) ->
        match action state with
        | next -> (
            edges := (subject.show state, name, subject.show next) :: !edges;
            visit (depth + 1) next;
            if next <> state then
              match
                List.filter_map
                  (fun (name, holds) ->
                    if holds state next then None else Some name)
                  subject.steps
              with
              | [] -> ()
              | names ->
                  let depth = depth + 1 in
                  failures :=
                    (depth, Broken_property { depth; names }) :: !failures)
        | exception Assert_failure _ ->
            let depth = depth + 1 in
            failures := (depth, Broken_assertion { depth }) :: !failures)
      subject.actions
  done;
  let earliest =
    List.fold_left
      (fun best (depth, ending) ->
        match best with
        | Some (found, _) when found <= depth -> best
        | Some _ | None -> Some (depth, ending))
      None (List.rev !failures)
  in
  {
    states =
      List.sort_uniq compare
        (Hashtbl.fold (fun state () all -> subject.show state :: all) seen []);
    edges = List.sort_uniq compare !edges;
    ending = Option.fold ~none:Safe ~some:snd earliest;
  }
