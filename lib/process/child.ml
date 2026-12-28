type output = { stdout : string; stderr : string }

type outcome =
  | Exited of int * output
  | Signaled of output
  | Timed_out of output
  | Output_limit of output
  | Not_started of string

type ending = Closed | Deadline | Too_much

let run ?(environment = Unix.environment ()) ~directory ~timeout argv =
  let output_limit = 32 * 1024 * 1024 in
  let deadline = Unix.gettimeofday () +. timeout in
  let start stdout stderr =
    let input = Unix.openfile "/dev/null" [ O_RDONLY; O_CLOEXEC ] 0 in
    let origin = Sys.getcwd () in
    Fun.protect
      ~finally:(fun () ->
        Sys.chdir origin;
        Unix.close input)
      (fun () ->
        Sys.chdir directory;
        Unix.create_process_env (List.hd argv) (Array.of_list argv) environment
          input stdout stderr)
  in
  let out_read, out_write = Unix.pipe ~cloexec:true () in
  let err_read, err_write = Unix.pipe ~cloexec:true () in
  let started =
    Fun.protect
      ~finally:(fun () -> List.iter Unix.close [ out_write; err_write ])
      (fun () ->
        match start out_write err_write with
        | pid -> Ok pid
        | exception Unix.Unix_error (error, _, _) ->
            Error (List.hd argv ^ ": " ^ Unix.error_message error)
        | exception Sys_error message -> Error message)
  in
  let close_readers () = List.iter Unix.close [ out_read; err_read ] in
  match started with
  | Error message ->
      close_readers ();
      Not_started message
  | Ok pid ->
      let out = Buffer.create 4096 and err = Buffer.create 256 in
      let chunk = Bytes.create 65536 in
      let rec drain descriptors =
        let remaining = deadline -. Unix.gettimeofday () in
        if descriptors = [] then Closed
        else if remaining <= 0. then Deadline
        else if Buffer.length out + Buffer.length err > output_limit then
          Too_much
        else
          match Unix.select descriptors [] [] remaining with
          | exception Unix.Unix_error (EINTR, _, _) -> drain descriptors
          | ready, _, _ ->
              let still_open descriptor =
                if not (List.mem descriptor ready) then true
                else
                  let count =
                    Unix.read descriptor chunk 0 (Bytes.length chunk)
                  in
                  let buffer = if descriptor = out_read then out else err in
                  Buffer.add_subbytes buffer chunk 0 count;
                  count > 0
              in
              drain (List.filter still_open descriptors)
      in
      let rec reap () =
        match Unix.waitpid [] pid with
        | _, status -> status
        | exception Unix.Unix_error (EINTR, _, _) -> reap ()
      in
      let stop () =
        (try Unix.kill pid Sys.sigkill with Unix.Unix_error _ -> ());
        reap ()
      in
      let rec await () =
        match Unix.waitpid [ WNOHANG ] pid with
        | 0, _ when Unix.gettimeofday () > deadline ->
            ignore (stop ());
            None
        | 0, _ ->
            Unix.sleepf 0.005;
            await ()
        | _, status -> Some status
        | exception Unix.Unix_error (EINTR, _, _) -> await ()
      in
      Fun.protect ~finally:close_readers (fun () ->
          let ending =
            try drain [ out_read; err_read ]
            with interruption ->
              ignore (stop ());
              raise interruption
          in
          let output () =
            { stdout = Buffer.contents out; stderr = Buffer.contents err }
          in
          match ending with
          | Deadline ->
              ignore (stop ());
              Timed_out (output ())
          | Too_much ->
              ignore (stop ());
              Output_limit (output ())
          | Closed -> (
              match
                try await ()
                with interruption ->
                  ignore (stop ());
                  raise interruption
              with
              | None -> Timed_out (output ())
              | Some (WEXITED 127) when Buffer.length out = 0 ->
                  Not_started
                    (List.hd argv ^ " could not be started: "
                    ^ String.trim (Buffer.contents err))
              | Some (WEXITED code) -> Exited (code, output ())
              | Some (WSIGNALED _ | WSTOPPED _) -> Signaled (output ())))
