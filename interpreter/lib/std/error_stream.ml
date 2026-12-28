(* program.panic-report: whether what the program wrote last leaves a line open. What
   C code or another process writes to standard error isn't seen. *)
let line_open = ref false

let wrote out text =
  if out == stderr && text <> "" then
    line_open := not (String.ends_with ~suffix:"\n" text)

let write text =
  prerr_string text;
  flush stderr;
  wrote stderr text

let report text = write (if !line_open then "\n" ^ text else text)
