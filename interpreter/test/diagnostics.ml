(* Checks a test's program and prints its diagnostics as conformance.diagnostic-lines compares them:
   a file, a line and a code each, sorted by position. *)

open Stilt

let sources files =
  List.map
    (fun (file, text) ->
      {
        Program.module_path = Program.module_path file;
        file;
        text;
        package = 0;
      })
    files

let print = function
  | [] -> print_endline "ok"
  | diagnostics ->
      List.iter
        (fun (d : Diagnostic.t) ->
          Printf.printf "%s:%d: %s\n" d.file d.line (d.code :> string))
        diagnostics

let by_position (a : Diagnostic.t) (b : Diagnostic.t) =
  compare (a.file, a.line, a.col, a.code) (b.file, b.line, b.col, b.code)

let check files = print (List.sort by_position (Driver.check (sources files)))
let main text = check [ ("main.lt", text) ]
let listed files = print (Driver.check (sources files))

module Errors = struct
  let check files =
    Driver.check (sources files)
    |> List.filter Diagnostic.is_error
    |> List.sort by_position |> print

  let main text = check [ ("main.lt", text) ]
end
