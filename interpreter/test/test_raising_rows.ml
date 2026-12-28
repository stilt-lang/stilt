(* Tests of how many bodies are checked again where rows lack a raise
   (errors.rows-that-lack-a-raise), and of the time it takes. What each reports
   is in the suite, in checking/raise_missing_*. *)

open Stilt

let chain length =
  String.concat ""
    ("fn link0() -> i64 { raise \"odd\" }\n"
    :: List.init (length - 1) (fun i ->
        Printf.sprintf "fn link%d() -> i64 { try link%d() }\n" (i + 1) i))

(* Bodies where each calls the one before, and the first raises. *)
let%expect_test "each body of a chain is checked again once" =
  let length = 2000 in
  let row i : Env.row_owner =
    Function_row { home = "main"; name = "link" ^ string_of_int i }
  in
  let body i lacking : Raising_rows.body =
    let at : Ast.loc = { line = i; col = 1 } in
    let later = [ Diagnostic.at ~file:"main.lt" Code.w0500 at "" ] in
    { file = "main.lt"; at; errors = []; later; own_raise = None; lacking }
  in
  let first =
    List.init length (fun i -> body i (if i = 0 then Some (row 0) else None))
  in
  let checked = ref 0 in
  let recheck _ _ bodies =
    checked := !checked + List.length bodies;
    List.map
      (fun (b : Raising_rows.body) -> body b.at.line (Some (row b.at.line)))
      bodies
  in
  let names (b : Raising_rows.body) =
    [ "link" ^ string_of_int (b.at.line - 1) ]
  in
  let raising () _ = () and owned _ _ = true in
  ignore (Raising_rows.settle ~raising ~recheck ~owned ~names () first);
  Printf.printf "%d checked again" !checked;
  [%expect {| 1999 checked again |}]

(* The processor's time, which other programs don't lengthen. *)
let time check =
  let start = Sys.time () in
  check ();
  Sys.time () -. start

let%expect_test "the time that a chain takes grows with its length" =
  let check length () = Diagnostics.main (chain length) in
  let short = time (check 500) in
  let long = time (check 2000) in
  Printf.printf "%b" (long < 4. *. short);
  [%expect {|
    main.lt:1: E0502
    main.lt:1: E0502
    true |}]
