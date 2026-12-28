(* Tests of what an edition says of the methods that a release adds to [std]
   (editions.added-methods). The compiler's tests in stilt-pkg check the same. *)

open Stilt

let%expect_test "an added method yields before its first edition" =
  let list : Hir.item = { home = "std.prelude"; name = "List" } in
  let shown edition (item : Hir.item) name =
    Printf.printf "%s %s.%s: %b\n" edition item.name name
      (Editions.yields ~edition item name)
  in
  shown "2027" list "pop_at";
  shown "2028" list "pop_at";
  shown "2031" list "pop_at";
  shown "2027" list "pop";
  shown "2027" { list with home = "main" } "pop_at";
  let stream : Hir.item = { home = "std.net"; name = "Stream" } in
  shown "2027" stream "closing";
  shown "2028" stream "closing";
  shown "2027" stream "close";
  [%expect
    {|
    2027 List.pop_at: true
    2028 List.pop_at: false
    2031 List.pop_at: false
    2027 List.pop: false
    2027 List.pop_at: false
    2027 Stream.closing: true
    2028 Stream.closing: false
    2027 Stream.close: false
    |}]
