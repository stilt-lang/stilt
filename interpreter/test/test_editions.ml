(* Tests of what an edition says of the methods of [std] that it renames
   (editions.renames), and of those that a release adds (editions.added-methods). The
   compiler's tests in stilt-pkg check the same. *)

open Stilt

let list : Hir.item = { home = "std.prelude"; name = "List" }
let str : Hir.item = { home = "std.prelude"; name = "str" }
let map : Hir.item = { home = "std.prelude"; name = "Map" }
let set : Hir.item = { home = "std.prelude"; name = "Set" }
let stream : Hir.item = { home = "std.net"; name = "Stream" }
let socket : Hir.item = { home = "std.net"; name = "Socket" }

let%expect_test "an added method yields before its first edition" =
  let shown edition (item : Hir.item) name =
    Printf.printf "%s %s.%s: %b\n" edition item.name name
      (Editions.yields ~edition item name)
  in
  shown "2027" list "pop_at";
  shown "2028" list "pop_at";
  shown "2031" list "pop_at";
  shown "2027" list "pop";
  shown "2027" { list with home = "main" } "pop_at";
  (* The new name of a renamed method is an added one's, and the old one isn't. *)
  shown "2027" str "index_of";
  shown "2028" str "index_of";
  shown "2027" str "find";
  [%expect
    {|
    2027 List.pop_at: true
    2028 List.pop_at: false
    2031 List.pop_at: false
    2027 List.pop: false
    2027 List.pop_at: false
    2027 str.index_of: true
    2028 str.index_of: false
    2027 str.find: false
    |}]

let%expect_test "what a method's two names name in each edition" =
  let shown (item : Hir.item) name =
    let named edition =
      match Editions.resolve ~edition item name with
      | Declared name -> name
      | Renamed { to_; edition } -> Printf.sprintf "none, %s in %s" to_ edition
    in
    Printf.printf "%s.%s: %s; %s\n" item.name name (named "2027") (named "2028")
  in
  let both (item, from, to_) =
    shown item from;
    shown item to_
  in
  List.iter both
    [
      (map, "extend", "merge");
      (str, "find", "index_of");
      (str, "rfind", "last_index_of");
      (str, "count", "count_of");
      (list, "remove", "remove_at");
      (stream, "set_timeout", "set_timeout_ms");
      (socket, "set_timeout", "set_timeout_ms");
    ];
  [%expect
    {|
    Map.extend: merge; none, merge in 2028
    Map.merge: merge; merge
    str.find: index_of; none, index_of in 2028
    str.index_of: index_of; index_of
    str.rfind: last_index_of; none, last_index_of in 2028
    str.last_index_of: last_index_of; last_index_of
    str.count: count_of; none, count_of in 2028
    str.count_of: count_of; count_of
    List.remove: remove_at; none, remove_at in 2028
    List.remove_at: remove_at; remove_at
    Stream.set_timeout: set_timeout_ms; none, set_timeout_ms in 2028
    Stream.set_timeout_ms: set_timeout_ms; set_timeout_ms
    Socket.set_timeout: set_timeout_ms; none, set_timeout_ms in 2028
    Socket.set_timeout_ms: set_timeout_ms; set_timeout_ms
    |}];
  List.iter
    (fun (item, name) -> shown item name)
    [
      (list, "find");
      (list, "extend");
      (map, "remove");
      (set, "remove");
      ({ stream with home = "main" }, "set_timeout");
    ];
  [%expect
    {|
    List.find: find; find
    List.extend: extend; extend
    Map.remove: remove; remove
    Set.remove: remove; remove
    Stream.set_timeout: set_timeout; set_timeout
    |}]
