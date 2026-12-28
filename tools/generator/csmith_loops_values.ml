(* Values of recursive types, deep, wide and shared, that loops build, change
   and let go of (declarations.recursive-types): chains of tens of thousands
   of links, trees whose two sides are one tree, and nodes that hold lists of
   nodes. A function builds a value where it takes one apart, and the memory
   of the one it lets go of is used again only if nothing else holds it
   (values.consumed-parameters), so half the values here have another name.
   Nothing recurses into a deep value but the implementation itself, when it
   lets go of one. *)

open Code
open Csmith_loops_parts
module Elems = Csmith_loops_elems

let types =
  [
    line "type Tree = | Leaf | Node(Tree, i64, Tree)";
    line "type Rose = { v: i64, kids: List<Rose> }";
  ]

let walk ~head ~ty ~stop ~step ~rest =
  block_lines head
    (line (spf "var at: %s = c" ty)
    @ line "var h = 1"
    @ block_lines "loop {"
        (block_lines "match at {"
           (line stop
           @ line (spf "%s => { %s; at = %s }" step "h = h *% 3 +% v" rest))
           "}")
        "}"
    @ line "h")
    "}"

(* The functions that the recursive values of a program need, each marked. *)
let helpers p =
  let marked = function
    | head :: rest when rest <> [] ->
        let body = List.filteri (fun i _ -> i < List.length rest - 1) rest in
        let body = List.map (fun (d, l) -> (d - 1, l)) body in
        block_lines (snd head) (Context.unlike p body) "}"
    | lines -> lines
  in
  List.map marked
    [
      block_lines "fn chain_of(n: i64) -> Chain {"
        (line "var c = End"
        @ line "for i in 0..n { c = Link(i & 1023, c) }"
        @ line "c")
        "}";
      walk ~head:"fn chain_sum(c: Chain) -> i64 {" ~ty:"Chain"
        ~stop:"End => break" ~step:"Link(v, rest)" ~rest:"rest";
      walk ~head:"fn tree_sum(c: Tree) -> i64 {" ~ty:"Tree"
        ~stop:"Leaf => break" ~step:"Node(left, v, _)" ~rest:"left";
      block_lines "fn flipped(c: Chain) -> Chain {"
        (line "var out = End" @ line "var at = c"
        @ block_lines "loop {"
            (block_lines "match at {"
               (line "End => break"
               @ line "Link(v, rest) => { out = Link(v +% 1, out); at = rest }"
               )
               "}")
            "}"
        @ line "out")
        "}";
      block_lines "fn chain_drop(c: Chain, n: i64) -> Chain {"
        (line "var at = c"
        @ line
            "for _ in 0..n { at = (match at { End => End, Link(_, rest) => \
             rest }) }"
        @ line "at")
        "}";
      block_lines "fn tree_add(t: Tree, d: i64) -> Tree {"
        (block_lines "match t {"
           (line "Leaf => Leaf"
           @ line
               "Node(l, v, r) => Node(tree_add(l, d), v +% d, tree_add(r, d +% \
                1))")
           "}")
        "}";
      block_lines "fn rose_sum(o: Rose) -> i64 {"
        (line "var h = o.v"
        @ line "for kid in o.kids { h = h *% 5 +% rose_sum(kid) }"
        @ line "h")
        "}";
      block_lines "fn rose_left(o: Rose) -> i64 {"
        (line "var n = 0" @ line "var kids = o.kids"
        @ line "while !kids.is_empty() { n += 1; kids = kids[0].kids }"
        @ line "n")
        "}";
    ]

let deep r = Pick.between r 5_000 40_000

(* Statements that change the chain [c], whose length stays below a hundred
   thousand links. *)
let chains f =
  let r = f.p.r in
  Pick.run r
    [
      (2, fun () -> line (spf "c = Link(%s, c)" (Pick.one r [ "k"; "h"; "n" ])));
      (3, fun () -> line "c = flipped(c)");
      (2, fun () -> line (spf "c = chain_drop(c, %d)" (Pick.between r 0 3000)));
      (3, fun () -> mix f "chain_sum(c)");
      ( 2,
        fun () ->
          let v = fresh f "v" in
          line (spf "let %s = c" v)
          @ line "c = flipped(c)"
          @ mix f (spf "chain_sum(%s)" v) );
      ( 2,
        fun () ->
          let v = fresh f "v" in
          line (spf "var %s = List.repeat(c, 3)" v)
          @ line (spf "%s[1] = flipped(%s[1])" v v)
          @ line (spf "c = %s[%d]" v (Pick.below r 3)) );
      (1, fun () -> line (spf "c = chain_of(%d)" (deep r)));
      ( 2,
        fun () ->
          block_lines "for i in 0..3 {"
            (line "let kept = c"
            @ line "c = Link(i, flipped(c))"
            @ line "if i == k { c = kept }")
            "}" );
    ]

(* Statements that change the tree [t], of at most twelve levels that a
   function recurses into, and shared halves. *)
let trees f =
  let r = f.p.r in
  Pick.run r
    [
      (3, fun () -> line "t = tree_add(t, k)");
      ( 2,
        fun () ->
          let v = fresh f "v" in
          line (spf "let %s = t" v)
          @ line "t = tree_add(t, 2)"
          @ mix f (spf "tree_sum(%s)" v) );
      (3, fun () -> mix f "tree_sum(t)");
      ( 2,
        fun () ->
          line
            (spf
               "t = (match t { Leaf => Node(Leaf, %d, Leaf), Node(l, v, r) => \
                %s })"
               (Pick.below r 9)
               (Pick.one r [ "Node(r, v, l)"; "Node(l, h, l)"; "l"; "r" ])) );
      ( 2,
        fun () ->
          let d = fresh f "d" in
          line (spf "var %s = t" d)
          @ line
              (spf "for i in 0..%d { %s = Node(%s, i, %s) }"
                 (Pick.between r 20 90) d d d)
          @ mix f (spf "tree_sum(%s)" d) );
    ]

(* Statements that change the node [o] and the lists of nodes in it. *)
let roses f =
  let r = f.p.r in
  let kid = Pick.between r 0 2 in
  let guard = block_lines (spf "if %d < o.kids.len() {" kid) in
  Pick.run r
    [
      ( 3,
        fun () ->
          line
            (spf "o = Rose { v: k, kids: List.repeat(o, %d) }"
               (Pick.between r 1 2)) );
      (3, fun () -> guard (line (spf "o = o.kids[%d]" kid)) "}");
      (3, fun () -> guard (line (spf "o.kids[%d].v = h & 255" kid)) "}");
      (2, fun () -> guard (line (spf "o.kids = o.kids[%d].kids" kid)) "}");
      (2, fun () -> guard (line (spf "o.kids[%d].kids = o.kids" kid)) "}");
      (2, fun () -> guard (line (spf "o.kids[%d] = o" kid)) "}");
      (3, fun () -> mix f "rose_sum(o)");
      ( 2,
        fun () ->
          let v = fresh f "v" in
          line (spf "let %s = o" v)
          @ guard (line (spf "o.kids[%d].v +%%= 7" kid)) "}"
          @ mix f (spf "rose_sum(%s)" v) );
      ( 1,
        fun () ->
          let v = fresh f "v" in
          line (spf "var %s = o" v)
          @ line
              (spf "for i in 0..%d { %s = Rose { v: i, kids: [%s] } }" (deep r)
                 v v)
          @ mix f (spf "rose_left(%s)" v) );
      ( 1,
        fun () ->
          line
            (spf
               "o.kids = o.kids.take(2).concat(List.generate(%d, |i| Rose { v: \
                i, kids: [] }))"
               (Pick.between r 1 900)) );
    ]

let func p =
  let f = start p ~risky:false in
  let f = { f with io = false } in
  let r = p.Context.r in
  let xs = named f "xs" Elems.i64 in
  let kind, start =
    Pick.one r
      [
        (chains, spf "var c = chain_of(%d)" (deep r));
        (trees, "var t = tree_add(Node(Node(Leaf, 1, Leaf), n, Leaf), 1)");
        ( roses,
          "var o = Rose { v: n, kids: xs.map(|x| Rose { v: x, kids: [] }) }" );
      ]
  in
  add f (int "h");
  let steps = Pick.times (Pick.between r 3 7) (fun () -> kind f) in
  let fname = fresh f "value" in
  let lines =
    declaration f ~name:fname
      ~params:(spf "%s: List<i64>" xs.name)
      (line start @ List.concat steps)
  in
  { fname; from = Elems.i64; inout = None; f; lines }
