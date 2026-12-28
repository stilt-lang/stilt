(* Loops over two lists at once, or over a part of one, after the loops that
   fill them. A loop over two lists stops at the end of the shorter, even where
   it reads nothing of one, whose elements may hold nothing: so a release build
   can't run it with the loop that fills the other (builds.fusion). *)

open Code
open Csmith_loops_parts
module Elems = Csmith_loops_elems

(* A list, or part of one: the expression that gives it, and its elements. *)
let part f (l : held) (other : held) =
  let r = f.p.r in
  let n = Pick.between r 0 3 in
  let a = l.name and b = other.name in
  Pick.weighted r
    [
      (100, a);
      (1, a ^ ".reversed()");
      (1, spf "%s.take(%d)" a n);
      (1, spf "%s.skip(%d)" a n);
      (1, spf "%s.take(%s.len())" a b);
      (1, spf "%s.skip(%s.len())" a b);
      (1, spf "%s.take_last(%d)" a n);
      (1, spf "%s.skip_last(%d)" a n);
      (1, spf "%s.split_at(%d).%d" a n (Pick.below r 2));
      (1, spf "%s.slice(0, %s.len().min(%s.len()))" a a b);
      (1, spf "%s.slice(%s.len() / 2, %s.len())" a a a);
      (1, spf "view.View.of(%s, 0, %s.len().min(%d)).copy()" a a n);
      (1, spf "view.Iter.of(%s).skip(%d).collect()" a n);
    ]

(* A name for an element of [l] in a pattern, with the integers read of it:
   none where the pattern leaves the element out. *)
let side f (l : held) =
  if Pick.chance f.p.r 0.45 then ("_", [])
  else
    let a = fresh f "e" in
    (a, [ l.e.read a ])

(* The pattern of an element of two lists at once. *)
let pair f a b =
  let pa, ra = side f a in
  let pb, rb = side f b in
  (spf "(%s, %s)" pa pb, ra @ rb)

(* A loop that reads integers of what it walks: the code before it, its
   header, and the code after its body. *)
type walk = {
  setup : line list;
  head : string;
  reads : string list;
  step : line list;
}

let walk ?(setup = []) ?(step = []) reads head = { setup; head; reads; step }

(* Two lists walked as pairs. *)
let zipped f a b =
  let r = f.p.r in
  let zip = spf "%s.zip(%s)" (part f a b) (part f b a) in
  let pat, reads = pair f a b in
  let i = fresh f "ix" in
  Pick.run r
    [
      (36, fun () -> walk reads (spf "for %s in %s {" pat zip));
      ( 2,
        fun () ->
          let c, rc = side f a in
          walk (rc @ reads)
            (spf "for (%s, %s) in %s.zip(%s) {" pat c zip (part f a b)) );
      ( 2,
        fun () ->
          let start = Pick.below r 3 in
          walk (i :: reads)
            (spf "for (%s, %s) in %s.enumerate(%d) {" i pat zip start) );
      ( 2,
        fun () ->
          let c, rc = side f b in
          let d, rd = side f a in
          walk
            ((i :: rd) @ rc)
            (spf "for ((%s, %s), %s) in %s.enumerate(0).zip(%s) {" i d c
               (part f a b) (part f b a)) );
      (1, fun () -> walk reads (spf "for %s in %s.reversed() {" pat zip));
      ( 2,
        fun () ->
          walk reads
            (spf "for %s in view.Iter.of(%s).zip(view.Iter.of(%s)).collect() {"
               pat a.name b.name) );
    ]

(* Two lists walked by one index: up to the shorter length, or up to the length
   of [b], where a risky function reads [a] without a test of the index. *)
let indexed f (a : held) (b : held) =
  let r = f.p.r in
  let i = fresh f "ix" in
  let at (l : held) = l.e.read (spf "%s[%s]" l.name i) in
  let safe = spf "(if %s < %s.len() { %s } else { 3 })" i a.name (at a) in
  let read = if f.risky && Pick.chance r 0.7 then at a else safe in
  let both = Pick.one r [ [ at a ]; [ at b ]; [ at a; at b ]; [ i ] ] in
  let to_ bound = spf "for %s in 0..%s {" i bound in
  Pick.run r
    [
      ( (if f.risky then 12 else 3),
        fun () -> walk [ read ] (to_ (b.name ^ ".len()")) );
      (3, fun () -> walk both (to_ (spf "%s.len().min(%s.len())" a.name b.name)));
      ( 2,
        fun () ->
          walk both
            ~setup:(line (spf "var %s = 0" i))
            ~step:(line (spf "%s = %s +%% 1" i i))
            (spf "while %s < %s.len() && %s < %s.len() {" i a.name i b.name) );
    ]

(* One list walked with its indexes, or by several elements at a time. *)
let single f (a : held) (b : held) =
  let r = f.p.r in
  let list = part f a b in
  let i = fresh f "ix" in
  let several =
    Pick.one r
      [
        spf "%s.len()" i;
        spf "(match %s { [e, w] => (%s ^ (%s *%% 3)), [e, ..] => %s, [] => 7 })"
          i (a.e.read "e") (a.e.read "w") (a.e.read "e");
        spf "(match %s { [_, _, ..rest] => rest.len(), _ => 9 })" i;
      ]
  in
  let each = spf "for %s in %s.%s(%d) {" i list in
  Pick.run r
    [
      ( 3,
        fun () ->
          let e, reads = side f a in
          walk (i :: reads) (spf "for (%s, %s) in %s.enumerate(1) {" i e list)
      );
      (2, fun () -> walk [ several ] (each "windows" (Pick.between r 1 3)));
      (2, fun () -> walk [ several ] (each "chunks" (Pick.between r 1 3)));
      (2, fun () -> walk [ a.e.read i ] (spf "for %s in %s {" i list));
      ( 1,
        fun () ->
          let e, reads = side f a in
          let start, tail = (fresh f "u", fresh f "u") in
          walk reads
            ~setup:
              (line
                 (spf "let (%s, %s) = %s.partition(|x| %s)" start tail list
                    (cond f (a.e.read "x"))))
            (spf "for (%s, _) in %s.zip(%s) {" e start tail) );
    ]

(* The lines of a walk, whose loop changes [z]. *)
let looped f z w =
  let r = f.p.r in
  let v = match w.reads with [] -> "1" | reads -> Pick.one r reads in
  let add x = line (spf "%s = %s *%% 10 +%% %s" z z x) in
  let reads = if w.reads = [] then add "1" else List.concat_map add w.reads in
  let leave =
    if Pick.chance r 0.12 then line (spf "if %s { break }" (cond f v)) else []
  in
  let traps =
    if f.risky then
      checked ~nth:1 f @ if Pick.chance r 0.2 then trap f ~nth:1 v else []
    else []
  in
  w.setup @ block_lines w.head (traps @ reads @ leave @ w.step) "}"

(* A list taken apart by patterns, from its start (patterns.list-patterns). *)
let matched f z (a : held) =
  let x, rest = (fresh f "e", fresh f "u") in
  let add v = line (spf "%s = %s *%% 10 +%% %s" z z v) in
  if Pick.chance f.p.r 0.5 then
    block_lines (spf "match %s {" a.name)
      (line (spf "[] => { %s ^= 5 }" z)
      @ line (spf "[%s] => { %s +%%= %s }" x z (a.e.read x))
      @ block_lines
          (spf "[%s, ..%s] => {" x rest)
          (block_lines (spf "for w in %s {" rest)
             (add (spf "(%s ^ (%s *%% 3))" (a.e.read "w") (a.e.read x)))
             "}")
          "}")
      "}"
  else
    let left = fresh f "u" in
    line (spf "var %s = %s" left a.name)
    @ block_lines "loop {"
        (line (spf "let [%s, ..%s] = %s else { break }" x rest left)
        @ add (a.e.read x)
        @ line (spf "%s = %s" left rest))
        "}"

(* Two lists read by the library's own loops, as an integer. *)
let folded f (a : held) (b : held) =
  let r = f.p.r in
  let zip = spf "%s.zip(%s)" (part f a b) (part f b a) in
  let lazily = spf "view.Iter.of(%s).zip(view.Iter.of(%s))" a.name b.name in
  let v = Pick.one r [ a.e.read "p.0"; a.e.read "p.0"; b.e.read "p.1"; "3" ] in
  let same =
    if a.e.ty <> b.e.ty then []
    else
      [
        spf "(if %s == %s { 1 } else { 2 })" a.name b.name;
        spf "(if %s.starts_with(%s) { 1 } else { 2 })" a.name (part f b a);
        spf "total_%s(%s.concat(%s))" a.e.tag (part f a b) b.name;
      ]
  in
  Pick.one r
    ([
       spf "%s.fold(k, |s, p| s *%% 10 +%% %s)" zip v;
       spf "%s.fold(k, |s, p| s *%% 10 +%% %s)" lazily v;
       spf "%s.map(|p| %s).fold(1, |s, w| s *%% 10 +%% w)" zip v;
       spf "%s.count(|p| %s)" zip (cond f v);
       spf "(if %s.any(|p| %s) { 1 } else { 2 })" zip (cond f v);
       spf "%s.len()" zip;
     ]
    @ same)

(* One walk over the lists [a] and [b], in either order. *)
let walked f a b =
  let r = f.p.r in
  let a, b = if Pick.chance r 0.65 then (a, b) else (b, a) in
  let z = fresh f "z" in
  let start = line (spf "var %s = k" z) in
  let lines =
    Pick.run r
      [
        (24, fun () -> looped f z (zipped f a b));
        ((if f.risky then 20 else 5), fun () -> looped f z (indexed f a b));
        (4, fun () -> looped f z (single f a b));
        (2, fun () -> matched f z a);
        (3, fun () -> line (spf "%s ^= %s" z (folded f a b)));
      ]
  in
  start @ lines @ mix f z

(* The loop that fills [l] from the function's parameter, or from a range. Where
   [whole], [l] is as long as the parameter. *)
let filled f ~whole (xs : held) (l : held) =
  let r = f.p.r in
  let x = fresh f "x" in
  let from, v =
    if whole || Pick.chance r 0.75 then (xs.name, xs.e.read x) else ("0..n", x)
  in
  let push = line (spf "%s.push(%s)" l.name (l.e.make (spf "(%s ^ 1)" v))) in
  let push =
    if (not whole) && Pick.chance r 0.2 then
      block_lines (spf "if %s {" (cond f v)) push "}"
    else push
  in
  line (spf "var %s: List<%s> = []" l.name l.e.ty)
  @ block_lines (spf "for %s in %s {" x from) push "}"

(* The other list, as long as [a], shorter or longer. In a risky function its
   length depends on [at], and is [a]'s where that is 1. *)
let other f (a : held) (l : held) =
  let r = f.p.r in
  let len = a.name ^ ".len()" in
  let n =
    if f.risky then spf "%s + at.clamp(0, 3) - 1" len
    else
      Pick.weighted r
        [
          (3, spf "%s / 2" len);
          (3, spf "%s - 1" len);
          (2, len);
          (2, spf "%s + 2" len);
          (3, "n");
          (1, "0");
          (1, "9");
        ]
  in
  let i = fresh f "i" in
  let value = l.e.make (spf "(%s ^ k)" i) in
  if Pick.chance r 0.5 then
    line
      (spf "let %s: List<%s> = List.generate(%s, |%s| %s)" l.name l.e.ty n i
         value)
  else
    line (spf "var %s: List<%s> = []" l.name l.e.ty)
    @ line (spf "for %s in 0..%s { %s.push(%s) }" i n l.name value)

(* The elements of a list, which hold nothing with the chance [empty]. *)
let element r ~empty =
  if Pick.chance r empty then Elems.empty r
  else if Pick.chance r 0.75 then Elems.number r
  else Elems.pick r

let func p ~risky =
  let f = start p ~risky in
  let r = p.Context.r in
  let xs = named f "xs" (element r ~empty:0.05) in
  let a = named f (fresh f "l") (element r ~empty:0.2) in
  let b = named f (fresh f "l") (element r ~empty:0.7) in
  add f (int "h");
  (* A build runs the loop that fills [a] with the walk only if nothing between
     them, or after them, reads [a]: so the other list mostly comes first. *)
  let fill = filled f ~whole:risky xs a in
  let lists =
    if Pick.chance r 0.75 then other f xs b @ fill else fill @ other f a b
  in
  let n = Pick.weighted r [ (6, 1); (1, 2) ] in
  let walks = List.concat (Pick.times n (fun () -> walked f a b)) in
  let again = if Pick.chance r 0.08 then mix f (a.name ^ ".len()") else [] in
  let body = lists @ walks @ again in
  let body =
    if Pick.chance r 0.35 then block_lines "for _ in 0..3 {" body "}" else body
  in
  let fname = fresh f "walk" in
  let params = spf "xs: List<%s>" xs.e.ty in
  let lines = declaration f ~name:fname ~params body in
  { fname; from = xs.e; inout = None; f; lines }
