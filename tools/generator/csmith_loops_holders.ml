(* The variables that hold the lists of {!Csmith_loops_writes}: a list alone,
   or lists in a record, a tuple, a record in a record, and an array, each at
   the word of the variable that its type gives it, after others and between
   them. *)

open Code

type t = {
  kind : string;
  ty : string -> string;
  value : (unit -> string) -> string;
  paths : (string -> string) list;
}

let spf = Printf.sprintf
let list e = spf "List<%s>" e
let at path _ = path

let alone =
  { kind = "alone"; ty = list; value = (fun l -> l ()); paths = [ at "" ] }

let held =
  {
    kind = "held";
    ty = spf "Held<%s>";
    value = (fun l -> spf "Held { items: %s, n: 1 }" (l ()));
    paths = [ at ".items" ];
  }

let two_value l =
  let left = l () in
  spf "Two { n: 2, left: %s, name: \"two\", right: %s }" left (l ())

let two =
  {
    kind = "two";
    ty = spf "Two<%s>";
    value = two_value;
    paths = [ at ".left"; at ".right"; at ".right" ];
  }

let second =
  {
    kind = "second";
    ty = (fun e -> spf "(i64, %s)" (list e));
    value = (fun l -> spf "(3, %s)" (l ()));
    paths = [ at ".1" ];
  }

let triple =
  {
    kind = "triple";
    ty = (fun e -> spf "(%s, str, %s)" (list e) (list e));
    value =
      (fun l ->
        let first = l () in
        spf "(%s, \"mid\", %s)" first (l ()));
    paths = [ at ".0"; at ".2" ];
  }

let deep =
  {
    kind = "deep";
    ty = spf "Deep<%s>";
    value =
      (fun l ->
        let two = two_value l in
        spf "Deep { tag: 4, two: %s, last: (5, %s) }" two (l ()));
    paths = [ at ".two.left"; at ".two.right"; at ".last.1" ];
  }

(* An array's elements, by an index that the program computes. *)
let array =
  {
    kind = "array";
    ty = (fun e -> spf "array.Array<%s, 3>" (list e));
    value =
      (fun l ->
        let first = l () in
        let second = l () in
        spf "[%s, %s, %s]" first second (l ()));
    paths = [ spf "[%s %% 3]"; spf "[(%s ^ 1) & 1]"; at "[2]" ];
  }

let pairs =
  {
    kind = "pairs";
    ty = (fun e -> spf "array.Array<(i64, %s), 2>" (list e));
    value =
      (fun l ->
        let first = l () in
        spf "[(1, %s), (2, %s)]" first (l ()));
    paths = [ spf "[%s & 1].1"; at "[1].1" ];
  }

(* A record whose lists come after an array of many words, and in one. *)
let wide =
  {
    kind = "wide";
    ty = spf "Wide<%s>";
    value =
      (fun l ->
        let rows = l () in
        spf "Wide { pad: array.fill(6), rows: array.fill(%s), last: %s }" rows
          (l ()));
    paths = [ at ".last"; spf ".rows[%s %% 5]"; at ".rows[4]" ];
  }

let all = [ held; two; second; triple; deep; array; pairs; wide ]

let decls =
  [
    line "type Two<T> = { n: i64, left: List<T>, name: str, right: List<T> }";
    line "type Deep<T> = { tag: i64, two: Two<T>, last: (i64, List<T>) }";
    line
      "type Wide<T> = { pad: array.Array<i64, 40>, rows: array.Array<List<T>, \
       5>, last: List<T> }";
  ]

let pick r = Pick.weighted r ((9, alone) :: List.map (fun h -> (1, h)) all)
let stir h name ~i ~x = spf "stir_%s(inout %s, %s, %s)" h.kind name i x

(* The function that reads and writes the lists of an [inout] parameter of
   each kind, and exchanges two of them, or shares one and gives it back. *)
let helper p h =
  let r = p.Context.r in
  let path () = "h" ^ (Pick.one r h.paths) "i" in
  let from = path () and into = path () in
  let write place = line (spf "if i < %s.len() { %s[i] = x }" place place) in
  let steps =
    match Pick.below r 3 with
    | 0 -> line (spf "let t = %s" from) @ write from @ line (spf "%s = t" into)
    | 1 ->
        line (spf "var t = %s" from)
        @ line (spf "%s = []" from)
        @ line "if i < t.len() { t[i] = x }"
        @ line (spf "%s = t" from)
    | _ -> write from @ line (spf "%s = %s" into from) @ write into
  in
  block_lines
    (spf "fn stir_%s<T>(inout h: %s, i: i64, x: T) -> i64 {" h.kind (h.ty "T"))
    (Context.unlike p (steps @ line (spf "%s.len()" (path ()))))
    "}"

let helpers p = List.map (helper p) all
