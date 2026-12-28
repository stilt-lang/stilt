(* What the functions of {!Csmith_loops} are made of: their parameters, the
   parts of the value they return, the traps that panic in the risky ones, and
   what a loop's body does beside its own work. *)

open Code
module Elems = Csmith_loops_elems

type part = { ty : string; value : string; early : string }
type held = { name : string; e : Elems.t }
type check = { reads : string; holds : string; fails : (int * string) list }

type t = {
  p : Context.program;
  risky : bool;
  io : bool;
  counted : bool;
  same : check option;
  carries : bool;
  mutable parts : part list;
  mutable elems : Elems.t list;
}

type func = {
  fname : string;
  from : Elems.t;
  inout : Csmith_loops_holders.t option;
  f : t;
  lines : line list;
}

let spf = Printf.sprintf
let fresh f prefix = Context.fresh f.p prefix

let named f name e =
  if not (List.exists (fun (k : Elems.t) -> k.tag = e.Elems.tag) f.elems) then
    f.elems <- e :: f.elems;
  { name; e }

(* The last index is far enough that a read without the check ends the
   program. *)
let checks =
  [
    {
      reads = "ws[at]";
      holds = "at >= 0 && at < ws.len()";
      fails = [ (1, "3"); (1, "-1"); (4, "1000000000000") ];
    };
    { reads = "(1000 / den)"; holds = "den != 0"; fails = [ (1, "3") ] };
  ]

let start p ~risky =
  let r = p.Context.r in
  {
    p;
    risky;
    io = Pick.chance r 0.2;
    counted = Pick.chance r 0.5;
    same =
      (if risky && Pick.chance r 0.45 then Some (Pick.one r checks) else None);
    carries = (not risky) && Pick.chance r 0.15;
    parts = [];
    elems = [];
  }

let add f part = f.parts <- f.parts @ [ part ]
let int value = { ty = "i64"; value; early = "-1" }

(* What stands for the value of an early [return], until every part of the
   returned value is known. *)
let early = "return EARLY"

(* A step of the function's hash [h], which wraps, or, more often than not, of
   the sum that the loop of number [nth] has for itself: two loops that change
   one variable never fuse (builds.fusion). *)
let mix ?nth f v =
  let r = f.p.r in
  let h =
    match nth with
    | Some nth when Pick.chance r 0.8 -> spf "sum%d" nth
    | _ -> "h"
  in
  match Pick.below r 4 with
  | 0 -> line (spf "%s ^= %s" h v)
  | 1 -> line (spf "%s +%%= %s" h v)
  | 2 when nth = None -> line (spf "%s = mix(%s, %s)" h h v)
  | _ -> line (spf "%s = %s *%% 31 +%% %s" h h v)

(* A condition on the small integer [v], or on what the function counted. *)
let cond f v =
  let r = f.p.r in
  let c = Pick.between r 0 6 in
  Pick.weighted r
    [
      (3, spf "(%s & 1) == %d" v (Pick.below r 2));
      (3, spf "%s > %d" v c);
      (3, spf "%s %% 3 != %d" v (Pick.below r 3));
      (2, spf "%s < k" v);
      (1, spf "c < %d" (c + 1));
      (1, "(h & 3) != 1");
    ]

(* Code that panics when [hit] holds and changes [h] otherwise. [v] is a
   small integer. *)
let trapped f ~nth hit v =
  let pick = spf "(if %s { %s } else { %s })" hit in
  let any = spf "((%s & 7) + 1)" v in
  let mix = mix ~nth in
  match Pick.below f.p.r 9 with
  | 0 -> mix f (spf "(1000 / %s)" (pick "0" any))
  | 1 -> mix f (spf "(1000 %% %s)" (pick "0" any))
  | 2 -> line (spf "if %s { panic(\"trap at {%s}\") }" hit v)
  | 3 -> line (spf "assert !(%s)" hit)
  | 4 -> mix f (spf "(%s + %s)" any (pick "i64.MAX" "2"))
  | 5 ->
      mix f (spf "(%s.wrap_to_u8() + %s).to_i64()" any (pick "u8.MAX" "u8.MIN"))
  | 6 -> mix f (spf "ws[%s]" (pick "ws.len()" "0"))
  | 7 -> mix f (spf "(%s << %s)" any (pick "64" "2"))
  | _ -> mix f (spf "(%s * %s)" any (pick "i64.MIN" "3"))

(* A trap of the loop of number [nth]: on the element's integer [v], or on how
   many elements came before. The second loop's always counts, since what the
   first makes of a value is not known where the function is called. *)
let trap f ~nth v =
  let t = if nth = 0 then "t1" else "t2" in
  if nth = 0 && not f.counted then trapped f ~nth (spf "%s == t1" v) v
  else
    let count = if nth = 0 then "c1" else "c2" in
    line (spf "%s +%%= 1" count) @ trapped f ~nth (spf "%s == %s" count t) v

(* The statements that leave a loop's body when a condition holds. *)
let leaving f v =
  let how = Pick.weighted f.p.r [ (3, "continue"); (3, "break"); (1, early) ] in
  line (spf "if %s { %s }" (cond f v) how)

(* What a loop's body does beside its own work with the element whose integer
   is [v]. Fusion allows only some of it (builds.fusion). *)
let aside f ~nth v =
  let r = f.p.r in
  let mix = mix ~nth in
  Pick.run r
    [
      (5, fun () -> mix f v);
      (3, fun () -> line (spf "c = c +%% %s" v));
      (2, fun () -> mix f "c");
      (2, fun () -> leaving f v);
      ( 1,
        fun () ->
          let j = fresh f "j" in
          block_lines (spf "for %s in 0..2 {" j)
            (mix f (spf "(%s ^ %s)" v j))
            "}" );
      ( (if f.io then 3 else 0),
        fun () -> line (spf "print(\"loop %d: {%s}\")" nth v) );
      ((if f.risky then 9 else 0), fun () -> trap f ~nth v);
      ((if f.risky then 3 else 0), fun () -> mix f "ws[at]");
    ]

let asides f ~nth v =
  let none = if f.same = None then 5 else 15 in
  let n = Pick.weighted f.p.r [ (none, 0); (4, 1); (1, 2) ] in
  let n = if f.risky && f.same = None then max 1 n else n in
  let n = if f.carries then 0 else n in
  List.concat (Pick.times n (fun () -> aside f ~nth v))

let checked ?nth f =
  match f.same with None -> [] | Some { reads; _ } -> mix ?nth f reads

(* The integer that [l]'s elements give. *)
let total (l : held) = spf "total_%s(%s)" l.e.tag l.name

(* The functions that every program declares for the elements of type [e]:
   one that reads a list, two that change the caller's, and one that consumes
   its own. Each has a mark, so that no two bodies are equal
   (docs.duplicate-bodies). *)
let helpers p (e : Elems.t) =
  let ty = spf "List<%s>" e.ty in
  let r = p.Context.r in
  let declare head body = block_lines head (Context.unlike p body) "}" in
  [
    declare
      (spf "fn total_%s(xs: %s) -> i64 {" e.tag ty)
      (line "var t = 0"
      @ line (spf "for x in xs { t = t *%% 3 +%% %s }" (e.read "x"))
      @ line "t");
    declare
      (spf "fn poke_%s(inout xs: %s, i: i64, v: i64) {" e.tag ty)
      (block_lines "if i >= 0 && i < xs.len() {" (e.poke r "xs[i]" "v") "}");
    declare
      (spf "fn grow_%s(inout xs: %s, v: i64) -> i64 {" e.tag ty)
      (line (spf "xs.push(%s)" (e.make "v")) @ line "xs.len()");
    declare
      (spf "fn turned_%s(xs: %s, v: i64) -> %s {" e.tag ty ty)
      (line "var xs = xs"
      @ block_lines "if !xs.is_empty() {" (e.poke r "xs[0]" "v") "}"
      @ line "xs");
  ]

let shared =
  [
    line "fn mix(h: i64, v: i64) -> i64 { (h *% 33) ^ v }";
    line
      "fn put<T>(inout xs: List<T>, i: i64, x: T) { if i >= 0 && i < xs.len() \
       { xs[i] = x } }";
  ]

(* [text] with each [early] replaced by [value]. *)
let returning value (depth, text) =
  let n = String.length early in
  let rec go from i =
    if i + n > String.length text then
      String.sub text from (String.length text - from)
    else if String.sub text i n = early then
      String.sub text from (i - from) ^ value ^ go (i + n) (i + n)
    else go from (i + 1)
  in
  (depth, go 0 0)

let tuple of_part = function
  | [ part ] -> of_part part
  | parts -> spf "(%s)" (String.concat ", " (List.map of_part parts))

let declaration f ~name ~params body =
  let traps =
    if f.risky then ", ws: List<i64>, t1: i64, t2: i64, at: i64" else ""
  in
  let parts = f.parts in
  let head =
    spf "fn %s(%s, k: i64, n: i64%s) -> %s%s {" name params traps
      (tuple (fun part -> part.ty) parts)
      (if f.io then " / io" else "")
  in
  let used v = List.exists (fun (_, l) -> Context.mentions v l) body in
  let counted = List.filter (fun c -> used (c ^ " +%=")) [ "c1"; "c2" ] in
  let sums = List.filter used (List.init 5 (spf "sum%d")) in
  let runs = List.filter used (List.init 5 (spf "run%d")) in
  let vars =
    line "var h = k"
    @ (if used "den" then line "let den = at ^ 3" else [])
    @ List.concat_map (fun v -> line (spf "var %s = k" v)) runs
    @ List.concat_map
        (fun c -> line (spf "var %s = 0" c))
        (("c" :: counted) @ sums)
  in
  let body =
    body @ List.concat_map (fun s -> line (spf "h = h *%% 31 +%% %s" s)) sums
  in
  let result = line (tuple (fun part -> part.value) parts) in
  let leave = "return " ^ tuple (fun part -> part.early) parts in
  block_lines head
    (Context.unlike f.p (List.map (returning leave) (vars @ body @ result)))
    "}"
