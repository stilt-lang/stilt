(* Loops that write to lists in place while other names may hold them
   (values.independent-copies): variables, fields, rows of a list of lists and an [inout]
   parameter, assigned from one another before, inside and between the loops,
   captured by closures and passed to functions. Each statement is drawn from
   what is in scope, and guards its own indexes, so nothing panics but the
   traps of the risky functions. *)

open Code
open Csmith_loops_parts
open Csmith_loops_scope
module Elems = Csmith_loops_elems
module Holders = Csmith_loops_holders

(* A write to an element of a place, in bounds. *)
let write cx sc =
  let r = r cx in
  let i = index cx sc and v = value cx sc in
  change cx sc (fun p ->
      Pick.run r
        [
          ( 6,
            fun () ->
              block_lines
                (spf "if %s < %s.len() {" i p.at)
                (cx.e.poke r (spf "%s[%s]" p.at i) v)
                "}" );
          ( 2,
            fun () ->
              block_lines
                (spf "if !%s.is_empty() {" p.at)
                (cx.e.poke r (spf "%s[%s %% %s.len()]" p.at i p.at) v)
                "}" );
          (1, fun () -> line (spf "poke_%s(inout %s, %s, %s)" cx.e.tag p.at i v));
          (1, fun () -> line (spf "put(inout %s, %s, %s)" p.at i (cx.e.make v)));
          ( 1,
            fun () ->
              line (spf "if %s < %s.len() { %s.swap(0, %s) }" i p.at p.at i) );
        ])

(* A change of a place's length. *)
let resize cx sc =
  let r = r cx in
  let v = cx.e.make (value cx sc) in
  change cx sc (fun p ->
      let few = guarded (Some (spf "%s.len() < 24" p.at)) in
      let push = line (spf "%s.push(%s)" p.at v) in
      Pick.run r
        [
          (6, fun () -> if sc.long then few push else push);
          ( 1,
            fun () ->
              few (line (spf "let _ = grow_%s(inout %s, k)" cx.e.tag p.at)) );
          ( 1,
            fun () ->
              few
                (line (spf "if 0 < %s.len() { %s.push(%s[0]) }" p.at p.at p.at))
          );
          (3, fun () -> line (spf "let _ = %s.pop()" p.at));
          (1, fun () -> few (line (spf "%s.insert(0, %s)" p.at v)));
          ( 1,
            fun () ->
              line (spf "if %s.len() > 1 { let _ = %s.remove(1) }" p.at p.at) );
          (1, fun () -> line (spf "%s.truncate(%d)" p.at (Pick.between r 0 3)));
          (1, fun () -> line (p.at ^ ".clear()"));
        ])

(* A place whose list is moved out and assigned again: the same list, once it
   changed, or another. *)
let moved cx sc p =
  let r = r cx in
  let t = fresh cx.f "t" in
  let i = index cx sc in
  let poke =
    block_lines
      (spf "if %s < %s.len() {" i t)
      (cx.e.poke r (spf "%s[%s]" t i) (value cx sc))
      "}"
  in
  let out = line (spf "var %s = %s" t p.at) in
  Pick.one r
    [
      out @ line (spf "%s = []" p.at) @ poke @ line (spf "%s = %s" p.at t);
      out @ poke @ line (spf "%s = %s" p.at t);
      out
      @ line (spf "%s = %s" p.at (lists cx sc))
      @ poke
      @ mix cx.f (spf "total_%s(%s)" cx.e.tag t);
    ]

(* A place assigned a list, or two places' lists exchanged. *)
let assign cx sc =
  let r = r cx in
  change cx sc (fun p ->
      match Pick.below r 10 with
      | 0 | 1 ->
          let t = fresh cx.f "t" in
          let holders = List.filter (fun (q, _) -> free sc q) sc.holders in
          let q = if holders = [] then p else place cx sc (one cx holders) in
          line (spf "let %s = %s" t p.at)
          @ line (spf "%s = %s" p.at q.at)
          @ line (spf "%s = %s" q.at t)
      | 2 | 3 -> moved cx sc p
      | _ -> line (spf "%s = %s" p.at (lists cx sc)))

(* A call that gives a variable of several lists [inout], or a change of one. *)
let stir cx sc =
  let several (root, h) =
    free sc root && h.Holders.kind <> Holders.alone.kind
  in
  match List.filter several sc.holders with
  | [] -> assign cx sc
  | holders ->
      let root, h = one cx holders in
      let x = cx.e.make (value cx sc) in
      mix cx.f (Holders.stir h root ~i:(index cx sc) ~x)

(* A new name for a list: one that can change, or can't, or a closure that
   captures it. *)
let bind cx sc =
  let r = r cx in
  let name = fresh cx.f "v" in
  Pick.run r
    [
      ( 4,
        fun () ->
          ( { sc with lets = name :: sc.lets },
            line (spf "let %s = %s" name (source cx sc)) ) );
      ( 3,
        fun () ->
          ( { sc with holders = (name, Holders.alone) :: sc.holders },
            line (spf "var %s: List<%s> = %s" name cx.e.ty (lists cx sc)) ) );
      ( 3,
        fun () ->
          let src = source cx sc in
          let at = cx.e.read (spf "%s[i]" src) in
          ( { sc with calls = spf "%s(%d)" name (Pick.below r 4) :: sc.calls },
            line
              (spf "let %s = |i: i64| if i < %s.len() { %s } else { 5 }" name
                 src at) ) );
    ]

(* A step of the hash that reads a list, or calls a closure. *)
let read cx sc =
  let r = r cx in
  match sc.calls with
  | _ :: _ when Pick.chance r 0.4 -> mix cx.f (one cx sc.calls)
  | _ ->
      let src = source cx sc and i = index cx sc in
      mix cx.f
        (Pick.one r
           [
             spf "total_%s(%s)" cx.e.tag src;
             src ^ ".len()";
             spf "(if %s < %s.len() { %s } else { 4 })" i src
               (cx.e.read (spf "%s[%s]" src i));
           ])

(* A list of lists given a row, or a new value. *)
let regrid cx sc =
  match List.filter (free sc) sc.grids with
  | [] -> assign cx sc
  | grids ->
      let g = one cx grids in
      let row = lists cx sc in
      line
        (Pick.one (r cx)
           [
             spf "if %s.len() < 5 { %s.push(%s) }" g g row;
             spf "if 1 < %s.len() { %s[1] = %s }" g g row;
             spf "if 1 < %s.len() { %s[1] = %s[0] }" g g g;
             spf "%s = [%s, %s]" g row (source cx sc);
           ])

let rec stmts cx sc ~depth n =
  if n = 0 then []
  else
    let sc, lines = stmt cx sc ~depth in
    lines @ stmts cx sc ~depth (n - 1)

and stmt cx sc ~depth =
  let r = r cx in
  let same lines = (sc, lines) in
  let deeper w = if depth > 0 then w else 0 in
  let v = one cx sc.values in
  Pick.run r
    [
      (6, fun () -> same (write cx sc));
      (4, fun () -> same (resize cx sc));
      (6, fun () -> same (assign cx sc));
      (3, fun () -> same (stir cx sc));
      (4, fun () -> bind cx sc);
      (3, fun () -> same (read cx sc));
      (1, fun () -> same (regrid cx sc));
      (deeper 5, fun () -> same (range cx sc ~depth));
      (deeper 3, fun () -> same (each cx sc ~depth));
      (deeper 3, fun () -> same (sweep cx sc ~depth));
      ( deeper 3,
        fun () ->
          same
            (block_lines
               (spf "if %s {" (cond cx.f v))
               (stmts cx sc ~depth:(depth - 1) (Pick.between r 1 2))
               "}") );
      ((if sc.loop then 2 else 0), fun () -> same (leaving cx.f v));
      ( (if cx.f.io then 2 else 0),
        fun () -> same (line (spf "print(\"at {h} {%s}\")" (source cx sc))) );
      ((if cx.f.risky then 3 else 0), fun () -> same (trap cx.f ~nth:0 v));
      ((if cx.f.risky then 2 else 0), fun () -> same (trap cx.f ~nth:1 v));
      ((if cx.f.risky then 2 else 0), fun () -> same (mix cx.f "ws[at]"));
    ]

(* A loop over a range, or one that counts, whose body can change its lists. *)
and range cx sc ~depth =
  let r = r cx in
  let i = fresh cx.f "ix" in
  let src = source cx sc in
  let bound = Pick.one r [ "n"; "3"; src ^ ".len().min(5)"; "4"; "0"; "1" ] in
  let sc =
    {
      sc with
      counters = i :: sc.counters;
      values = i :: sc.values;
      loop = true;
    }
  in
  let body = stmts cx sc ~depth:(depth - 1) (Pick.between r 1 3) in
  if Pick.chance r 0.25 then
    let w = fresh cx.f "w" in
    line (spf "var %s = 0" w)
    @ block_lines
        (spf "while %s < %s {" w bound)
        (line (spf "let %s = %s" i w) @ line (spf "%s += 1" w) @ body)
        "}"
  else block_lines (spf "for %s in 0..%s {" i bound) body "}"

(* A loop over a list, which can't change in its body (modes.law). *)
and each cx sc ~depth =
  let r = r cx in
  let x = fresh cx.f "x" in
  let src, frozen =
    if sc.holders <> [] && Pick.chance r 0.7 then
      let p = place cx sc (one cx sc.holders) in
      (p.at, p.root :: sc.frozen)
    else (one cx sc.lets, sc.frozen)
  in
  let sc =
    {
      sc with
      values = cx.e.read x :: sc.values;
      frozen;
      loop = true;
      long = true;
    }
  in
  block_lines
    (spf "for %s in %s {" x src)
    (stmts cx sc ~depth:(depth - 1) (Pick.between r 1 3))
    "}"

(* A loop that writes every element of a place, or of every row of a list of
   lists, whose checks the loop's bound proves, or, with other statements
   beside the write, whose own test does. *)
and sweep cx sc ~depth =
  let r = r cx in
  let i = fresh cx.f "ix" in
  let v = value cx { sc with values = i :: sc.values } in
  let inside =
    {
      sc with
      counters = i :: sc.counters;
      values = i :: sc.values;
      loop = true;
      long = true;
    }
  in
  let extra () =
    if Pick.chance r 0.5 then []
    else stmts cx inside ~depth:0 (Pick.between r 1 2)
  in
  let writes at i =
    let extra = extra () in
    let element = spf "%s[%s]" at i in
    let read = if Pick.chance r 0.3 then mix cx.f (cx.e.read element) else [] in
    let poke = read @ cx.e.poke r element v in
    if extra = [] then poke
    else
      let before, after =
        if Pick.chance r 0.5 then (extra, []) else ([], extra)
      in
      before @ block_lines (spf "if %s < %s.len() {" i at) poke "}" @ after
  in
  match List.filter (free sc) sc.grids with
  | g :: _ when Pick.chance r 0.5 ->
      ignore depth;
      let j = fresh cx.f "j" in
      let row = spf "%s[%s]" g i in
      let body = writes row j in
      let body =
        if List.length body > 1 then
          block_lines (spf "if %s < %s.len() {" i g) body "}"
        else body
      in
      block_lines
        (spf "for %s in 0..%s.len() {" i g)
        (block_lines (spf "for %s in 0..%s.len() {" j row) body "}")
        "}"
  | _ ->
      change cx sc (fun p ->
          block_lines
            (spf "for %s in 0..%s.len() {" i p.at)
            (guarded p.guard (writes p.at i))
            "}")

(* The variables that a function declares, some of whose lists others hold
   from the start: a list, two or three more variables that hold lists, and
   perhaps a list of lists. *)
let variables cx sc =
  let r = r cx in
  let declare sc prefix ty value =
    let name = fresh cx.f prefix in
    (name, line (spf "var %s: %s = %s" name (ty cx.e.ty) (value sc)))
  in
  let var (h : Holders.t) (sc, lines) =
    let value sc = h.value (fun () -> lists cx sc) in
    let name, more = declare sc "a" h.ty value in
    ({ sc with holders = (name, h) :: sc.holders }, lines @ more)
  in
  let grid (sc, lines) =
    let value sc =
      let first = lists cx sc in
      spf "[%s, %s]" first (source cx sc)
    in
    let name, more = declare sc "g" (spf "List<List<%s>>") value in
    ({ sc with grids = name :: sc.grids }, lines @ more)
  in
  let several =
    Pick.times (Pick.between r 1 2) (fun () -> var (Holders.pick r))
  in
  let grids = if Pick.chance r 0.35 then [ grid ] else [] in
  List.fold_left
    (fun known declare -> declare known)
    (sc, [])
    ((var Holders.alone :: several) @ grids)

(* What the function returns of its variables: some whole, some as an integer
   that reads one of their lists, and some not at all, so that their last use
   comes before. *)
let returned cx sc =
  let r = r cx in
  let give ty value early =
    if Pick.chance r 0.6 && List.length cx.f.parts < 5 then
      add cx.f { ty; value; early }
  in
  let hash h =
    if Pick.chance r 0.3 then
      mix cx.f (spf "total_%s(%s)" cx.e.tag (place cx sc h).at)
    else []
  in
  let lines = List.concat_map hash sc.holders in
  List.iter
    (fun (name, (h : Holders.t)) ->
      give (h.ty cx.e.ty) name (h.value (fun () -> "[]")))
    sc.holders;
  List.iter (fun g -> give (spf "List<List<%s>>" cx.e.ty) g "[]") sc.grids;
  lines

let func p ~risky =
  let f = start p ~risky in
  let r = p.Context.r in
  let e = Elems.pick r in
  let xs = named f "xs" e in
  let cx = { f; e } in
  let inout = if Pick.chance r 0.6 then Some (Holders.pick r) else None in
  let sc =
    {
      holders = Option.to_list (Option.map (fun h -> ("q", h)) inout);
      lets = [ xs.name ];
      grids = [];
      counters = [];
      values = [ "k"; "n" ];
      calls = [];
      frozen = [];
      loop = false;
      long = false;
    }
  in
  add f (int "h");
  let sc, declared = variables cx sc in
  let body = stmts cx sc ~depth:3 (Pick.between r 3 6) in
  let body = declared @ body @ returned cx sc in
  let fname = fresh f "write" in
  let q =
    Option.fold ~none:""
      ~some:(fun (h : Holders.t) -> ", inout q: " ^ h.ty e.ty)
      inout
  in
  let params = spf "xs: List<%s>%s" e.ty q in
  let lines = declaration f ~name:fname ~params body in
  { fname; from = e; inout; f; lines }
