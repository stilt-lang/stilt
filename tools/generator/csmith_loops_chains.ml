(* Chains of two to four loops, each reading the list that the one before
   filled, which a release build may run as one loop (builds.fusion), and what
   else reads the lists between them. *)

open Code
open Csmith_loops_parts
module Elems = Csmith_loops_elems

(* A loop that runs [body] with [x] bound to each element of the list [src],
   or, without one, to one made from each integer below a bound. *)
let over f ~nth ~src (e : Elems.t) x body =
  let r = f.p.r in
  let bound, bind =
    match src with
    | Some l -> (l ^ ".len()", fun i -> line (spf "let %s = %s[%s]" x l i))
    | None ->
        ( Pick.one r [ "n"; "4"; "n.min(3)" ],
          fun i -> line (spf "let %s = %s" x (e.make (spf "(%s ^ k)" i))) )
  in
  let i = fresh f "ix" in
  let step = line (spf "%s = %s +%% 1" i i) in
  let continues = List.exists (fun (_, l) -> Context.mentions "continue" l) in
  (* The first loop that makes the function's check makes it at least once more
     often than not, which proves the check of the loops after it. *)
  let form =
    if nth = 0 && f.same <> None && Pick.chance r 0.7 then 8
    else Pick.below r 10
  in
  match (src, form) with
  | Some l, (0 | 1 | 2 | 3 | 4 | 5) ->
      block_lines (spf "for %s in %s {" x l) body "}"
  | _, 6 ->
      line (spf "var %s = 0" i)
      @ block_lines (spf "while %s < %s {" i bound) (bind i @ step @ body) "}"
  | _, 7 ->
      line (spf "var %s = 0" i)
      @ block_lines "loop {"
          (line (spf "if %s >= %s { break }" i bound) @ bind i @ step @ body)
          "}"
  | None, 8 when not (continues body) ->
      line (spf "var %s = 0" i)
      @ block_lines "loop {"
          (bind i @ body @ step @ line (spf "if %s > 3 { break }" i))
          "}"
  | _ -> block_lines (spf "for %s in 0..%s {" i bound) (bind i @ body) "}"

(* A loop over the powers of two, for [body], that ends where the function's
   check holds, and panics by [overflow] where it never does, so that its end
   proves the check of the code after it. *)
let proving f (check : check) (e : Elems.t) x body =
  let i = fresh f "ix" in
  let bind = line (spf "let %s = %s" x (e.make (spf "(%s ^ k)" i))) in
  line (spf "var %s = 1" i)
  @ block_lines "loop {"
      (block_lines (spf "if %s < 9 {" i) (bind @ body) "}"
      @ line (spf "%s = %s * 2" i i)
      @ line (spf "if %s { break }" check.holds))
      "}"

(* An element of type [into] made from the element [x] of type [from], from
   [read] too if the loop reads something else. *)
let made f (from : Elems.t) (into : Elems.t) ?read x =
  let r = f.p.r in
  match read with
  | None when Pick.chance r 0.12 -> into.make "c"
  | Some v -> into.make (spf "(%s +%% %s)" (from.read x) v)
  | None when from.ty = into.ty && Pick.chance r 0.7 -> into.step r x
  | None -> into.make (from.read x)

(* The appends of a loop's body to [dst]: one, one that a condition guards,
   one in each branch, two, or one of a value that the body then reads. *)
let appends f ~nth (from : Elems.t) (dst : held) ?read x =
  let push ?read () = spf "%s.push(%s)" dst.name (made f from dst.e ?read x) in
  let v = from.read x in
  Pick.run f.p.r
    [
      (6, fun () -> line (push ?read ()));
      (3, fun () -> line (spf "if %s { %s }" (cond f v) (push ?read ())));
      ( 1,
        fun () ->
          line
            (spf "if %s { %s } else { %s }" (cond f v) (push ?read ()) (push ()))
      );
      (1, fun () -> line (push ?read ()) @ line (push ()));
      ( 2,
        fun () ->
          let y = fresh f "y" in
          line (spf "let %s: %s = %s" y dst.e.ty (made f from dst.e ?read x))
          @ line (spf "%s.push(%s)" dst.name y)
          @ mix ~nth f (dst.e.read y) );
    ]

(* A loop written out that fills [dst], and reads [read] in its body, or a
   variable that it alone reads and changes, which the turns of an outer loop
   carry from one to the next. *)
let written f ~nth ~src (from : Elems.t) dst read =
  let r = f.p.r in
  let x = fresh f "x" in
  let v = from.read x in
  let reads, read =
    match read with
    | Some v when Pick.chance r 0.5 -> (mix ~nth f v, None)
    | None when f.carries || Pick.chance r 0.35 ->
        let run = spf "run%d" nth in
        (line (spf "%s = %s +%% %s" run run v), Some run)
    | read -> ([], read)
  in
  let pushes = appends f ~nth from dst ?read x in
  match (src, f.same) with
  | None, Some check when Pick.chance r 0.3 ->
      proving f check from x (reads @ pushes)
  | _ ->
      let check = checked ~nth f in
      let first, last =
        if Pick.chance r 0.5 then (check, []) else ([], check)
      in
      let before = first @ asides f ~nth v in
      let after =
        if Pick.chance r 0.2 then
          if Pick.chance r 0.3 then mix ~nth f (dst.name ^ ".len()")
          else asides f ~nth v
        else []
      in
      over f ~nth ~src from x (before @ reads @ pushes @ last @ after)

(* The operations of the standard library that make a list of type [dst.e]
   from [src]. [test] and [value] are the closures' bodies. *)
let library f (src : held) (dst : held) read =
  let r = f.p.r in
  let v = src.e.read "x" in
  let test () =
    match read with
    | Some w when Pick.chance r 0.5 -> spf "|x| %s != %s" v w
    | _ -> spf "|x| %s" (cond f v)
  in
  let map = spf "map(|x| %s)" (made f src.e dst.e ?read "x") in
  let same = src.e.ty = dst.e.ty in
  let few = Pick.between r 0 4 in
  let kept =
    [
      spf "filter(%s)" (test ());
      spf "take_while(%s)" (test ());
      spf "skip_while(%s)" (test ());
      spf "take(%d)" few;
      spf "skip(%d)" few;
      "reversed()";
    ]
  in
  let steps =
    Pick.weighted r
      ([
         (6, map);
         (2, Pick.one r kept ^ "." ^ map);
         (1, spf "enumerate(0).map(|p| %s)" (dst.e.make "(p.0 ^ 1)"));
         ( 1,
           spf "filter_map(|x| if %s { Some(%s) } else { None })" (cond f v)
             (made f src.e dst.e "x") );
         (1, spf "flat_map(|x| [%s, %s])" (dst.e.make v) (dst.e.make "k"));
         ( 1,
           spf "scan(%s, |a, x| %s)" (dst.e.make "k")
             (dst.e.make (spf "(%s ^ %s)" (dst.e.read "a") v)) );
       ]
      @
      if same then [ (6, Pick.one r kept); (2, map ^ "." ^ Pick.one r kept) ]
      else [])
  in
  spf "%s.%s" src.name steps

(* What reads a list beside the loop that consumes it: the code between the
   loops, the integer that the second loop reads of it, and the code after,
   with the part of the function's value that it gives, if it gives one, and
   the integer that part holds. *)
type reading = {
  before : line list;
  inside : string option;
  after : line list;
  gives : (part * string) option;
}

let nothing = { before = []; inside = None; after = []; gives = None }

(* An integer that reads [l]. *)
let glance f (l : held) =
  let r = f.p.r in
  let i = Pick.between r 0 3 in
  let at0 = l.e.read (l.name ^ "[0]") in
  Pick.one r
    [
      l.name ^ ".len()";
      l.name ^ ".len()";
      spf "(if %s.is_empty() { 3 } else { %s })" l.name at0;
      spf "(if %d < %s.len() { %s } else { 5 })" i l.name
        (l.e.read (spf "%s[%d]" l.name i));
      spf "(match %s.get(%d) { Some(w) => %s, None => 5 })" l.name i
        (l.e.read "w");
      total l;
      spf "%s.fold(0, |a, w| a ^ %s)" l.name (l.e.read "w");
    ]

(* A part of the function's value made of [l], and the integer it holds. *)
let whole f (l : held) =
  let r = f.p.r in
  let list = spf "List<%s>" l.e.ty in
  Pick.one r
    [
      ({ ty = list; value = l.name; early = "[]" }, l.name ^ ".len()");
      ({ ty = list; value = l.name; early = "[]" }, total l);
      ( {
          ty = spf "Option<%s>" l.e.ty;
          value = spf "%s.get(%d)" l.name (Pick.between r 0 3);
          early = "None";
        },
        glance f l );
      ( {
          ty = spf "Held<%s>" l.e.ty;
          value = spf "Held { items: %s, n: h }" l.name;
          early = "Held { items: [], n: 0 }";
        },
        glance f l );
      ( {
          ty = "bool";
          value = spf "%s == [%s]" l.name (l.e.make "k");
          early = "false";
        },
        spf "(if %s == [%s] { 1 } else { 2 })" l.name (l.e.make "k") );
      (let v = glance f l in
       (int v, v));
    ]

(* Something that holds [l] before the loop that consumes it runs, and is
   read after. *)
let holder f (l : held) =
  let r = f.p.r in
  let z = fresh f "z" in
  let held = { l with name = z } in
  let bound text value =
    { nothing with before = line text; gives = Some value }
  in
  let number text v = bound text (int v, v) in
  Pick.run r
    [
      (3, fun () -> bound (spf "let %s = %s" z l.name) (whole f held));
      ( 2,
        fun () ->
          let more = line (spf "%s.push(%s)" z (l.e.make "n")) in
          let r' = bound (spf "var %s = %s" z l.name) (whole f held) in
          if Pick.chance r 0.5 then { r' with before = r'.before @ more }
          else { r' with after = more } );
      ( 2,
        fun () ->
          number
            (spf "let %s = |i: i64| if i < %s.len() { %s } else { 6 }" z l.name
               (l.e.read (l.name ^ "[i]")))
            (spf "%s(%d)" z (Pick.between r 0 3)) );
      ( 1,
        fun () ->
          let items = { l with name = z ^ ".items" } in
          bound
            (spf "let %s = Held { items: %s, n: c }" z l.name)
            (whole f items) );
      ( 1,
        fun () ->
          let first = { l with name = z ^ ".0" } in
          bound (spf "let %s = (%s, h)" z l.name) (whole f first) );
      ( 2,
        fun () ->
          bound
            (spf "let %s = turned_%s(%s, k)" z l.e.tag l.name)
            (whole f held) );
    ]

(* One way to read [l] again. *)
let again f (l : held) =
  Pick.run f.p.r
    [
      (4, fun () -> { nothing with gives = Some (whole f l) });
      (3, fun () -> { nothing with inside = Some (glance f l) });
      (2, fun () -> { nothing with before = mix f (glance f l) });
      (4, fun () -> holder f l);
      ( 1,
        fun () ->
          let more = line (spf "%s.push(%s)" l.name (l.e.make "k")) in
          { nothing with after = more; gives = Some (whole f l) } );
      ( 1,
        fun () ->
          {
            nothing with
            before = line (spf "%s.push(%s)" l.name (l.e.make "k"));
          } );
    ]

(* What reads [l] again, nothing for half of the lists, which are those that
   fusion can leave out. *)
let readings f l =
  let more = if f.carries then 0 else 1 in
  let n = Pick.weighted f.p.r [ (8, 0); (6 * more, 1); (2 * more, 2) ] in
  Pick.times n (fun () -> again f l)

(* The last loop of a chain, which reads [l] and gives a value. *)
let consumer f ~nth (l : held) read =
  let r = f.p.r in
  let x = fresh f "x" in
  let v = l.e.read x in
  let number text = ([], int text, text) in
  let option text =
    ( [],
      { ty = spf "Option<%s>" l.e.ty; value = text; early = "None" },
      spf "(match %s { Some(w) => %s, None => 8 })" text (l.e.read "w") )
  in
  let extra = Option.fold ~none:[] ~some:(mix ~nth f) read in
  let bool text =
    ( [],
      { ty = "bool"; value = text; early = "true" },
      spf "(if %s { 1 } else { 0 })" text )
  in
  let c = cond f v in
  let early w = if f.carries then 10 * w else w in
  Pick.run r
    [
      ( (if f.same = None then 9 else 40),
        fun () ->
          let z = fresh f "z" in
          let body =
            checked ~nth f @ asides f ~nth v @ extra
            @ line (spf "%s = %s *%% 10 +%% %s" z z v)
          in
          ( line (spf "var %s = k" z) @ over f ~nth ~src:(Some l.name) l.e x body,
            int z,
            z ) );
      ( (if f.same <> None then 9 else early 3),
        fun () ->
          let z = fresh f "z" in
          let found = line (spf "%s = %s" z v) @ line "break" in
          let body =
            checked ~nth f @ asides f ~nth v @ extra
            @ block_lines (spf "if %s {" c) found "}"
          in
          ( line (spf "var %s = 0" z) @ over f ~nth ~src:(Some l.name) l.e x body,
            int z,
            z ) );
      ( 4,
        fun () ->
          let value = Option.fold ~none:v ~some:(spf "(%s ^ %s)" v) read in
          number (spf "%s.fold(k, |a, %s| a *%% 7 +%% %s)" l.name x value) );
      (2, fun () -> number (spf "%s.fold(0, |a, %s| a + %s)" l.name x v));
      (1, fun () -> number (spf "%s.count(|%s| %s)" l.name x c));
      (early 2, fun () -> bool (spf "%s.any(|%s| %s)" l.name x c));
      (early 1, fun () -> bool (spf "%s.all(|%s| %s)" l.name x c));
      (early 2, fun () -> option (spf "%s.find(|%s| %s)" l.name x c));
    ]

(* The statement that declares [dst], holding [value]. *)
let declared f (dst : held) value =
  let typed = not (dst.e.ty = "i64" && Pick.chance f.p.r 0.5) in
  if typed then line (spf "var %s: List<%s> = %s" dst.name dst.e.ty value)
  else line (spf "var %s = %s" dst.name value)

(* What fills [dst] from [src], or from a range: the library's operation, or
   a loop. A list declared [outside] the turns of an outer loop is emptied at
   the start of each turn, or keeps growing. *)
let producer f ~nth ~outside (src : held option) from dst read =
  let r = f.p.r in
  match src with
  | Some l when Pick.chance r 0.35 ->
      let value = library f l dst read in
      if outside then line (spf "%s = %s" dst.name value)
      else declared f dst value
  | _ ->
      let start =
        if outside then
          Pick.weighted r
            [
              (3, []);
              (2, line (dst.name ^ " = []"));
              (1, line (dst.name ^ ".clear()"));
            ]
        else declared f dst (Pick.one r [ "[]"; "[]"; "List.new()" ])
      in
      let first =
        if Pick.chance r 0.1 then
          line (spf "%s.push(%s)" dst.name (dst.e.make "k"))
        else []
      in
      let name = Option.map (fun (l : held) -> l.name) src in
      start @ first @ written f ~nth ~src:name from dst read

(* The elements of a list. Loops that make strings or other values that are
   freed don't fuse, so numbers come more often, above all where the loops
   make one check that the first proves. *)
let element f =
  let r = f.p.r in
  let numbers = if f.same <> None || f.carries then 0.85 else 0.4 in
  if Pick.chance r numbers then Elems.number r else Elems.pick r

let first_inside rs = List.find_map (fun r -> r.inside) rs
let all_before rs = List.concat_map (fun r -> r.before) rs

(* The loops of a chain over [src], [left] of which fill a list, with the
   lists that they declare [outside] the turns, and what reads each again. *)
let rec stages f ~nth ~turns ~left src read =
  let r = f.p.r in
  let from = src.e in
  if left = 0 then
    let lines, part, held = consumer f ~nth src read in
    (lines, [], [ { nothing with gives = Some (part, held) } ])
  else
    let e = if Pick.chance r 0.6 then from else element f in
    let dst = named f (fresh f "l") e in
    let outside = turns && (not f.carries) && Pick.chance r 0.5 in
    let range =
      nth = 0 && Pick.chance r (if f.same = None then 0.25 else 0.7)
    in
    let between = if Pick.chance r 0.2 then checked f else [] in
    let made =
      producer f ~nth ~outside (if range then None else Some src) from dst read
    in
    let rs = readings f dst in
    let rest, outer, after =
      stages f ~nth:(nth + 1) ~turns ~left:(left - 1) dst (first_inside rs)
    in
    ( made @ between @ all_before rs @ rest,
      (if outside then dst :: outer else outer),
      rs @ after )

(* The function's lines after its loops: what reads the lists again, whose
   values are parts of the function's, or steps of its hash in the turns of an
   outer loop. *)
let finish f ~turns rs =
  List.concat_map
    (fun { after; gives; _ } ->
      after
      @
      match gives with
      | Some (part, held) when turns || List.length f.parts > 4 ->
          ignore part;
          mix f held
      | Some (part, _) ->
          add f part;
          []
      | None -> [])
    rs

let func p ~risky =
  let f = start p ~risky in
  let r = p.Context.r in
  let xs = named f "xs" (element f) in
  let turns = f.carries || Pick.chance r 0.5 in
  let left = Pick.weighted r [ (6, 1); (4, 2); (2, 3) ] in
  add f (int "h");
  let loops, outer, rs = stages f ~nth:0 ~turns ~left xs None in
  let body = loops @ finish f ~turns rs in
  let body =
    if turns then (
      let declared = List.concat_map (fun l -> declared f l "[]") outer in
      List.iter
        (fun l -> if Pick.chance r 0.5 then add f (fst (whole f l)))
        outer;
      declared @ block_lines "for _ in 0..3 {" body "}")
    else body
  in
  let fname = fresh f "chain" in
  let params = spf "xs: List<%s>" xs.e.ty in
  let lines = declaration f ~name:fname ~params body in
  { fname; from = xs.e; inout = None; f; lines }
