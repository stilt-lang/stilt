(* Programs of loops over lists, on which an optimiser goes wrong, for
   comparing release builds with the reference interpreter. *)

open Code
open Csmith_loops_parts
module Elems = Csmith_loops_elems

(* A list of [n] elements, made from integers that the compiler can't know,
   since [k0] comes from the program's arguments. *)
let made r (e : Elems.t) n =
  let i = spf "((i *%% %d +%% k0) %% 50)" (Pick.between r 1 40) in
  spf "List.generate(%d, |i| %s)" n (e.make i)

(* The lines that call [g] with lists of [n] elements and print what it
   returns, and leaves in its [inout] argument, which another name may hold.
   [traps] gives the arguments of a risky function, from its list's name. *)
let call r g ~n ~traps =
  let list = spf "List<%s>" g.from.Elems.ty in
  let xs = line (spf "let xs: %s = %s" list (made r g.from n)) in
  let few = Pick.between r 0 4 in
  let args rest = spf "%s(%s, k0, %d%s)" g.fname rest few traps in
  match g.inout with
  | None -> xs @ line (spf "print(\"%s {%s}\")" g.fname (args "xs"))
  | Some h ->
      let one () = Pick.one r [ "xs"; made r g.from (Pick.between r 0 6) ] in
      let q = h.Csmith_loops_holders.value one in
      xs
      @ line (spf "var q: %s = %s" (h.ty g.from.ty) q)
      @ line (spf "let kept = %s" (Pick.one r [ "q"; "xs" ]))
      @ line (spf "let got = %s" (args "xs, inout q"))
      @ line (spf "print(\"%s {got} {q} {kept}\")" g.fname)

let safe = ", [3, 1, 2], -999, -999, 1"

(* The function that calls [g] with a list of several elements, with an empty
   one, and with one of one, and so with no trap that panics. *)
let calls p g =
  let r = p.Context.r in
  let traps = if g.f.risky then safe else "" in
  let sizes =
    [ Pick.between r 2 7 ]
    @ (if Pick.chance r 0.4 then [ 0 ] else [])
    @ if Pick.chance r 0.3 then [ 1 ] else []
  in
  block_lines
    (spf "fn run_%s(k0: i64) / io {" g.fname)
    (List.concat_map (fun n -> block_lines "{" (call r g ~n ~traps) "}") sizes)
    "}"

(* The function that calls the risky function [g] with arguments that make a
   trap panic, of the first loop, the second or both, if its code reaches
   one. *)
let trapped p g =
  let r = p.Context.r in
  let n = Pick.between r 3 7 in
  let nth () = Pick.between r 1 (min 4 n) in
  let first =
    if g.f.counted then string_of_int (nth ())
    else g.from.read (spf "xs[%d]" (Pick.below r n))
  in
  let t1 = if Pick.chance r 0.7 then first else "-999" in
  let t2 = if Pick.chance r 0.7 then string_of_int (nth ()) else "-999" in
  let at =
    match g.f.same with
    | Some check when Pick.chance r 0.8 -> Pick.weighted r check.fails
    | _ ->
        Pick.weighted r [ (3, "0"); (1, "3"); (1, "-1"); (1, "1000000000000") ]
  in
  let traps = spf ", [k0, 1, 2], %s, %s, %s" t1 t2 at in
  block_lines
    (spf "fn trap_%s(k0: i64) / io {" g.fname)
    (call r g ~n ~traps) "}"

(* How many functions of each kind a program has. *)
let chains = 11
let writes = 9
let walks = 6
let values = 2
let risky = 8

(* [main] calls every function, then the risky ones with arguments that make
   them panic, starting at the one whose number is the program's first
   argument, until one does. *)
let main p ~safe ~traps =
  let first = Pick.below p.Context.r (List.length traps) in
  block_lines "fn main() / io {"
    (line (spf "let first = (cli.arg(0) else \"\").to_i64() else %d" first)
    @ line "let k0 = (cli.arg(1) else \"\").to_i64() else 3"
    @ List.concat_map (fun g -> line (spf "run_%s(k0)" g.fname)) safe
    @ List.concat
        (List.mapi
           (fun i g -> line (spf "if first <= %d { trap_%s(k0) }" i g.fname))
           traps)
    @ line "print(\"end\")")
    "}"

(* The functions that [main] calls, and among them those whose calls panic when
   their arguments ask for it. *)
let functions p =
  let times n func = Pick.times n (fun () -> func p ~risky:false) in
  let chains = times chains Csmith_loops_chains.func in
  let writes = times writes Csmith_loops_writes.func in
  let walks = times walks Csmith_loops_walks.func in
  let values = Pick.times values (fun () -> Csmith_loops_values.func p) in
  let traps =
    Pick.times risky (fun () ->
        let func =
          Pick.weighted p.Context.r
            [
              (5, Csmith_loops_chains.func);
              (2, Csmith_loops_writes.func);
              (2, Csmith_loops_walks.func);
            ]
        in
        func p ~risky:true)
  in
  (chains @ writes @ walks @ values @ traps, traps)

(* The types of the elements that the functions name, each once. *)
let elems all =
  List.fold_left
    (fun known (e : Elems.t) ->
      if List.exists (fun (k : Elems.t) -> k.tag = e.tag) known then known
      else known @ [ e ])
    []
    (List.concat_map (fun g -> g.f.elems) all)

let program seed =
  let r = Pick.make (Hashtbl.hash (seed, "loops")) in
  let p =
    {
      Context.r;
      decls = [];
      fns = [];
      count = 0;
      fault = Context.fault;
      fault_variants = [];
      panics = false;
      capped = false;
      marks = Some (Pick.marks ~first:1_000 seed);
    }
  in
  let all, traps = functions p in
  let items =
    Elems.decls @ Csmith_loops_holders.decls @ Csmith_loops_values.types
    @ shared
    @ Csmith_loops_holders.helpers p
    @ Csmith_loops_values.helpers p
    @ List.concat_map (helpers p) (elems all)
    @ List.map (fun g -> g.lines) all
    @ List.map (calls p) all
    @ List.map (trapped p) traps
    @ [ main p ~safe:all ~traps ]
  in
  let uses =
    List.concat_map (fun m -> line ("use std." ^ m)) [ "array"; "cli"; "view" ]
  in
  String.concat "\n" (List.map render (uses :: items))
