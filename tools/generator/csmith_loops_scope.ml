(* What the statements of {!Csmith_loops_writes} name: the variables that hold
   lists, the places of those lists, and the integers in scope. *)

open Code
open Csmith_loops_parts
module Elems = Csmith_loops_elems
module Holders = Csmith_loops_holders

(* A list that can change: its place, the variable that holds it, and the
   condition for the place to exist. *)
type place = { at : string; root : string; guard : string option }

type scope = {
  holders : (string * Holders.t) list;
      (** The variables that hold lists that can change. *)
  lets : string list;  (** Lists that can't change. *)
  grids : string list;  (** Variables that hold lists of lists. *)
  counters : string list;  (** Integers that are never negative. *)
  values : string list;  (** Small integers. *)
  calls : string list;  (** Calls of closures, each an integer. *)
  frozen : string list;  (** Variables that a loop reads (modes.law). *)
  loop : bool;
  long : bool;  (** In a loop as long as a list, where appends are capped. *)
}

type cx = { f : t; e : Elems.t }

let r cx = cx.f.p.r
let one cx xs = Pick.one (r cx) xs

let guarded guard lines =
  match guard with
  | None -> lines
  | Some c -> block_lines (spf "if %s {" c) lines "}"

let free sc root = not (List.mem root sc.frozen)

let index cx sc =
  match sc.counters with
  | _ :: _ when Pick.chance (r cx) 0.75 -> one cx sc.counters
  | _ -> string_of_int (Pick.below (r cx) 5)

(* The place of one of a variable's lists, whose index the program computes if
   it has one. *)
let place cx sc (root, (h : Holders.t)) =
  { at = root ^ (one cx h.paths) (index cx sc); root; guard = None }

(* A list that can change here, and the code that [use] makes of it. *)
let change cx sc use =
  let holders = List.filter (fun (root, _) -> free sc root) sc.holders in
  let grids = List.filter (free sc) sc.grids in
  match (holders, grids) with
  | [], [] -> mix cx.f "c"
  | _, _ :: _ when holders = [] || Pick.chance (r cx) 0.3 ->
      let g = one cx grids and i = one cx ("0" :: sc.counters) in
      let guard = Some (spf "%s < %s.len()" i g) in
      guarded guard (use { at = spf "%s[%s]" g i; root = g; guard })
  | _ -> use (place cx sc (one cx holders))

(* The name or place of a list, to read. *)
let source cx sc =
  let rows = List.map (spf "(%s.get(0) else [])") sc.grids in
  let places = List.map (fun h -> (place cx sc h).at) sc.holders in
  one cx (places @ places @ sc.lets @ rows)

let value cx sc =
  let r = r cx in
  match Pick.below r 4 with
  | 0 -> string_of_int (Pick.between r 0 9)
  | 1 -> spf "(%s ^ %d)" (one cx sc.values) (Pick.between r 1 9)
  | _ -> one cx sc.values

(* The value of a list, for a variable or a place to hold: another's, more
   often than one made here. *)
let lists cx sc =
  let r = r cx in
  let src = source cx sc in
  let v = value cx sc in
  Pick.weighted r
    [
      (12, src);
      (1, "[]");
      (1, spf "[%s]" (cx.e.make v));
      (1, spf "List.repeat(%s, %d)" (cx.e.make v) (Pick.between r 0 9));
      (1, spf "%s.take(%d)" src (Pick.between r 0 4));
      (1, spf "%s.concat(%s).take(20)" src (source cx sc));
      (1, spf "%s.map(|x| %s)" src (cx.e.step r "x"));
      (1, spf "turned_%s(%s, %s)" cx.e.tag src v);
    ]
