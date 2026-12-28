(* Spreads at an instance of a function, whose packs are known tuples: [..e] is one [e] for
   each element of its pack, in order, with each pack tuple that it names its element there
   and the pack that element's type (variadics.spread-expressions). *)

open Model_types

(* The copies of a spread's body, for the elements that [types] gives its pack. A pack tuple's
   name stands for its element in the body, so it becomes another name first, and that one
   the element of the tuple. *)
let copies types (s : Tast.spread) =
  let pack =
    match norm s.pack with Param v -> v | _ -> outside "a spread of no pack"
  in
  let elements =
    match Option.map norm (List.assoc_opt pack types) with
    | Some (Tuple ts) -> ts
    | _ -> outside "a spread of an unknown pack"
  in
  let replaced (f : Hir.var -> Tast.expr -> Tast.expr) t e =
    let node (e : Tast.expr) = match e.desc with Local v -> f v e | _ -> e in
    let types = match t with Some t -> [ (pack, t) ] | None -> [] in
    let b =
      Check_zonk.map_block ~node ~ty:(Types.subst types [])
        ~row:(Types.subst_row types [])
        [ { Tast.stmt = Expr e; at = e.Tast.loc } ]
    in
    match b with [ { stmt = Expr e; _ } ] -> e | _ -> e
  in
  let other (v : Hir.var) = { v with name = v.name ^ " element" } in
  let hidden v (e : Tast.expr) =
    if List.mem v s.tuples then
      { e with desc = Local { (other v) with id = -v.id } }
    else e
  in
  let body = replaced hidden None s.body in
  let one i t =
    let read v (e : Tast.expr) =
      match List.find_opt (fun (w : Hir.var) -> -w.id = v.Hir.id) s.tuples with
      | None -> e
      | Some w ->
          let at t = Types.subst [ (pack, t) ] [] e.ty in
          let whole = Types.Tuple (List.map at elements) in
          {
            e with
            desc = Tuple_field ({ e with desc = Local w; ty = whole }, i);
          }
    in
    replaced read (Some t) body
  in
  List.mapi one elements

(* An expression whose elements or arguments hold spreads, with the copies of each in its
   place. *)
let expand types (e : Tast.expr) =
  let spread (x : Tast.expr) =
    match x.desc with Spread s -> Some (copies types s) | _ -> None
  in
  let elements =
    List.concat_map (fun x -> Option.value (spread x) ~default:[ x ])
  in
  let args =
    List.concat_map (fun (a : Tast.arg) ->
        match spread a.value with
        | Some xs -> List.map (fun value -> { a with Tast.value }) xs
        | None -> [ a ])
  in
  match e.desc with
  | Tuple es -> { e with desc = Tuple (elements es) }
  | List es -> { e with desc = List (elements es) }
  | Call (c, ts, xs, r) -> { e with desc = Call (c, ts, args xs, r) }
  | Call_value (f, xs) -> { e with desc = Call_value (f, args xs) }
  | _ -> e
