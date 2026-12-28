(* What runs after a [resume], in an operation's body of a handler that takes
   control. The body resumes at most once on each path
   (handlers.resume-at-most-once): never in a loop, a spread or a closure
   literal, never twice in sequence, never in a branch after another branch
   that resumed, and never in an arm of a [catch] whose operand may raise after
   it resumed. *)

open Tast

let message =
  "this may resume a second time, but a handler resumes at most once on each \
   path, so that no continuation is copied"

(* Every [resume] in [e], outside the handler literals in it, whose own
   operations [errors] checks. *)
let rec resumes acc (e : expr) =
  match e.desc with
  | Resume x ->
      Option.fold ~none:(e.loc :: acc) ~some:(resumes (e.loc :: acc)) x
  | Handler _ -> acc
  | _ -> List.fold_left resumes acc (Walk.children e)

(* What following an operation's body in evaluation order finds: each [resume]
   that may run a second time, and whether the operand of the innermost [catch]
   around, or the body, may raise after a [resume]. *)
type found = { mutable again : Ast.loc list; mutable late : bool }

(* Whether [e] raises once its parts are evaluated: a [raise], or a call whose
   row does. The error type causes no error (errors.error-type). *)
let raises (e : expr) =
  let error =
    match e.desc with
    | Raise x -> Some x.ty
    | _ ->
        Option.bind (Marking.callee_row e) (fun row ->
            (Types.row_contents row).raise)
  in
  match Option.map Types.resolve error with
  | None | Some Error -> false
  | Some _ -> true

(* [follow found resumed e] follows [e] in evaluation order and tells whether
   a path through it may have resumed by its end, given [resumed] before it. A
   [return], [break], [continue] or [raise] ends its path. *)
let rec follow found resumed (e : expr) =
  let go = follow found in
  match e.desc with
  | Resume x ->
      if Option.fold ~none:resumed ~some:(go resumed) x then
        found.again <- e.loc :: found.again;
      true
  | Handler _ -> resumed
  | Closure _ ->
      found.again <- resumes found.again e;
      resumed
  | Loop _ | While _ | For _ | Spread _ ->
      (* A [resume] in a loop or a spread may run twice, and what follows
         either runs after it. *)
      let held = resumes [] e in
      found.again <- held @ found.again;
      ignore (parts found resumed e);
      resumed || held <> []
  | If (c, b, alt) | If_let (_, c, b, alt) ->
      let r = go resumed c in
      let taken = block found r b in
      let other = Option.fold ~none:r ~some:(go r) alt in
      taken || other
  | Match (s, arms) ->
      let r = go resumed s in
      branches found r arms || r
  | Try (s, Some { arms; _ }) ->
      let around = found.late in
      found.late <- false;
      let r = go resumed s in
      let late = found.late in
      found.late <- around;
      branches found (resumed || late) arms || r
  | Else (a, b) | Binary ((And | Or), a, b) ->
      (* The right operand is followed whether or not the left one resumed, so
         that its [resume]s are reported. *)
      let r = go resumed a in
      go r b || r
  | Return _ | Break | Continue ->
      ignore (parts found resumed e);
      false
  | _ -> (
      let r = parts found resumed e in
      if r && raises e then found.late <- true;
      match e.desc with Raise _ -> false | _ -> r)

(* What [e] holds, in sequence. *)
and parts found resumed e =
  List.fold_left
    (fun r (p : Walk.part) ->
      match p with Expr x -> follow found r x | Block b -> block found r b)
    resumed (Walk.parts e)

and block found resumed b =
  List.fold_left
    (fun r (s : stmt) ->
      match s.stmt with
      | Let b | Var b ->
          (* patterns.let-else: the [else] leaves the block, so what follows
             runs after the value alone. *)
          let r = follow found r b.value in
          Option.iter (fun x -> ignore (follow found r x)) b.otherwise;
          r
      | _ -> List.fold_left (follow found) r (Walk.stmt_exprs s))
    resumed b

(* The arms of a [match] or a [catch], each a path of its own. *)
and branches found resumed arms =
  List.fold_left
    (fun any (a : arm) ->
      let guarded =
        Option.fold ~none:resumed ~some:(follow found resumed) a.guard
      in
      follow found guarded a.body || any)
    false arms

(* The [resume]s of a body that may run a second time, in source order. *)
let errors ~file block =
  let found = { again = []; late = false } in
  Walk.iter_block
    (fun (e : expr) ->
      match e.desc with
      | Handler { control = true; ops; _ } ->
          List.iter
            (fun (_, (op : expr)) ->
              match op.desc with
              | Closure (_, _, body) -> ignore (follow found false body)
              | _ -> ())
            ops
      | _ -> ())
    block;
  List.sort_uniq compare found.again
  |> List.map (fun loc -> Diagnostic.at ~file Code.e0514 loc message)
