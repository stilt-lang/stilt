(* Views in the Lean model's calculus, as the reference interpreter holds them: a view is
   the part it reads, a [str] or a list, which the calculus's view gives a view type and
   [copy] gives back its own (views.what-view-is). Every other function of a view reads its part,
   so it is written as the same function of the part's type on the view's [copy]
   (views.functions-of-views). *)

open Model_json
open Model_types
open Model_ops

let view_item = { Hir.home = "std.view"; name = "View" }

let viewed t =
  match norm t with
  | Types.Con (i, [ v ]) when i = view_item -> Some v
  | _ -> None

let is_list t =
  match norm t with
  | Types.Con ({ home = "std.prelude"; name = "List" }, [ _ ]) -> true
  | _ -> false

(* [x.copy()] when [x] is a view: the viewed part, of the viewed type. *)
let copied (x : Tast.expr) =
  match viewed x.ty with
  | Some t ->
      let arg = { Tast.mode = Ast.Let; value = x } in
      {
        x with
        desc = Call (Member (view_item, "copy"), [], [ arg ], Types.empty_row);
        ty = t;
      }
  | None -> x

(* An expression whose operands are views, read through their parts: a [for] over [v], a
   splice of [v], [view.get(v, i)] and an operator on views, each of which reads the viewed part as the same
   form of the part's type does (views.functions-of-views, views.for-over-view). [v[i]] is a
   form of the calculus of its own ([index]). *)
let desugar (e : Tast.expr) =
  let splice = function
    | Tast.Splice (x, spec) -> Tast.Splice (copied x, spec)
    | s -> s
  in
  match e.desc with
  | For (p, Iter it, b) when viewed it.ty <> None ->
      { e with desc = For (p, Iter (copied it), b) }
  | Interpolated segs -> { e with desc = Interpolated (List.map splice segs) }
  | Call (Function { home = "std.view"; name = "get" }, ts, v :: rest, r) ->
      let part = { v with value = copied v.value } in
      let list = { Hir.home = "std.prelude"; name = "List" } in
      { e with desc = Call (Member (list, "get"), ts, part :: rest, r) }
  | Binary (b, x, y) when viewed x.ty <> None ->
      { e with desc = Binary (b, copied x, copied y) }
  | _ -> e

(* A function of a view, of the part's type [t]: [len] and [is_empty] of a [str] or a
   list. *)
let of_part t name operands =
  if is_list t then op (tag "list" [ Str name ]) operands
  else op (Str name) operands

(* A view of its operands, the source first: the calculus's form of [View.of], [View.all]
   and [v.view] (views.making-view). *)
let view operands = tag "view" [ Arr operands ]

(* A call [e] of a function of [impl<T> View<T>]: [View.of(source, start, end)],
   [View.all(source)] and [v.view(start, end)], the calculus's view, [len], [is_empty]
   and [copy] (views.functions-of-views). *)
let call ~expr (e : Tast.expr) name (args : Tast.arg list) =
  let values = List.map (fun (a : Tast.arg) -> expr a.value) args in
  let part () =
    match args with
    | a :: _ -> (
        match viewed a.value.ty with
        | Some t -> t
        | None -> outside "a function of a view")
    | [] -> outside "a function of a view"
  in
  let copy v = op (Str "copy") [ v ] in
  match (name, values, viewed e.ty) with
  | "of", [ s; a; b ], Some _ -> view [ s; a; b ]
  | "all", [ s ], Some _ -> view [ s ]
  | "view", [ v; a; b ], _ -> view [ v; a; b ]
  | "len", [ v ], _ -> of_part (part ()) "len" [ copy v ]
  | "is_empty", [ v ], _ -> of_part (part ()) "isEmpty" [ copy v ]
  | "copy", [ v ], _ -> copy v
  | _ -> outside "the function std.view.View.%s" name

(* [v[i]] on a [View<List<U>>]: the calculus's form whose meaning reads the element [i] of the
   viewed part, panicking with [bounds] as [xs[i]] does (expressions.indexing and
   views.functions-of-views). *)
let index v i = tag "viewIndex" [ v; i ]
