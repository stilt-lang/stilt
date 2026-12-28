(* The accessors of [std.meta] and the bound tests as the code that they stand for at an
   instance of a function, whose types are all known (meta.shape-accessors, meta.building and
   meta.bound-tests). Model_shapes says what stands for a shape and its accessors. *)

open Model_types
open Model_forms
open Model_shapes
module S = Meta_shapes

(* {1 Accessors (meta.shape-accessors)} *)

let args_let = List.map (fun value -> { Tast.mode = Ast.Let; value })

let member e owner name targs args ty =
  let owner = { Hir.home = "std.prelude"; name = owner } in
  let callee = Tast.Member (owner, name) in
  at e (Call (callee, targs, args_let args, Types.empty_row)) ty

let some (e : Tast.expr) x =
  at e (Construct (Types.prelude_item "Some", [], [ x ])) e.ty

let none (e : Tast.expr) =
  at e (Construct (Types.prelude_item "None", [], [])) e.ty

(* [x] bound to a name that [body] reads. *)
let let_ (e : Tast.expr) what (x : Tast.expr) body =
  let v = { Hir.id = -1; name = temp what e.loc; loc = e.loc } in
  let pattern = { Tast.pat = P_bind v; pty = x.ty; ploc = e.loc } in
  let binding = { Tast.pattern; written = None; value = x; otherwise = None } in
  let body : Tast.expr = body (at x (Local v) x.ty) in
  at e
    (Block
       [ { stmt = Let binding; at = e.loc }; { stmt = Expr body; at = e.loc } ])
    e.ty

let shown e x = at e (Interpolated [ Splice (x, None) ]) str

(* An integer's text, and the integer that a text writes as [text] would write it. *)
let integer (e : Tast.expr) name t args =
  match (name, args) with
  | "text", [ _; x ] -> shown e x
  | "parse", [ _; text ] ->
      let kind =
        match int_kind t with
        | Some k -> k
        | None -> outside "an integer's shape"
      in
      let_ e "text" text (fun s ->
          let v = { Hir.id = -1; name = temp "parsed" e.loc; loc = e.loc } in
          let x = at e (Local v) t in
          let bind = { Tast.pat = P_bind v; pty = t; ploc = e.loc } in
          let pat = Tast.P_variant (Types.prelude_item "Some", [ bind ]) in
          let arm pat guard body : Tast.arm =
            let pattern = { Tast.pat; pty = e.ty; ploc = e.loc } in
            { pattern; guard; because = false; body }
          in
          let same = at e (Binary (Eq, shown e x, s)) bool in
          let read = member e "str" ("to_" ^ kind) [] [ s ] e.ty in
          at e
            (Match
               ( read,
                 [ arm pat (Some same) (some e x); arm P_wild None (none e) ] ))
            e.ty)
  | _ -> outside "the function std.meta.Integer.%s" name

(* A value as a value of the shape's own type, and back: an [f32] as an [f64], a set as its
   elements, a map as its entries, and any other itself. *)
let convert cx e name t args =
  match (name, case_of cx t, args) with
  | "get", Leaf "Float", [ _; x ] when float_kind t = Some "f32" ->
      member e "f32" "to_f64" [] [ x ] e.ty
  | "make", Leaf "Float", [ _; x ] when float_kind t = Some "f32" ->
      member e "f64" "to_f32" [] [ x ] e.ty
  | "get", Holds ("Set", ts), [ _; x ] -> member e "Set" "to_list" ts [ x ] e.ty
  | "get", Holds ("Map", ts), [ _; x ] -> member e "Map" "entries" ts [ x ] e.ty
  | "make", Holds ("Set", ts), [ _; x ] ->
      member e "Set" "from_list" ts [ x ] e.ty
  | "make", Holds ("Map", ts), [ _; x ] ->
      member e "Map" "from_entries" ts [ x ] e.ty
  | ("get" | "make"), _, [ _; x ] -> x
  | _ -> outside "the function std.meta.Convert.%s" name

(* An array's elements as a list, the array of a list of its size, and that size. *)
let sized (e : Tast.expr) name t args =
  match (name, norm t, args) with
  | "get", Con (i, targs), [ _; x ] ->
      let callee = Tast.Member (i, "to_list") in
      at e (Call (callee, targs, args_let [ x ], Types.empty_row)) e.ty
  | "make", Con (i, targs), [ _; xs ] ->
      let callee = Tast.Function { i with name = "from_list" } in
      at e (Call (callee, targs, args_let [ xs ], Types.empty_row)) e.ty
  | "len", Con (_, [ _; Value n ]), [ _ ] -> at e (Int n) i64
  | _ -> outside "the function std.meta.Sized.%s" name

(* The code of an accessor of the field or the case [x], which [body] gives at a position: at
   its own when it is known, and otherwise at each whose type is the token's, [part]. *)
let positioned e (x : Tast.expr) types part body =
  match x.desc with
  | Int i -> body (int_of_string i)
  | _ ->
      let same i t =
        if Env_signatures.equal_list [ t ] [ part ] then Some i else None
      in
      let is = List.filter_map Fun.id (List.mapi same types) in
      by_position e x is body

let field cx (e : Tast.expr) name t part args =
  let fields = fields_of cx t in
  let at_each x = positioned e x (List.map snd fields) part in
  match (name, args) with
  | "name", [ x ] ->
      at_each x (fun i -> at e (Str (fst (List.nth fields i))) str)
  | "index", [ x ] -> at e x.Tast.desc i64
  | "get", [ x; value ] ->
      at_each x (fun i ->
          let desc =
            match norm t with
            | Tuple _ -> Tast.Tuple_field (value, i)
            | _ -> Field (value, fst (List.nth fields i))
          in
          at e desc e.ty)
  | _ -> outside "the function std.meta.Field.%s" name

(* The payload of a variant, as a tuple, when a value is one. *)
let payload_of cx (e : Tast.expr) t (item, types) value =
  let var i = { Hir.id = -1 - i; name = temp "payload" e.loc; loc = e.loc } in
  let bind i pty = { Tast.pat = P_bind (var i); pty; ploc = e.loc } in
  let read i pty = at e (Local (var i)) pty in
  let arm pat body : Tast.arm =
    let pattern = { Tast.pat; pty = t; ploc = e.loc } in
    { pattern; guard = None; because = false; body }
  in
  let payload = at e (Tuple (List.mapi read types)) (Types.Tuple types) in
  let taken = arm (P_variant (item, List.mapi bind types)) (some e payload) in
  let others =
    if List.length (variants_of cx t) > 1 then [ arm P_wild (none e) ] else []
  in
  at e (Match (value, taken :: others)) e.ty

let case cx (e : Tast.expr) name t part args =
  let variants = variants_of cx t in
  let types = List.map (fun (_, ts) -> Types.Tuple ts) variants in
  let at_each x = positioned e x types part in
  match (name, args) with
  | "name", [ x ] ->
      at_each x (fun i -> at e (Str (fst (List.nth variants i)).name) str)
  | "index", [ x ] -> at e x.Tast.desc i64
  | "get", [ x; value ] ->
      at_each x (fun i -> payload_of cx e t (List.nth variants i) value)
  | "make", [ x; payload ] ->
      let_ e "payload" payload (fun p ->
          at_each x (fun i ->
              let item, ts = List.nth variants i in
              let part j ty = at e (Tuple_field (p, j)) ty in
              at e (Construct (item, [], List.mapi part ts)) e.ty))
  | _ -> outside "the function std.meta.Case.%s" name

(* The value whose fields hold what [f] gives each, called on each in order
   (meta.building). *)
let build cx (e : Tast.expr) t (f : Tast.expr) =
  let give i (name, ty) =
    let token = at e (Int (string_of_int i)) (Meta.ty "Field" [ t; ty ]) in
    let f =
      match f.desc with
      | Generalize ([ v ], g) -> put_expr { nothing with types = [ (v, ty) ] } g
      | _ -> outside "a function as a value"
    in
    let f =
      match f.desc with
      | Closure (([ p ] as ps), written, body) when p.pat <> P_wild ->
          let bound = { nothing with tokens = named p token.desc } in
          { f with desc = Closure (ps, written, put_expr bound body) }
      | _ -> f
    in
    (name, at e (Call_value (f, args_let [ token ])) ty)
  in
  let values = List.mapi give (fields_of cx t) in
  let desc =
    match norm t with
    | Types.Tuple _ -> Tast.Tuple (List.map snd values)
    | Con (i, args) -> Record (i, args, values)
    | _ -> Record (Types.anonymous, [], values)
  in
  at e desc e.ty

let accessor cx (e : Tast.expr) owner name targs (args : Tast.arg list) =
  let args = List.map (fun (a : Tast.arg) -> a.value) args in
  (match args with
  | { desc = Local _ | Int _ | Tuple [] | Reflect _; _ } :: _ -> ()
  | _ -> outside "an accessor that other code computes");
  let count n = at e (Int (string_of_int n)) i64 in
  match (owner, name, targs, args) with
  | "Integer", _, t :: _, _ -> integer e name t args
  | "Convert", _, t :: _, _ -> convert cx e name t args
  | "Sized", _, t :: _, _ -> sized e name t args
  | "Fields", "len", t :: _, _ -> count (List.length (fields_of cx t))
  | "Cases", "len", t :: _, _ -> count (List.length (variants_of cx t))
  | "Fields", "build", t :: _, [ _; f ] -> build cx e t f
  | "Field", _, [ t; part ], _ -> field cx e name t part args
  | "Case", _, [ t; part ], _ -> case cx e name t part args
  | _ -> outside "the function std.meta.%s.%s" owner name

(* {1 Bound tests} *)

(* Whether a type has an impl of each bound, with its arguments (meta.bound-tests). *)
let implements cx t (bounds : Types.bound list) =
  List.for_all
    (fun (b : Types.bound) ->
      Env.implements cx.env [] t b.trait = Env.Yes
      && (b.args = []
         ||
         match Env.trait_args cx.env [] t b.trait with
         | Some args -> Env_signatures.equal_list args b.args
         | None -> false))
    bounds

(* What a condition made of bound tests is, when they decide it. Code that such a condition
   guards may only have a meaning at a type that passes it. *)
let rec decided cx (c : Tast.expr) =
  match c.desc with
  | Reflect (Implements (t, bounds)) -> Some (implements cx t bounds)
  | Comptime c -> decided cx c
  | Unary (Not, c) -> Option.map not (decided cx c)
  | Binary (And, a, b) -> (
      match (decided cx a, decided cx b) with
      | Some false, _ -> Some false
      | Some true, b -> b
      | None, _ -> None)
  | Binary (Or, a, b) -> (
      match (decided cx a, decided cx b) with
      | Some true, _ -> Some true
      | Some false, b -> b
      | None, _ -> None)
  | _ -> None

(* {1 The code that reflection stands for} *)

let rec desugar cx (e : Tast.expr) =
  let again = function Some e -> desugar cx e | None -> e in
  match e.desc with
  | Match (x, arms) -> again (matched cx e x arms)
  | If_let (p, x, b, o) -> again (if_let cx e p x b o)
  | If (c, b, o) -> (
      match (decided cx c, o) with
      | Some true, _ -> at e (Block b) e.ty
      | Some false, Some o -> desugar cx o
      | Some false, None -> at e (Tuple []) unit
      | None, _ -> e)
  | For (p, Iter it, b) -> (
      match meta it.ty with
      | Some ((("Fields" | "Cases") as name), [ t ]) -> loop cx e p name t b
      | _ -> e)
  (* macros.quote: a quote evaluates its splices, from left to right. *)
  | Quote q ->
      let run (s : Tast.splice) = { Tast.stmt = Expr s.value; at = s.at } in
      let made = { Tast.stmt = Expr (at e (Tuple []) unit); at = e.loc } in
      at e (Block (List.map run q.splices @ [ made ])) e.ty
  | Call (Function { home = "std.meta"; name = "fresh" }, _, [ x ], _)
  | Call (Member ({ home = "std.meta"; name = "Name" }, "text"), _, [ x ], _) ->
      { x.value with ty = str }
  | Call (Member (owner, name), targs, args, _) when Meta.is_meta owner ->
      desugar cx (accessor cx e owner.name name targs args)
  | Reflect (Shape_of _) -> at e (Tuple []) e.ty
  | Reflect (Name_of t) -> at e (Str (S.describe t)) e.ty
  | Reflect (Implements (t, bounds)) ->
      at e (Bool (implements cx t bounds)) e.ty
  | Int _ when is_position e.ty -> at e e.desc i64
  | _ -> e
