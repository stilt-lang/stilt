(* A shape at an instance of a function, whose types are all known: the arm of a [match] that
   the type's shape takes, and the loops over fields and cases. A shape's accessors are
   tokens, as in the reference interpreter: a field or a case is its position, an [i64], and
   every other one is [()] (meta.shapes, meta.fields and meta.variant-cases). *)

open Model_types
open Model_forms
module S = Meta_shapes

let i64 = prelude_ty "i64"
let str = prelude_ty "str"
let bool = prelude_ty "bool"
let unit = Types.Tuple []
let at (e : Tast.expr) desc ty = { e with desc; ty }

(* The type of [std.meta] that [t] is, with its arguments. *)
let meta t =
  match norm t with
  | Types.Con (i, args) when Meta.is_meta i -> Some (i.name, args)
  | _ -> None

let is_shape t = match meta t with Some ("Shape", _) -> true | _ -> false

let is_position t =
  match meta t with Some (("Field" | "Case"), _) -> true | _ -> false

let case_of cx t =
  match S.case_of cx.env t with
  | Some c -> c
  | None -> outside "a type without a shape"

let fields_of cx t =
  match case_of cx t with Fields (_, fs) -> fs | _ -> outside "fields"

let variants_of cx t =
  match case_of cx t with Cases vs -> vs | _ -> outside "variants"

(* {1 What an arm binds} *)

(* The names an arm or a loop binds, with their tokens, and its fresh types with the types
   that they stand for there (meta.fresh-types). *)
type bound = {
  tokens : (Hir.var * Tast.expr) list;
  types : (Hir.var * Types.ty) list;
}

let nothing = { tokens = []; types = [] }
let both a b = { tokens = a.tokens @ b.tokens; types = a.types @ b.types }

(* The types that the fresh types in [pattern] stand for in [t]. *)
let fresh_in pattern t =
  Eval_targets.matching pattern t []
  |> List.filter (fun (v, _) -> Meta.is_fresh v)

(* A pattern's name bound to a token. *)
let named (p : Tast.pattern) desc =
  match p.pat with
  | P_wild -> []
  | P_bind v -> [ (v, { Tast.desc; ty = p.pty; loc = p.ploc }) ]
  | _ -> outside "a pattern of an accessor"

(* A block with each name replaced by its token and each fresh type by its type. *)
let put bound (b : Tast.block) =
  let node (e : Tast.expr) =
    match e.desc with
    | Local v -> (
        match List.assoc_opt v bound.tokens with
        | Some t -> { t with loc = e.loc }
        | None -> e)
    | _ -> e
  in
  Check_zonk.map_block ~node
    ~ty:(Types.subst bound.types [])
    ~row:(Types.subst_row bound.types [])
    b

let put_expr bound (e : Tast.expr) =
  match put bound [ { stmt = Expr e; at = e.loc } ] with
  | [ { stmt = Expr e; _ } ] -> e
  | _ -> e

(* {1 Matching a shape} *)

(* What a pattern binds of the shape of [t], when it matches it (meta.shapes). *)
let rec against cx t (p : Tast.pattern) =
  match p.pat with
  | P_wild -> Some nothing
  | P_bind _ -> Some { nothing with tokens = named p (Tast.Tuple []) }
  | P_or ps -> List.find_map (against cx t) ps
  | P_variant (c, [ payload ]) when c.name = S.name (case_of cx t) ->
      let types =
        match S.payload cx.env t c.name with
        | Some held -> fresh_in payload.pty held
        | None -> []
      in
      Some { tokens = named payload (Tast.Tuple []); types }
  | _ -> None

(* The type whose shape an expression is, which computes nothing. *)
let shape_of (e : Tast.expr) =
  match (e.desc, meta e.ty) with
  | (Reflect _ | Local _ | Tuple []), Some ("Shape", [ t ]) -> Some t
  | _, Some ("Shape", _) -> outside "a shape that other code computes"
  | _ -> None

(* A scrutinee's parts, each with its type when it is a shape: a tuple's elements when one of
   them is a shape, and otherwise the scrutinee alone. *)
let parts (e : Tast.expr) =
  match e.desc with
  | Tuple es when List.exists (fun (x : Tast.expr) -> is_shape x.ty) es ->
      Some (List.map (fun x -> (x, shape_of x)) es)
  | _ -> Option.map (fun t -> [ (e, Some t) ]) (shape_of e)

(* The patterns that [p] gives the parts, for each of its alternatives. *)
let rec split n (p : Tast.pattern) =
  match p.pat with
  | P_or ps when n > 1 -> List.concat_map (split n) ps
  | _ when n = 1 -> [ [ p ] ]
  | P_tuple ps when List.length ps = n -> [ ps ]
  | P_wild -> [ List.init n (fun _ -> p) ]
  | _ -> outside "a pattern of a tuple that holds a shape"

(* What a pattern leaves to match in the parts that aren't shapes, and what it binds, when it
   matches those that are. *)
let rec specialized cx parts ps =
  match (parts, ps) with
  | (_, Some t) :: parts, p :: ps ->
      Option.bind (against cx t p) (fun b ->
          Option.map
            (fun (rest, b') -> (rest, both b b'))
            (specialized cx parts ps))
  | (_, None) :: parts, p :: ps ->
      Option.map (fun (rest, b) -> (p :: rest, b)) (specialized cx parts ps)
  | _ -> Some ([], nothing)

(* The arms that an instance can take, with their patterns for the other parts. *)
let live cx parts (arms : Tast.arm list) =
  let one (a : Tast.arm) =
    match
      List.filter_map (specialized cx parts)
        (split (List.length parts) a.pattern)
    with
    | _ :: _ :: _ when a.guard <> None ->
        outside "a guard after alternatives that hold a shape"
    | found ->
        let arm (rest, b) =
          let guard = Option.map (put_expr b) a.guard in
          (rest, { a with guard; body = put_expr b a.body })
        in
        List.map arm found
  in
  List.concat_map one arms

(* The first of the arms whose guard holds, when nothing else is matched. *)
let rec first (e : Tast.expr) = function
  | [] -> outside "a shape that no arm matches"
  | ({ guard = None; body; _ } : Tast.arm) :: _ -> body
  | { guard = Some g; body; _ } :: rest ->
      let block = [ { Tast.stmt = Expr body; at = body.loc } ] in
      at e (If (g, block, Some (first e rest))) e.ty

(* A [match] whose scrutinee is or holds a shape: the arms of the shape that the type has, on
   what is left of the scrutinee. *)
let matched cx (e : Tast.expr) (x : Tast.expr) arms =
  match parts x with
  | None -> None
  | Some parts -> (
      let arms = live cx parts arms in
      let kept = List.filter (fun (_, t) -> t = None) parts in
      match List.map fst kept with
      | [] -> Some (first e (List.map snd arms))
      | [ x ] ->
          let arm (ps, (a : Tast.arm)) = { a with pattern = List.hd ps } in
          Some (at e (Match (x, List.map arm arms)) e.ty)
      | xs ->
          let ty = Types.Tuple (List.map (fun (x : Tast.expr) -> x.ty) xs) in
          let arm (ps, (a : Tast.arm)) =
            let pat = Tast.P_tuple ps in
            { a with pattern = { a.pattern with pat; pty = ty } }
          in
          Some (at e (Match (at x (Tuple xs) ty, List.map arm arms)) e.ty))

let if_let cx (e : Tast.expr) p (x : Tast.expr) b otherwise =
  let arm pattern body : Tast.arm =
    { pattern; guard = None; because = false; body }
  in
  let wild = { Tast.pat = P_wild; pty = x.ty; ploc = e.loc } in
  let other = Option.value otherwise ~default:(at e (Tuple []) unit) in
  matched cx e x [ arm p (at e (Block b) (block_ty b)); arm wild other ]

(* The statements that a [let] of a shape with an [else] stands for (patterns.let-else): those
   after it, at what its pattern binds, or the [else] alone. *)
let let_else cx (b : Tast.binding) other rest =
  let t = Option.get (shape_of b.value) in
  match against cx t b.pattern with
  | Some bound -> put bound rest
  | None -> [ { Tast.stmt = Expr other; at = other.Tast.loc } ]

(* {1 Loops over fields and cases} *)

(* [x] matched against the positions [is], with what [body] gives at each: the last for every
   other value, since a position is one of [is]. *)
let by_position (e : Tast.expr) (x : Tast.expr) is body =
  let arm pat i : Tast.arm =
    let pattern = { Tast.pat; pty = i64; ploc = e.loc } in
    { pattern; guard = None; because = false; body = body i }
  in
  let rec arms = function
    | [] -> []
    | [ i ] -> [ arm P_wild i ]
    | i :: is -> arm (P_int (string_of_int i)) i :: arms is
  in
  match is with
  | [] -> outside "a position in a type that has none"
  | [ i ] -> body i
  | is -> at e (Match (at x x.desc i64, arms is)) e.ty

(* A [for] over the fields or the cases of a type, as one over their positions, whose body is
   the loop's at the field or the case of each (meta.fields and meta.variant-cases). *)
let loop cx (e : Tast.expr) (p : Tast.pattern) name t b =
  let elements =
    if name = "Fields" then
      List.map (fun (_, f) -> Meta.ty "Field" [ t; f ]) (fields_of cx t)
    else
      List.map
        (fun (_, ts) -> Meta.ty "Case" [ t; Types.Tuple ts ])
        (variants_of cx t)
  in
  let body i =
    let bound =
      {
        tokens = named p (Int (string_of_int i));
        types = fresh_in p.pty (List.nth elements i);
      }
    in
    let b = loop_body (put bound b) in
    at e (Block b) (block_ty b)
  in
  match List.mapi (fun i _ -> i) elements with
  | [] -> at e (Tuple []) unit
  | is ->
      let v = { Hir.id = -1; name = temp "position" e.loc; loc = e.loc } in
      let pattern = { Tast.pat = P_bind v; pty = i64; ploc = e.loc } in
      let int n = at e (Int (string_of_int n)) i64 in
      let range = Tast.Range (int 0, int (List.length is), Exclusive) in
      let each = by_position (at e e.desc unit) (at e (Local v) i64) is body in
      at e (For (pattern, range, [ { stmt = Expr each; at = e.loc } ])) unit
