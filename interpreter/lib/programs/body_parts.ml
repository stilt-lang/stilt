(* Each body of a program on its own, so that one is checked again without the
   rest (errors.rows-that-lack-a-raise). *)

type part = { module_ : Hir.module_; names : string list Lazy.t }

module Names = Set.Make (String)

(* The expressions and the blocks that an expression holds. *)
let held_by (e : Hir.expr) =
  let of_arms =
    List.concat_map (fun (a : Hir.arm) -> Option.to_list a.guard @ [ a.body ])
  in
  match e.desc with
  | Interpolated segments ->
      let spliced = function Hir.Splice (e, _) -> Some e | Text _ -> None in
      (List.filter_map spliced segments, [])
  | Tuple es | List es -> (es, [])
  | Call (callee, args) ->
      (callee :: List.map (fun (a : Hir.arg) -> a.value) args, [])
  | Index (a, b) | Binary (_, a, b) | Else (a, b) -> ([ a; b ], [])
  | Struct (_, base, fields) | Record_literal (base, fields) ->
      let values = List.map (fun (f : Hir.field_init) -> f.value) fields in
      (Option.to_list base @ values, [])
  | Field (e, _, _)
  | Spread e
  | Unary (_, e)
  | Raise e
  | Comptime e
  | Closure (_, e) ->
      ([ e ], [])
  | Return e | Resume e -> (Option.to_list e, [])
  | Try (e, arms) -> (e :: of_arms (Option.value ~default:[] arms), [])
  | Match (e, arms) -> (e :: of_arms arms, [])
  | Block b | Loop b | Unsafe b -> ([], [ b ])
  | If (e, b, alt) | If_let (_, e, b, alt) -> (e :: Option.to_list alt, [ b ])
  | While (e, b) | For (_, Iter e, b) -> ([ e ], [ b ])
  | For (_, Range (first, last, _), b) -> ([ first; last ], [ b ])
  | Handler h -> ([], List.map (fun (o : Hir.handler_op) -> o.op_body) h.ops)
  | With (handlers, b) -> (handlers, [ b ])
  | When (held, b) -> (List.map fst held, [ b ])
  | Quote q -> (List.map (fun (s : Hir.splice) -> s.value) q.splices, [])
  | Func _ | Member _ | Int _ | Float _ | Str _ | Bool _ | Local _
  | Value_param _ | Const _ | Variant _ | Key_root | Hole | Break | Continue
  | Perform _ | Bound_test _ | Error ->
      ([], [])

(* The names of the functions, members and fields that [code] writes, where
   [code] visits its expressions and blocks. *)
let names_of code =
  let found = ref Names.empty in
  let add name = found := Names.add name !found in
  let rec expr (e : Hir.expr) =
    (match e.desc with
    | Func item -> add item.name
    | Member (_, name, _) | Field (_, name, _) -> add name.desc
    | _ -> ());
    let exprs, blocks = held_by e in
    List.iter expr exprs;
    List.iter block blocks
  and block b = List.iter stmt b
  and stmt (s : Hir.stmt) =
    match s.desc with
    | Let b | Var b -> expr b.value
    | Assign (_, place, value) -> List.iter expr [ place; value ]
    | Assert e | Yield e | Expr e -> expr e
  in
  code expr block;
  Names.elements !found

(* The places that the bodies of a declaration are known by, but for those of
   its members, and a visit of their code. *)
let bodies_of (decl : Hir.decl Hir.node) =
  let examples =
    List.filter_map
      (function
        | Hir.Doc_example e | Doc_property (_, e) -> Some e | Doc_text _ -> None)
      decl.desc.doc
  in
  let own, code =
    match decl.desc.kind with
    | Fn { name; body = Some (Body (b, _)); _ } ->
        ([ name.loc ], fun _ block -> block b)
    | Fn { name; _ } -> ([ name.loc ], fun _ _ -> ())
    | Const { name; value; _ } ->
        ([ name.loc ], fun expr _ -> Option.iter expr value)
    | Test (_, b) -> ([ decl.loc ], fun _ block -> block b)
    | Type _ | Trait _ | Effect _ -> ([], fun _ _ -> ())
  in
  ( own @ List.map (fun (e : Hir.expr) -> e.loc) examples,
    fun expr block ->
      code expr block;
      List.iter expr examples )

let index (program : Hir.program) =
  let parts = Hashtbl.create 64 in
  let add (m : Hir.module_) decl alone =
    let places, code = bodies_of decl in
    let part = { module_ = alone; names = lazy (names_of code) } in
    List.iter (fun at -> Hashtbl.replace parts (m.file, at) part) places
  in
  let of_module (m : Hir.module_) =
    List.iter
      (fun (decl : Hir.decl Hir.node) ->
        let alone desc =
          { m with decls = [ { decl with desc } ]; impls = [] }
        in
        match decl.desc.kind with
        | Trait t ->
            add m decl
              (alone { decl.desc with kind = Trait { t with members = [] } });
            List.iter
              (fun member ->
                let kind = Hir.Trait { t with members = [ member ] } in
                add m member (alone { decl.desc with doc = []; kind }))
              t.members
        | _ -> add m decl (alone decl.desc))
      m.decls;
    List.iter
      (fun (impl : Hir.impl_decl Hir.node) ->
        List.iter
          (fun member ->
            let desc = { impl.desc with members = [ member ] } in
            add m member { m with decls = []; impls = [ { impl with desc } ] })
          impl.desc.members)
      m.impls
  in
  List.iter of_module program;
  Hashtbl.find_opt parts
