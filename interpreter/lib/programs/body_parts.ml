(* Each body of a program on its own, so that one is checked again without the
   rest (errors.rows-that-lack-a-raise). *)

type part = { module_ : Hir.module_; names : string list Lazy.t }

module Names = Set.Make (String)

(* The names of the functions, members and fields that [code] writes, where
   [code] visits its expressions and blocks. *)
let names_of code =
  let found = ref Names.empty in
  let add name = found := Names.add name !found in
  let rec expr (e : Hir.expr) =
    match e.desc with
    | Func item -> add item.name
    | Member (_, name) -> add name.desc
    | Field (e, name) ->
        add name.desc;
        expr e
    | Interpolated segments ->
        List.iter
          (function Hir.Splice (e, _) -> expr e | Text _ -> ())
          segments
    | Tuple es | List es -> List.iter expr es
    | Call (callee, args) ->
        expr callee;
        List.iter (fun (a : Hir.arg) -> expr a.value) args
    | Index (a, b) | Binary (_, a, b) | Else (a, b) -> List.iter expr [ a; b ]
    | Struct (_, base, fields) | Record_literal (base, fields) ->
        Option.iter expr base;
        List.iter (fun (f : Hir.field_init) -> expr f.value) fields
    | Spread e | Unary (_, e) | Raise e | Comptime e | Closure (_, e) -> expr e
    | Return e | Resume e -> Option.iter expr e
    | Try (e, arms) ->
        expr e;
        Option.iter (List.iter arm) arms
    | Match (e, arms) ->
        expr e;
        List.iter arm arms
    | Block b | Loop b | Unsafe b -> block b
    | If (e, b, alt) | If_let (_, e, b, alt) ->
        expr e;
        block b;
        Option.iter expr alt
    | While (e, b) | For (_, Iter e, b) ->
        expr e;
        block b
    | For (_, Range (first, last, _), b) ->
        List.iter expr [ first; last ];
        block b
    | Handler h -> List.iter (fun (o : Hir.handler_op) -> block o.op_body) h.ops
    | With (handlers, b) ->
        List.iter expr handlers;
        block b
    | When (held, b) ->
        List.iter (fun (e, _) -> expr e) held;
        block b
    | Quote q -> List.iter (fun (s : Hir.splice) -> expr s.value) q.splices
    | Int _ | Float _ | Str _ | Bool _ | Local _ | Value_param _ | Const _
    | Variant _ | Key_root | Hole | Break | Continue | Perform _ | Bound_test _
    | Error ->
        ()
  and arm (a : Hir.arm) =
    Option.iter expr a.guard;
    expr a.body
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
