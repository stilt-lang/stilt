(* tests.growth-test, for tests.generable-types and meta.types-without-shape. *)

module T = Types

let rec occurs (p : Hir.var) ty =
  match T.resolve ty with
  | T.Param q -> q.id = p.id
  | Con (_, ts) | Tuple ts -> List.exists (occurs p) ts
  | Record fields -> List.exists (fun (_, t) -> occurs p t) fields
  | App (h, ts) -> List.exists (occurs p) (h :: ts)
  | Spread (h, t) -> occurs p h || occurs p t
  | Fn (params, ret, _, _) ->
      List.exists (fun (_, t) -> occurs p t) params || occurs p ret
  | Forall f -> occurs p f.body
  | Handler h -> List.exists (occurs p) (h.hargs @ Option.to_list h.answer)
  | Var _ | Value _ | Error -> false

let is_param p ty =
  match T.resolve ty with T.Param q -> q.id = (p : Hir.var).id | _ -> false

let declared env item =
  match Env.type_info env item with
  | Some { def = Record _ | Variants _; _ } -> true
  | _ -> false

(* What a declaration holds, in terms of its parameters: nothing when its type
   at them is [shut]. *)
let held ~shut item (info : Env.type_info) =
  match info.def with
  | _ when shut (T.Con (item, List.map (fun p -> T.Param p) info.params)) -> []
  | Record fields -> List.map snd fields
  | Variants vs -> List.concat_map snd vs
  | Builtin -> []

(* What tells a type parameter of a declaration, a node of the graph, from
   others: the declaration's module and name, and the place. *)
let key ((item : Hir.item), i) = (item.home, item.name, i)

(* The parameters that declarations hold, by key, among those that some types
   name and those that these name in turn: a declaration holds its parameter
   when one of its fields or payloads does, as it is written. *)
let kept env ~shut roots =
  let kept = Hashtbl.create 16 and seen = Hashtbl.create 16 in
  let all = ref [] in
  let rec named ty =
    match T.resolve ty with
    | T.Con (item, args) ->
        if declared env item && not (Hashtbl.mem seen (key (item, 0))) then begin
          Hashtbl.add seen (key (item, 0)) ();
          let info = Option.get (Env.type_info env item) in
          let held = held ~shut item info in
          all := (item, info.params, held) :: !all;
          List.iter named held
        end;
        List.iter named args
    | Tuple ts -> List.iter named ts
    | Record fields -> List.iter (fun (_, t) -> named t) fields
    | Spread (_, t) -> named t
    | _ -> ()
  in
  List.iter named roots;
  let rec keep item params ty =
    match T.resolve ty with
    | T.Param q ->
        List.iteri
          (fun i (p : Hir.var) ->
            if p.id = q.id then Hashtbl.replace kept (key (item, i)) ())
          params
    | Con (c, args) ->
        List.iteri
          (fun j a ->
            if (not (declared env c)) || Hashtbl.mem kept (key (c, j)) then
              keep item params a)
          args
    | Tuple ts -> List.iter (keep item params) ts
    | Record fields -> List.iter (fun (_, t) -> keep item params t) fields
    | Spread (_, t) -> keep item params t
    | _ -> ()
  in
  let rec fix () =
    let before = Hashtbl.length kept in
    List.iter
      (fun (item, params, held) -> List.iter (keep item params) held)
      !all;
    if Hashtbl.length kept > before then fix ()
  in
  fix ();
  Hashtbl.mem kept

(* The edges that [ty] gives when a declaration [owner] with parameters
   [params] holds it, and the declarations it names. What an argument is written
   with is held only where the declaration that takes it holds its parameter, as
   [kept] tells. *)
let rec holds env ~kept ~edges ~names owner params ty =
  match T.resolve ty with
  | T.Tuple ts -> List.iter (holds env ~kept ~edges ~names owner params) ts
  | Record fields ->
      List.iter
        (fun (_, t) -> holds env ~kept ~edges ~names owner params t)
        fields
  | Con (item, args) ->
      if declared env item then begin
        names := item :: !names;
        Option.iter
          (fun from ->
            List.iteri
              (fun j a ->
                List.iteri
                  (fun i p ->
                    if occurs p a then
                      edges :=
                        ((from, i), (item, j), not (is_param p a)) :: !edges)
                  params)
              args)
          owner
      end;
      List.iteri
        (fun j a ->
          if (not (declared env item)) || kept (key (item, j)) then
            holds env ~kept ~edges ~names owner params a)
        args
  | Spread (_, t) -> holds env ~kept ~edges ~names owner params t
  | _ -> ()

(* Adds the edges of the declarations [names], and of those they hold. *)
let drain env ~shut ~kept ~edges names =
  let seen = Hashtbl.create 16 in
  let rec go names =
    List.iter
      (fun (item : Hir.item) ->
        let k = (item.home, item.name) in
        if not (Hashtbl.mem seen k) then begin
          Hashtbl.add seen k ();
          match Env.type_info env item with
          | None -> ()
          | Some info ->
              let found = ref [] in
              List.iter
                (holds env ~kept ~edges ~names:found (Some item) info.params)
                (held ~shut item info);
              go !found
        end)
      names
  in
  go names

(* Whether paths of the edges lead from a node to another, or it is the same. *)
let reaches edges =
  let next = Hashtbl.create 16 in
  List.iter (fun (from, to_, _) -> Hashtbl.add next (key from) (key to_)) edges;
  fun start target ->
    let seen = Hashtbl.create 16 in
    let rec go n =
      n = key target
      || (not (Hashtbl.mem seen n))
         && begin
           Hashtbl.add seen n ();
           List.exists go (Hashtbl.find_all next n)
         end
    in
    go (key start)

(* Whether some growing edge lies on a cycle: its target reaches its source. *)
let infinite env roots =
  let shut _ = false in
  let edges = ref [] and names = ref [] and kept = kept env ~shut roots in
  List.iter (holds env ~kept ~edges ~names None []) roots;
  drain env ~shut ~kept ~edges !names;
  let reaches = reaches !edges in
  List.exists (fun (from, to_, grows) -> grows && reaches to_ from) !edges

(* Whether a growing edge lies on a cycle through a parameter of the type's
   declaration. *)
let grows env ~shut ty =
  match T.resolve ty with
  | T.Con (item, (_ :: _ as args)) when declared env item ->
      let edges = ref [] in
      drain env ~shut ~kept:(kept env ~shut [ ty ]) ~edges [ item ];
      let reaches = reaches !edges in
      List.exists
        (fun own ->
          List.exists
            (fun (from, to_, grows) ->
              grows && reaches own from && reaches to_ own)
            !edges)
        (List.mapi (fun i _ -> (item, i)) args)
  | _ -> false
