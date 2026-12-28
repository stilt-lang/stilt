(* meta.types-without-shape: the walk of a type that a function that reflects is given,
   depth first in the order of meta.shapes, each type once, skipping a type with
   an impl of a guard and what it holds. A type that grows fails there once it
   holds [nested] types of its declaration, each in the one before, so the walk
   ends. *)

module T = Types
module S = Meta_shapes

(* What a function needs of the type it reflects on: a shape, and with
   [parts] one for each type its values hold, at any depth, but where a type
   has an impl of one of [guards]. [chain] names the functions that reflect,
   from the one instantiated to the one that names [T.shape()]. *)
type need = { parts : bool; guards : Hir.item list; chain : string list }

(* Where a walk is: the body's bounds, its type parameters, and the rigid
   types of the polymorphic arguments of [fields.build], each with the type
   whose fields it stands for (meta.fields). [met] gives what the methods of the
   impl with which a type meets a guard need of the types it gives the
   impl's own type parameters, which are checked there (meta.unseen-instantiations). *)
type scope = {
  env : Env.t;
  bounds : Env.bounds;
  origins : (int, T.ty) Hashtbl.t;
  met : T.ty -> Hir.item -> (need * T.ty) list;
}

(* A type without a shape, whether that is because it grows, and the types that
   hold it, outermost first. *)
type failure = { missing : T.ty; grows : bool; held : string list }

let show = S.describe

let guard sc (need : need) ty =
  List.find_opt
    (fun trait -> Env.implements sc.env sc.bounds ty trait = Env.Yes)
    need.guards

let own sc (p : Hir.var) =
  List.exists (fun ((v : Hir.var), _) -> v.id = p.id) sc.bounds

(* The type whose shape a fresh type, or a rigid type of [build]'s
   argument, is part of. *)
let origin sc (p : Hir.var) =
  match Meta.origin p with
  | Some o -> Some o
  | None -> Hashtbl.find_opt sc.origins p.id

(* Each part of a type, with how a message names what holds it. *)
let parts ty (case : S.case) =
  let t = show ty in
  match case with
  | Leaf _ -> []
  | Holds (_, ts) -> List.map (fun p -> (p, "`" ^ t ^ "`")) ts
  | Fields (_, fields) ->
      List.map
        (fun (n, p) -> (p, Printf.sprintf "the field `%s` of `%s`" n t))
        fields
  | Cases variants ->
      List.concat_map
        (fun ((v : Hir.item), ps) ->
          List.map
            (fun p -> (p, Printf.sprintf "the variant `%s` of `%s`" v.name t))
            ps)
        variants

(* How many types of a declaration that grows, each held by the one before, end
   the walk. *)
let nested = 4

(* A type that the walk went into, and how a message names what holds it in the
   type before it; the outermost comes first. *)
type step = { holder : T.ty; by : string }

let bys held = List.map (fun s -> s.by) held

let same_declaration a b =
  match (T.resolve a, T.resolve b) with
  | T.Con (a, _), T.Con (b, _) -> a.home = b.home && a.name = b.name
  | _ -> false

(* Whether [ty] grows and is the last of [nested] types of its declaration that
   hold one another. *)
let last env ~shut holders ty =
  List.length (List.filter (same_declaration ty) holders) + 1 >= nested
  && Prop_growth.grows env ~shut ty

(* The failure of the outermost type of [ty]'s declaration, when [ty] is the
   [last] of them. *)
let endless sc (need : need) held ty =
  let same (s : step) = same_declaration ty s.holder in
  if
    last sc.env
      ~shut:(fun t -> guard sc need t <> None)
      (List.map (fun s -> s.holder) held)
      ty
  then
    let rec split before = function
      | s :: _ when same s ->
          Some { missing = s.holder; grows = true; held = List.rev before }
      | (s : step) :: rest -> split (s.by :: before) rest
      | [] -> None
    in
    split [] held
  else None

(* The first type that fails [need], walking [ty]. [param] is told of each
   type parameter of the body met, which the body then reflects on. *)
let rec walk sc ~param (need : need) seen held ty =
  let ty = T.resolve ty in
  match guard sc need ty with
  | Some trait ->
      List.find_map
        (fun (n, t) -> walk sc ~param n seen held t)
        (sc.met ty trait)
  | None -> (
      match ty with
      | Param p when own sc p ->
          param p need;
          None
      | Param p -> (
          match origin sc p with
          | Some o -> part_of sc ~param need seen held o
          | None -> Some { missing = ty; grows = false; held = bys held })
      (* A type left unknown, by an earlier error or one that nothing
         solved, which E0312 reports, fails nothing here, since only root
         causes are reported (errors.root-causes). *)
      | Var _ | Error -> None
      | _ -> (
          match S.case_of sc.env ty with
          | None -> Some { missing = ty; grows = false; held = bys held }
          | Some _
            when (not need.parts) || List.exists (Env_signatures.equal ty) !seen
            ->
              None
          | Some case -> (
              match endless sc need held ty with
              | Some failure -> Some failure
              | None ->
                  seen := ty :: !seen;
                  walk_parts sc ~param need seen held ty case)))

and walk_parts sc ~param need seen held ty case =
  List.find_map
    (fun (p, by) -> walk sc ~param need seen (held @ [ { holder = ty; by } ]) p)
    (parts ty case)

(* A fresh type of the shape of [ty]. The body reflects on the parts of a type
   parameter whose shape it is of; of any other type, which is known here, each
   part must meet the need. *)
and part_of sc ~param (need : need) seen held ty =
  match (T.resolve ty, S.case_of sc.env ty) with
  | Param _, _ | _, None ->
      walk sc ~param { need with parts = true } seen held ty
  | _, Some case -> walk_parts sc ~param need seen held ty case

let first sc ~param need ty = walk sc ~param need (ref []) [] ty

(* Whether a value of type [ty] holds a value of type [missing], looking as far
   into a type that grows as the walk goes. *)
let holds env ty missing =
  let seen = ref [] in
  let rec go holders ty =
    let ty = T.resolve ty in
    Env_signatures.equal ty missing
    || (not (List.exists (Env_signatures.equal ty) !seen))
       && (not (last env ~shut:(fun _ -> false) holders ty))
       &&
       (seen := ty :: !seen;
        let args =
          match ty with
          | Con (_, ts) | Tuple ts | App (_, ts) -> ts
          | Record fields -> List.map snd fields
          | Fn (ps, r, _, _) -> r :: List.map snd ps
          | _ -> []
        in
        let inside =
          match S.case_of env ty with Some case -> S.parts case | None -> []
        in
        List.exists (go (ty :: holders)) (args @ inside))
  in
  go [] ty

(* The chain without a function named twice in a row, as recursion gives. *)
let rec squeeze = function
  | a :: (b :: _ as rest) when a = b -> squeeze rest
  | a :: rest -> a :: squeeze rest
  | [] -> []

let message (f : failure) (need : need) =
  let held =
    match List.rev f.held with
    | [] -> ""
    | inner :: outer ->
        Printf.sprintf ", which %s holds%s" inner
          (String.concat ""
             (List.map (fun o -> Printf.sprintf ", in %s" o) outer))
  in
  let chain =
    match squeeze need.chain with
    | [] -> "`T.shape()` reads its shape"
    | [ one ] -> Printf.sprintf "`%s` reflects on it" one
    | first :: rest ->
        Printf.sprintf
          "`%s` reflects on it, through %s, which names `T.shape()`" first
          (String.concat ", then " (List.map (fun n -> "`" ^ n ^ "`") rest))
  in
  Printf.sprintf "`%s` %shas no shape%s, but %s" (show f.missing)
    (if f.grows then "holds infinitely many types, so it " else "")
    held chain
