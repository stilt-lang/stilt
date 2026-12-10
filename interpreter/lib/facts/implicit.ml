open Tast
module T = Types
open Implicit_names
open Implicit_sites
open Implicit_natives

type t = {
  effects : (Ast.limit * (key, unit) Hashtbl.t) list;
  sites : (key, site list) Hashtbl.t;
  stored : (Ast.limit * (key, unit) Hashtbl.t) list;
      (** For each limit, the items with a stored call open for it. *)
}

let limitable =
  [ Ast.Panic; Overflow; Alloc; Div; Copy; Locks ]
  @ List.map (fun c -> Ast.Capability c) Capability.all

let bodies (program : program) =
  List.map (fun (item, f) -> (Function item, f)) program.functions
  @ List.map
      (fun ((owner, name), f) -> (Member (owner, name), f))
      program.members
  @ List.map
      (fun ((trait, owner, name), f) -> (Impl_method (trait, owner, name), f))
      program.impl_methods
  @ List.map
      (fun ((trait, name), f) -> (Default_method (trait, name), f))
      program.default_methods

(* facts.inference: the items with an effect, as a least fixed point over the items
   that each body names. [summaries] holds each body's key, whether it has
   the effect itself, and what it names; [base] tells whether an item without
   a body of its own has the effect. *)
let fixed_point summaries ~base =
  let known = Hashtbl.create 64 in
  let rec fix () =
    let grew =
      List.fold_left
        (fun grew (key, direct, names) ->
          if
            (not (Hashtbl.mem known key))
            && (direct
               || List.exists (fun k -> base k || Hashtbl.mem known k) names)
          then (
            Hashtbl.replace known key ();
            true)
          else grew)
        false summaries
    in
    if grew then fix ()
  in
  fix ();
  known

let has_fact limit (s : site) = List.mem_assoc limit s.facts

(* The items with one effect. A body limited by [limit] counts as not
   having it, since its operations that have it are errors where they are
   written (effects.without-panic; effects.marking; facts.without-div and facts.without-copy). *)
let items_with env program sites ~limited limit =
  List.filter_map
    (fun (key, (f : fn_def)) ->
      let limited =
        if Option.is_some (foreign env key) then List.mem limit f.limits
        else limited limit f
      in
      if limited then None
      else
        match f.body with
        | Code _ ->
            let ss = Option.value (Hashtbl.find_opt sites key) ~default:[] in
            Some
              ( key,
                List.exists (has_fact limit) ss,
                List.concat_map (fun (s : Implicit_sites.site) -> s.names) ss )
        | Native -> Some (key, native env limit key, [])
        | Broken -> None)
    (bodies program)
  |> fixed_point ~base:(fun k -> limit = Ast.Alloc && built_in_allocates env k)

(* facts.capabilities, facts.capability-natives and facts.calls-through-function-values: a body's capabilities follow the items it names,
   which a call through a function value doesn't add to. *)
let capabilities env program =
  let summaries =
    List.filter_map
      (fun (key, (f : fn_def)) ->
        match f.body with
        | Code block -> Some (key, [], Implicit_sites.names env block)
        | Native -> (
            match foreign env key with
            | Some io ->
                let has c = io && not (List.mem (Ast.Capability c) f.limits) in
                Some (key, List.filter has Capability.all, [])
            | None ->
                Some (key, Option.to_list (Implicit_capabilities.native key), [])
            )
        | Broken -> None)
      (bodies program)
  in
  let tables =
    List.map
      (fun c ->
        ( c,
          fixed_point
            ~base:(fun _ -> false)
            (List.map (fun (k, n, names) -> (k, List.mem c n, names)) summaries)
        ))
      Capability.all
  in
  fun key ->
    List.filter_map
      (fun (c, known) -> if Hashtbl.mem known key then Some c else None)
      tables

(* facts.stored-calls: the items with a stored call open for [limit], inherited
   as the implicit effects are, through the items each body names.
   [own] gives each body's stored calls, or [None] for a native's. *)
let stored_with own limit =
  List.map
    (fun (key, calls, names) ->
      ( key,
        (match calls with
        | Some calls -> List.exists (Implicit_stored.open_for limit) calls
        | None -> Implicit_stored.native key),
        names ))
    own
  |> fixed_point ~base:Implicit_stored.native

(* The stored calls of each body and the items it names, or for a native, no
   body: a body with an error has none (facts.bodies-with-errors). *)
let stored_calls env program sites =
  List.filter_map
    (fun (key, (f : fn_def)) ->
      match f.body with
      | Code block ->
          let exempt (v : Hir.var) =
            List.exists (fun (w : Hir.var) -> w.id = v.id) f.through
          in
          Some
            ( key,
              Some (Implicit_stored.sites env ~exempt block),
              List.concat_map
                (fun (s : site) -> s.names)
                (Option.value (Hashtbl.find_opt sites key) ~default:[]) )
      | Native -> Some (key, None, [])
      | Broken -> None)
    (bodies program)

let infer env program ~limited =
  let sites = Hashtbl.create 64 in
  let constant = Accept.constants program in
  let verify key (f : fn_def) block =
    Accept.body env ~constant ~key:(Some key) ~params:f.params (`Block block)
  in
  List.iter
    (fun (k, ss) -> Hashtbl.replace sites k ss)
    (Implicit_bodies.sites env ~limited ~verify (bodies program));
  {
    effects =
      List.map (fun l -> (l, items_with env program sites ~limited l)) limitable;
    sites;
    stored =
      (let own = stored_calls env program sites in
       List.map (fun l -> (l, stored_with own l)) limitable);
  }

let describe : Ast.limit -> string = function
  | Panic -> "can panic"
  | Overflow -> "can overflow"
  | Alloc -> "allocates"
  | Div -> "may never end"
  | Copy -> "copies shared data"
  | Capability c -> Printf.sprintf "has the capability `%s`" (Capability.name c)
  | Locks -> "holds shared values"
  | Unsafe -> "holds an `unsafe` block"

(* Whether [k] has the effect that [limit] limits. *)
let has env t limit k =
  (limit = Ast.Alloc && built_in_allocates env k)
  || Hashtbl.mem (List.assoc limit t.effects) k

let stored_open t limit k =
  match List.assoc_opt limit t.stored with
  | Some known -> Hashtbl.mem known k
  | None -> false

(* The message of an operation that names [k], which has the effect that
   [limit] limits. A capability's says where [k] gets it: from the native
   that its body names first, or from the native that [k] is (facts.without). *)
let named env t ~beyond (limit : Ast.limit) k =
  match limit with
  | Capability c ->
      (* The items that pass the capability on, down to the native, each
         with where the one before names it. *)
      let rec chain seen k =
        Option.value (Hashtbl.find_opt t.sites k) ~default:[]
        |> List.find_map (fun s ->
            List.find_opt (has env t limit) s.names
            |> Option.map (fun n -> (n, s.loc)))
        |> function
        | Some (n, at) when not (List.mem n seen) ->
            (n, at) :: chain (n :: seen) n
        | _ -> []
      in
      Implicit_capabilities.named ~through:(chain [ k ] k) c k
      ^ ", beyond " ^ beyond
  | _ ->
      Printf.sprintf "this uses `%s`, which %s, beyond %s" (show_key k)
        (describe limit) beyond

(* facts.closest-rule: what the rule of acceptance closest to an operation that
   goes beyond a limit needs. *)
let noted limit (s : site) message =
  match List.assoc_opt limit s.notes with
  | Some note -> message ^ ": " ^ note
  | None -> message

(* effects.without-panic, effects.marking, and facts.without-div and facts.without-copy: the errors of a body
   for one limit. An operation that has the effect itself, such as a call of
   its own recursive group, isn't reported again for the item it names. *)
let errors_for ?beyond env t ~file sites limit =
  let beyond =
    match beyond with
    | Some b -> b
    | None -> "`without " ^ Capability.limit_name limit ^ "`"
  in
  (* Only an operator overflows itself, never a call, so a call where an
     overflow starts is another operation. *)
  let direct =
    if limit = Ast.Overflow then []
    else
      List.filter_map
        (fun s -> if List.mem_assoc limit s.facts then Some s.loc else None)
        sites
  in
  List.filter_map
    (fun s ->
      match List.assoc_opt limit s.facts with
      | Some fact ->
          Some
            (Diagnostic.at ~file Code.e0204 s.loc
               (noted limit s (Printf.sprintf "%s, beyond %s" fact beyond)))
      | None when List.mem s.loc direct -> None
      | None ->
          List.find_opt (has env t limit) s.names
          |> Option.map (fun k ->
              Diagnostic.at ~file Code.e0204 s.loc
                (noted limit s (named env t ~beyond limit k))))
    sites

(* facts.without: of the errors of one limit, one for each line, at the first of its
   operations, which names the others. *)
let first_of_each_line (ds : Diagnostic.t list) =
  let sorted =
    List.stable_sort
      (fun (a : Diagnostic.t) (b : Diagnostic.t) ->
        compare (a.line, a.col) (b.line, b.col))
      ds
  in
  List.fold_left
    (fun kept (d : Diagnostic.t) ->
      match kept with
      | (last : Diagnostic.t) :: _ when last.line = d.line -> kept
      | _ -> d :: kept)
    [] sorted
  |> List.rev

let limit_errors env t ~file ~limits ~key block =
  (* c.without-unsafe: [unsafe] is no implicit effect, and a body's own blocks
     are checked apart. *)
  let limits = List.filter (fun l -> l <> (Ast.Unsafe : Ast.limit)) limits in
  if limits = [] then []
  else
    let sites =
      match Option.bind key (Hashtbl.find_opt t.sites) with
      | Some ss -> ss
      | None -> Implicit_sites.sites env Implicit_sites.no_in_place block
    in
    List.concat_map
      (fun l -> first_of_each_line (errors_for env t ~file sites l))
      limits

(* The function that each call of [Lazy.new] in a block keeps, as a block of
   one expression: its argument, or the closure literal that a [let] binds to
   the local its argument names (polymorphism.lazy-values). *)
let lazy_functions block =
  let closures = Hashtbl.create 8 in
  Walk.iter_block
    ~stmt:(fun s ->
      match s.stmt with
      | Let { pattern = { pat = P_bind v; _ }; value; _ } -> (
          match value.desc with
          | Closure _ -> Hashtbl.replace closures v.id value
          | _ -> ())
      | _ -> ())
    ignore block;
  let found = ref [] in
  Walk.iter_block
    (fun (e : expr) ->
      match e.desc with
      | Call (Member ({ home = "std.lazy"; name = "Lazy" }, "new"), _, a :: _, _)
        ->
          let f =
            match a.value.desc with
            | Local v ->
                Option.value (Hashtbl.find_opt closures v.id) ~default:a.value
            | _ -> a.value
          in
          found := [ { stmt = Expr f; at = f.loc } ] :: !found
      | _ -> ())
    block;
  List.rev !found

(* shared.locks: a [when] whose block has a site of [locks], a [when] or
   a call of an item that has it, closure literals included, is E0430 at
   the site. A site inside several [when]s is reported once. polymorphism.lazy-waits-for-nothing:
   so is a site in the function that [Lazy.new] keeps, E0435, unless E0430
   reports it. *)
let lock_errors env t ~file block =
  let found = ref [] in
  let report code message (s : site) =
    let locks = has_fact Locks s || List.exists (has env t Locks) s.names in
    if locks && not (List.mem_assoc s.loc !found) then
      found := (s.loc, Diagnostic.at ~file code s.loc message) :: !found
  in
  let sites b = Implicit_sites.sites env Implicit_sites.no_in_place b in
  Walk.iter_block
    (fun (e : expr) ->
      match e.desc with
      | When (_, b) ->
          List.iter
            (report Code.e0430
               "this holds a shared value while this `when` holds others, \
                which could deadlock; name every value in one `when`")
            (sites b)
      | _ -> ())
    block;
  List.iter
    (fun f ->
      List.iter
        (report Code.e0435
           "a `Lazy`'s function must not wait, but this holds shared values; \
            read them before `Lazy.new`")
        (sites f))
    (lazy_functions block);
  List.rev_map snd !found
