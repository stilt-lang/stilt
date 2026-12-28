(* The foreign functions of c.foreign-functions and c.types-c-takes: what C can take of a signature (c.foreign-functions and c.types-c-takes). The parts that a foreign function has no place for are read from
   the syntax, where they are written, and its types as they resolve. *)

open Ast
module T = Types

let error ~file loc message = Diagnostic.at ~file Code.e0353 loc message

(* c.types-c-takes: whether C takes a value of the type, or gives one: what
   C holds but a record, whose address it takes, and [()] as a result only. *)
let c_takes env ~result (t : T.ty) =
  if T.resolve t = T.unit then result
  else
    (not (Foreign_layout.is_record env t))
    && Option.is_some (Foreign_layout.of_type env t)

(* What a [c.Ptr] points at, through any number of them. *)
let rec pointed t =
  match T.resolve t with
  | T.Con (item, [ inner ]) when item = Foreign_layout.ptr -> pointed inner
  | t -> t

(* Why C can't take or give a type. *)
let refused env verb (t : T.ty) =
  if Foreign_layout.is_record env t then
    Printf.sprintf
      "C can't %s a record by itself: take its address, a `c.Ptr<%s>`" verb
      (Check_state.show t)
  else
    match Foreign_layout.refusal env (pointed t) with
    | Field _ ->
        Printf.sprintf "C can't hold a `%s`%s"
          (Check_state.show (pointed t))
          (Check_foreign.because env (pointed t))
    | Whole ->
        Printf.sprintf
          "C can't %s this type: use an integer, a float, `bool`, a `c.Ptr` or \
           a `c.Str`"
          verb

let generic_loc = function Type_param p -> p.name.loc | Row_param n -> n.loc

let row_loc = function
  | Row_io _ -> None
  | Row_raise (loc, _) | Row_async loc -> Some loc
  | Row_var n -> Some n.loc
  | Row_effect (path, _) ->
      Option.map (fun (n : name) -> n.loc) (List.nth_opt path 0)

(* A parameter's error: at [self] or at its name for what C can't pass, and at
   its type for one it can't take. *)
let param_error env ~file (p : param) (h : Hir.param option) =
  let takes t = c_takes env ~result:false (Env.of_hir t) in
  match (p, h) with
  | Self_param (_, loc, _), _ ->
      Some (error ~file loc "a foreign function takes no receiver")
  | Param (Inout, name, _, _), _ ->
      Some (error ~file name.loc "C can't give back an `inout` parameter")
  | Param (_, name, _, true), _ ->
      Some (error ~file name.loc "C can't take an `escaping` parameter")
  | Param (Let, _, ty, false), Some (Param (_, _, t, _)) when not (takes t) ->
      Some (error ~file ty.loc (refused env "take" (Env.of_hir t)))
  | Param _, _ -> None

let signature env ~file (f : fn_decl) (h : Hir.fn_decl option) =
  let generics =
    List.map
      (fun g ->
        error ~file (generic_loc g)
          "a foreign function takes no type, value or row parameter")
      f.generics
  in
  let hparams = match h with Some h -> h.params | None -> [] in
  let params =
    List.mapi
      (fun i p -> param_error env ~file p (List.nth_opt hparams i))
      f.params
    |> List.filter_map Fun.id
  in
  let result =
    match (f.ret, Option.bind h (fun h -> h.ret)) with
    | Some t, Some r
      when f.projection || not (c_takes env ~result:true (Env.of_hir r)) ->
        [ error ~file t.loc (refused env "give" (Env.of_hir r)) ]
    | _ -> []
  in
  let row =
    List.filter_map
      (fun e ->
        Option.map
          (fun l ->
            error ~file l
              "a foreign function may perform `io`, and no other effect")
          (row_loc e))
      f.row
  in
  generics @ params @ result @ row

(* The resolved declaration of the function [name] of the module of [file]. *)
let resolved (hir : Hir.program) file name =
  match List.find_opt (fun (m : Hir.module_) -> m.file = file) hir with
  | None -> None
  | Some m ->
      List.find_map
        (fun (d : Hir.decl Hir.node) ->
          match d.desc.kind with
          | Fn h when d.desc.foreign && h.name.desc = name -> Some h
          | _ -> None)
        m.decls

let letter c = ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || c = '_'
let digit c = '0' <= c && c <= '9'

(* c.foreign-symbols: the error of the string that gives a symbol. *)
let refused_symbol ~file (f : fn_decl) =
  let error loc message = [ Diagnostic.at ~file Code.e0354 loc message ] in
  match f.symbol with
  | Some { desc = s; loc }
    when s = ""
         || digit s.[0]
         || not (String.for_all (fun c -> letter c || digit c) s) ->
      error loc
        (Printf.sprintf "`%s` isn't a name that a C function can have" s)
  | Some { desc = s; loc } when String.starts_with ~prefix:"stilt_" s ->
      error loc (Printf.sprintf "`%s` is a name of Stilt's runtime" s)
  | _ -> []

let foreign (tree : module_) =
  List.filter_map
    (fun (item : item) ->
      match item.desc with
      | Decl { foreign = true; kind = Fn f; _ } -> Some f
      | _ -> None)
    tree.items

(* The errors of a foreign function by itself. *)
let alone env hir (src : Program.source) (f : fn_decl) =
  signature env ~file:src.file f (resolved hir src.file f.name.desc)
  @ refused_symbol ~file:src.file f

(* The C types of a foreign function's parameters and result, by kind. *)
let passed (h : Hir.fn_decl) =
  let kind t = Foreign.kind (Env.of_hir t) in
  let param = function
    | Hir.Param (_, _, t, _) -> kind t
    | Hir.Self_param _ -> 0
  in
  (List.map param h.params, Option.fold ~none:0 ~some:kind h.ret)

(* What the declarations of one symbol in one package are compared by. *)
type declared = {
  key : int * string;  (** the package and the symbol *)
  written : bool;  (** whether a string gives the symbol *)
  at : string * loc;
  types : int list * int;
}

(* A foreign function with no error of its own. *)
let declared env hir (src : Program.source) (f : fn_decl) =
  match resolved hir src.file f.name.desc with
  | Some h when alone env hir src f = [] ->
      let written, symbol, loc =
        match f.symbol with
        | Some s -> (true, s.desc, s.loc)
        | None -> (false, f.name.desc, f.name.loc)
      in
      let key = (src.package, symbol) and at = (src.file, loc) in
      Some { key; written; at; types = passed h }
  | _ -> None

(* c.foreign-symbols: each foreign function that disagrees with the first of its
   package with its symbol, when a string gives the symbol in any of them. *)
let disagreeing env packages reads hir =
  let all =
    List.map
      (fun ((src : Program.source), tree) ->
        let path = String.concat "." (Program.local_path packages src) in
        ( (src.package, path),
          List.filter_map (declared env hir src) (foreign tree) ))
      reads
    |> List.stable_sort (fun (a, _) (b, _) -> compare a b)
    |> List.concat_map snd
  in
  let firsts = Hashtbl.create 16 and given = Hashtbl.create 16 in
  List.iter
    (fun d ->
      if not (Hashtbl.mem firsts d.key) then Hashtbl.add firsts d.key d.types;
      if d.written then Hashtbl.replace given d.key ())
    all;
  let error d =
    if Hashtbl.mem given d.key && Hashtbl.find firsts d.key <> d.types then
      let file, loc = d.at in
      Some
        (Diagnostic.at ~file Code.e0354 loc
           (Printf.sprintf
              "another declaration of the C function `%s` in this package has \
               other types"
              (snd d.key)))
    else None
  in
  List.filter_map error all

let check env packages reads hir =
  List.concat_map
    (fun (src, tree) -> List.concat_map (alone env hir src) (foreign tree))
    reads
  @ disagreeing env packages reads hir
