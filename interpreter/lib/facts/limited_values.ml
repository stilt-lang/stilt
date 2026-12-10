(* The checks of limited function values where they are made
   (facts.limited-function-values): a closure literal whose type names limits,
   and a function or method named as a value of such a type. *)

open Tast
module N = Implicit_names
module S = Implicit_stored

type context = {
  env : Env.t;
  effects : Implicit.t;
  constant : expr -> Accept_code.num option;
  file : string;
  through : Hir.var list;
}

(* What a message says the limit belongs to: the type that holds it. *)
let beyond ~whose limit ty =
  Printf.sprintf "the `%s` of %s `%s`"
    (Capability.limit_name limit)
    whose (Types_show.to_string ty)

let rec bound (p : pattern) =
  match p.pat with
  | P_bind v -> [ v ]
  | P_tuple ps | P_variant (_, ps) | P_or ps -> List.concat_map bound ps
  | P_record fields -> List.concat_map (fun (_, q) -> bound q) fields
  | P_list (ps, rest) -> (
      List.concat_map bound ps
      @ match rest with Rest_bind v -> [ v ] | Exact | Rest -> [])
  | P_wild | P_int _ | P_str _ | P_bool _ | P_const _ | P_error -> []

(* The sites of a closure literal's body, as those of a function's are: what
   the rules of acceptance prove of it adds neither [panic] nor [div], and its
   sites of [div] are its own, where a call through its own parameters, or
   through the non-escaping parameters of the function around it, is none. *)
let closure_sites cx own block =
  let proofs =
    Accept.body cx.env ~constant:cx.constant ~key:None
      ~params:(List.map (fun v -> ((Ast.Let : Ast.mode), v)) own)
      (`Block block)
  in
  let div =
    Implicit_div.sites
      {
        env = cx.env;
        self = None;
        group = [];
        params = [];
        through = own @ cx.through;
        proofs = Some proofs;
      }
      block
  in
  Implicit_sites.sites ~proofs cx.env Implicit_sites.no_in_place block
  @ List.map
      (fun ((e : expr), why, note) ->
        Implicit_sites.site
          ~facts:[ (Ast.Div, why) ]
          ~notes:
            (Option.fold ~none:[]
               ~some:(fun n -> [ ((Ast.Div : Ast.limit), n) ])
               note)
          e.loc)
      div

let stored_message limit (s : S.site) =
  Printf.sprintf "%s, whose type doesn't name `%s`" s.what
    (Capability.limit_name limit)

(* The errors of a closure literal's body for one limit of its type: its sites
   of the limit and the items it names that have it, as a function limited by
   [without L] has; the items it names with a stored call open for it; and its
   own stored calls open for it, and its calls through the parameters of the
   function around it, which count here whatever their mode. A call through one
   of its own parameters counts for nothing, since its argument is given by
   whoever calls the value. *)
let closure_errors cx ty own body limit =
  let block = [ { stmt = Expr body; at = body.loc } ] in
  let sites = closure_sites cx own block in
  let beyond = beyond ~whose:"this closure's type" limit ty in
  let error loc message = Diagnostic.at ~file:cx.file Code.e0204 loc message in
  let exempt (v : Hir.var) =
    List.exists (fun (w : Hir.var) -> w.id = v.id) own
  in
  let stored =
    List.filter_map
      (fun (s : S.site) ->
        if S.open_for limit s then
          Some (error s.loc (stored_message limit s ^ ", beyond " ^ beyond))
        else None)
      (S.sites cx.env ~exempt block)
  in
  let named =
    List.filter_map
      (fun (s : Implicit_sites.site) ->
        List.find_opt (Implicit.stored_open cx.effects limit) s.names
        |> Option.map (fun k ->
            error s.loc
              (Printf.sprintf
                 "this uses `%s`, which calls a function value whose type \
                  doesn't name `%s`, beyond %s"
                 (N.show_key k)
                 (Capability.limit_name limit)
                 beyond)))
      sites
  in
  Implicit.errors_for ~beyond cx.env cx.effects ~file:cx.file sites limit
  @ stored @ named

(* A function or method named as a value: it has neither the fact nor a stored
   call open for it, at its name. *)
let named_errors cx ty (e : expr) c targs limit =
  let beyond = beyond ~whose:"the type" limit ty in
  List.find_map
    (fun k ->
      if Implicit.has cx.env cx.effects limit k then
        Some
          (Printf.sprintf "`%s` %s, beyond %s" (N.show_key k)
             (Implicit.describe limit) beyond)
      else if Implicit.stored_open cx.effects limit k then
        Some
          (Printf.sprintf
             "`%s` calls a function value whose type doesn't name `%s`, beyond \
              %s"
             (N.show_key k)
             (Capability.limit_name limit)
             beyond)
      else None)
    (N.callee_names cx.env c targs)
  |> Option.map (Diagnostic.at ~file:cx.file Code.e0204 e.loc)
  |> Option.to_list

let errors env effects ~constant ~file ~through block =
  let cx = { env; effects; constant; file; through } in
  let found = ref [] in
  let check (e : expr) each =
    List.iter (fun l -> found := each e.ty l :: !found) (S.type_limits e.ty)
  in
  Walk.iter_block
    (fun (e : expr) ->
      match e.desc with
      | Closure (params, _, body) ->
          let own = List.concat_map bound params in
          check e (fun ty l -> closure_errors cx ty own body l)
      | Callee (c, targs) ->
          check e (fun ty l -> named_errors cx ty e c targs l)
      | _ -> ())
    block;
  List.concat_map Implicit.first_of_each_line (List.rev !found)
