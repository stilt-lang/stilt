(* The constants that value arguments name (generics.value-arguments),
   computed from their syntax while the program is checked
   (generics.constant-arguments), before any body has its types. *)

open Hir
open Resolve_context
open Resolve_paths

(* generics.value-parameters: the types whose values compare exactly. *)
let value_type_names =
  List.filter
    (fun n -> n = "bool" || n.[0] = 'i' || n.[0] = 'u')
    primitive_types

(* numbers.negative-literals: the value of the integer literal [text], which may
   start with [-], as a value of the integer type [k], if it is one. *)
let literal k text =
  let negative = String.length text > 0 && text.[0] = '-' in
  let digits =
    if negative then String.sub text 1 (String.length text - 1) else text
  in
  if Literal.int_fits digits ~negative (Ints.name k) then
    let v = Ints.of_literal digits in
    Some (if negative then Int64.neg v else v)
  else None

let int_value name text =
  Option.bind (Ints.of_name name) (fun k ->
      Option.map (Ints.to_string k) (literal k text))

let rec path_of (e : Ast.expr) =
  match e.desc with
  | Name n -> Some [ { desc = n; loc = e.loc } ]
  | Self_type -> Some [ { desc = "Self"; loc = e.loc } ]
  | Field (base, member) -> Option.map (fun p -> p @ [ member ]) (path_of base)
  | _ -> None

(* Trait constants (traits.trait-constants) *)

(* What a path of a module means there, found quietly. *)
let meaning env home path =
  match Smap.find_opt home env.scopes with
  | None -> None
  | Some scope -> (
      match
        quietly env.st (fun () ->
            walk (module_ctx env scope) ~want:Types ~noun:"a type" ~locals:false
              path)
      with
      | (Item_ref (item, _), _, []), _ -> Some item
      | _ -> None)

(* Reads the impls of traits that give a type constants, once every scope is
   built: for each, the constants that the impl declares and the defaults that
   it keeps (traits.impl-members). *)
let index_impls env =
  let st = env.st in
  let impls = List.rev st.trait_impls in
  st.trait_impls <- [];
  List.iter
    (fun { impl_home = home; of_trait; for_type; given } ->
      match (meaning env home of_trait, meaning env home for_type) with
      | Some trait, Some owner ->
          let add home (c : Ast.const_decl) =
            let name = c.name.desc in
            let key = Of_trait (trait, owner, name) in
            if not (Hashtbl.mem st.constants key) then (
              Hashtbl.replace st.constants key
                { decl = c; read_in = home; self = Some owner; public = true };
              Hashtbl.add st.trait_members (owner, name) (trait, key))
          in
          List.iter (add home) given;
          List.iter (add trait.home)
            (Option.value
               (Hashtbl.find_opt st.trait_defaults trait)
               ~default:[])
      | _ -> ())
    impls

(* traits.traits-in-scope: whether a trait is in scope in a module. *)
let in_scope (scope : scope) (trait : item) =
  trait.home = scope.name || trait.home = prelude
  || Smap.exists (fun _ v -> v = Import trait.home) scope.values

type member = One of constant_key | Private of string | Several | None_such

(* The constant [owner.name], named by a path that starts with [first] where [ctx]
   is: one of an inherent impl, or the one that the traits in scope give the type
   (traits.functions-without-self and traits.shared-member-names). What other
   modules keep private comes after the rest (traits.private-traits). *)
let member_constant ctx first (owner : item) name =
  let st = ctx.env.st in
  let own = Own { owner with name = owner.name ^ "." ^ name } in
  let inherent = Hashtbl.find_opt st.constants own in
  let seen ({ public; _ } : constant_source) =
    public || at_home ctx first owner.home
  in
  if Option.fold ~none:false ~some:seen inherent then One own
  else (
    index_impls ctx.env;
    let sees ((trait : item), _) =
      at_home ctx first trait.home
      ||
      match Smap.find_opt trait.home ctx.env.scopes with
      | Some scope ->
          Option.fold ~none:false
            ~some:(fun e -> e.pub)
            (Smap.find_opt trait.name scope.types)
      | None -> false
    in
    let visible, hidden =
      Hashtbl.find_all st.trait_members (owner, name)
      |> List.filter (fun (trait, _) -> in_scope ctx.scope trait)
      |> List.partition sees
    in
    let one = function
      | [] -> None_such
      | [ (_, key) ] -> One key
      | _ -> Several
    in
    match (one visible, inherent) with
    | None_such, Some _ -> Private owner.home
    | None_such, None -> one hidden
    | found, _ -> found)

(* The constant that a walked path, which starts with [first], names: one of a
   module, or of a type, as [Type.NAME]. *)
let named_constant ctx first = function
  | Item_ref (item, { kind = Const_item; _ }), _, [] -> One (Own item)
  | ( ( Item_ref (owner, { kind = Type_item; _ })
      | Self_ref { desc = Ty_con (owner, _); _ } ),
      _,
      [ (n : name) ] ) ->
      member_constant ctx first owner n.desc
  | _ -> None_such

let constant_of ctx path =
  match
    fst
      (quietly ctx.env.st (fun () ->
           named_constant ctx (List.hd path)
             (walk ctx ~want:Values ~noun:"a constant" ~locals:false path)))
  with
  | One key -> Some key
  | Private _ | Several | None_such -> None

(* Computing (generics.constant-arguments) *)

type outcome =
  | Whole of int64
  | Truth of bool
  | Panic  (** At the constant's first use, by a unary [-]. *)
  | By_macro  (** Known once a macro's use is expanded. *)
  | No_value  (** An error, which the constant's declaration reports. *)

let declaration env key =
  Option.bind (Hashtbl.find_opt env.st.constants key)
    (fun (source : constant_source) ->
      Option.map
        (fun scope ->
          let ctx = module_ctx env scope in
          let self =
            match source.self with
            | None -> No_self
            | Some owner ->
                Impl_self
                  { desc = Ty_con (owner, []); loc = source.decl.name.loc }
          in
          ({ ctx with self }, source.decl))
        (Smap.find_opt source.read_in env.scopes))

(* The value of a constant expression of the type [name], read in [ctx]. *)
let rec value_of ctx name (e : Ast.expr) =
  let whole text =
    match Option.bind (Ints.of_name name) (fun k -> literal k text) with
    | Some v -> Whole v
    | None -> No_value
  in
  match (e.desc, Ints.of_name name) with
  | Int text, _ -> whole text
  | Bool b, None when name = "bool" -> Truth b
  (* numbers.negative-literals: a [-] directly before a literal is part of it. *)
  | Unary (Neg, { desc = Int text; loc }), _
    when loc.line = e.loc.line && loc.col = e.loc.col + 1 ->
      whole ("-" ^ text)
  | Unary (Neg, x), Some k -> (
      match value_of ctx name x with
      | Whole v -> (
          match Ints.neg k v with
          | n -> Whole n
          | exception Fault.Panic _ -> Panic)
      | o -> o)
  | (Name _ | Field _), kind -> (
      match
        Option.map (compute ctx.env) (Option.bind (path_of e) (constant_of ctx))
      with
      | Some (Value (t, v)) when t = name -> (
          match kind with Some _ -> whole v | None -> Truth (v = "true"))
      | Some (Panics t) when t = name -> Panic
      | Some (Written t) when t = name -> By_macro
      | Some _ | None -> No_value)
  | Macro_use _, _ -> By_macro
  | _ -> No_value

(* generics.constant-arguments: a constant, computed once. One that a cycle
   reaches computes nothing: the cycle is its declaration's error
   (declarations.constant-cycles). *)
and compute env key =
  match Hashtbl.find_opt env.st.computed key with
  | Some c -> c
  | None ->
      Hashtbl.replace env.st.computed key (Unknown None);
      let c =
        match declaration env key with
        | None -> Unknown None
        | Some (ctx, c) -> compute_decl ctx c
      in
      Hashtbl.replace env.st.computed key c;
      c

(* A constant of an integer type or [bool] has a value of it, and one of
   another type has none, which a value argument can't take (E0311), unless
   its type has an error of its own. One whose part breaks after its [=] has
   no value, and a value argument that names it has the error type, whatever
   its type (errors.broken-parts). *)
and compute_decl ctx (c : Ast.const_decl) =
  match c.ty.desc with
  | _ when c.value = None -> Unknown None
  | Ty_named ([ n ], []) when List.mem n.desc value_type_names -> (
      match (Option.map (value_of ctx n.desc) c.value, Ints.of_name n.desc) with
      | Some (Whole v), Some k -> Value (n.desc, Ints.to_string k v)
      | Some (Truth b), None -> Value (n.desc, string_of_bool b)
      | Some Panic, _ -> Panics n.desc
      | Some By_macro, _ -> Written n.desc
      | _ -> Unknown (Some n.desc))
  | Ty_named ([ n ], []) when is_primitive n.desc -> Unknown (Some n.desc)
  | Ty_named (path, _) -> (
      match
        quietly ctx.env.st (fun () ->
            walk ctx ~want:Types ~noun:"a type" ~locals:false path)
      with
      | (Broken_ref, _, _), _ | _, true -> Unknown None
      | _ -> Unknown (Some (dotted_path path)))
  | Ty_int _ | Ty_bool _ | Ty_macro _ | Ty_splice _ -> Unknown None
  | Ty_tuple _ | Ty_record _ | Ty_spread _ | Ty_fn _ | Ty_handler _ ->
      Unknown (Some "a compound type")
