open Model_json
include Model_context

let param = tag "param" [ Str "T" ]
let pure = Arr [ Bool false; Null; Arr [] ]

(* A type of [std.meta]. A shape and its accessors hold nothing that a run reads but the
   position of a field or a case (meta.shapes, Model_reflection), and only a macro's run reads
   code, so what a quote makes when the program runs is [()], and a name its text
   (macros.tokens-and-code). *)
let reflected = function
  | "Field" | "Case" -> tag "int" [ Str "i64" ]
  | "Name" -> Str "str"
  | "Shape" | "Integer" | "Convert" | "Sized" | "Fields" | "Cases" | "Expr"
  | "Pattern" | "Type" | "FieldInit" ->
      Str "unit"
  | _ -> outside "a type the model lacks"

let rec ty cx (t : Types.ty) =
  match norm t with
  | Con ({ home = "std.prelude"; name }, [])
    when List.mem name Types.integer_types ->
      tag "int" [ Str name ]
  | Con ({ home = "std.prelude"; name = ("bool" | "str") as name }, []) ->
      Str name
  | Con ({ home = "std.prelude"; name = ("f32" | "f64") as name }, []) ->
      tag "float" [ Str name ]
  | Con ({ home = "std.prelude"; name = "Never" }, []) -> Str "never"
  | Con ({ home = "std.prelude"; name = "List" }, [ e ]) ->
      tag "list" [ ty cx e ]
  | Con ({ home = "std.prelude"; name = "Map" }, [ k; v ]) when key cx k ->
      tag "map" [ ty cx k; ty cx v ]
  (* traits.hash-follows-written-eq: a map whose keys have impls that the program writes is
     the list of its entries, each with its key's hash (Model_keys). *)
  | Con ({ home = "std.prelude"; name = "Map" }, [ k; v ]) ->
      tag "list"
        [ tag "tuple" [ Arr [ tag "int" [ Str "u64" ]; ty cx k; ty cx v ] ] ]
  | Con ({ home = "std.prelude"; name = "Set" }, [ e ]) when key cx e ->
      tag "set" [ ty cx e ]
  (* views.what-view-is: a view of a viewable type (views.viewable-types). *)
  | Con ({ home = "std.view"; name = "View" }, [ t ]) -> tag "view" [ ty cx t ]
  | Con ({ home = "std.prelude"; name = "Set" }, _) ->
      outside
        "a set whose elements the calculus may not compare as the program does"
  | Con (({ home = "std.lazy" | "std.task"; _ } as i), [ t ])
  | Con (({ home = "std.view"; name = "Iter" } as i), [ t ]) ->
      library cx i t
  | Tuple [] -> Str "unit"
  | Tuple ts -> tag "tuple" [ Arr (List.map (ty cx) ts) ]
  | Fn (ps, r, rw, _) -> fn_ty cx ps r rw
  (* shared.std-sync: a handle names a cell of the world; tasks.sequential-run: the
     handlers of [async] hold nothing a run reads. *)
  | Con ({ home = "std.sync"; name = "Shared" }, [ t ]) ->
      tag "shared" [ ty cx t ]
  | Handler h when h.eff = async_item -> Str "unit"
  | Record fields -> tag "record" [ Str (anonymous cx fields) ]
  | Con (i, args) when i = array_item ->
      tag "record" [ Str (array_record cx args) ]
  | Con ({ home = "std.meta"; name }, _) -> reflected name
  | Handler h -> tag "record" [ Str (handler_record cx h) ]
  | Con (i, args) -> (
      let named kind =
        match declared_args cx i args with
        | name, [] -> tag kind [ Str name ]
        | name, args -> tag kind [ Str name; Arr args ]
      in
      match Env.type_info cx.env i with
      | Some { Env.def = Env.Record _; _ } when declared_record i ->
          named "record"
      | Some { Env.def = Env.Variants _; _ } -> named "variant"
      | _ -> outside "a type the model lacks")
  (* A type parameter of a generic type, in its declaration. *)
  | Param v -> tag "param" [ Str v.name ]
  | _ -> outside "a type the model lacks"

(* A record of the library that the calculus declares of its own, with one type parameter,
   [T], at the argument [t] (formal/Stilt/Typing/Tasks.lean). tasks.sequential-run: a task's
   handle holds the value it ended with, and a scope holds nothing.
   polymorphism.lazy-unobservable: no program can tell when a lazy value's function runs, or
   how often, and its row is empty, so a [Lazy<T>] is the record of its [fn() -> T];
   polymorphism.lazy-waits-for-nothing: a [when] that runs while a lazy value is computed
   panics, which a call of its function doesn't show. *)
and library cx (i : Hir.item) t =
  let fields =
    match i.name with
    | "Task" -> [ ("value", param) ]
    | "Scope" -> []
    | "Lazy" ->
        cx.lazy_met <- true;
        [ ("get", tag "fn" [ Arr []; param; pure ]) ]
    | "Iter" ->
        (* views.laziness: an iterator is the record of the function that asks for its next
           element and the iterator of the rest (formal/Stilt/Typing/Iters.lean). *)
        let option = { Hir.home = "std.prelude"; name = "Option" } in
        let name = declared cx option [ Types.Tuple [] ] in
        let rest = tag "record" [ Str (item_name i); Arr [ param ] ] in
        let step =
          tag "variant"
            [ Str name; Arr [ tag "tuple" [ Arr [ param; rest ] ] ] ]
        in
        [ ("next", tag "fn" [ Arr []; step; pure ]) ]
    | _ -> outside "the type %s" (item_name i)
  in
  let name = item_name i in
  (if not (List.mem_assoc name cx.handlers) then
     let fields = Arr (List.map (fun (f, t) -> Arr [ Str f; t ]) fields) in
     cx.handlers <-
       (name, Arr [ Str name; fields; Arr [ Str "T" ] ]) :: cx.handlers);
  tag "record" [ Str name; Arr [ ty cx t ] ]

(* A function type. *)
and fn_ty cx ps r rw =
  let params =
    List.concat_map
      (fun (m, t) ->
        List.map
          (fun (m, _, t) -> Arr [ mode m; t ])
          (param_parts cx (m, "", t)))
      ps
  in
  tag "fn" [ Arr params; ty cx r; row cx rw ]

(* The parameters the calculus writes for a parameter of mode [m], name [n] and type [t]:
   itself, or for an [inout] one of a view type, which is writable, three: its source's
   place, [inout], and its part's start and end (projections.writable-bindings). *)
and param_parts cx (m, n, t) =
  match (m, viewed t) with
  | Ast.Inout, Some u ->
      let i64 = tag "int" [ Str "i64" ] in
      [
        (Ast.Inout, n, ty cx u); (Let, n ^ "/start", i64); (Let, n ^ "/end", i64);
      ]
  | _ -> [ (m, n, ty cx t) ]

(* A parameter's declarations, [[mode, name, type, null]] for each part. *)
and param_decls cx (m, n, t) =
  List.map
    (fun (m, n, t) -> Arr [ mode m; Str n; t; Null ])
    (param_parts cx (m, n, t))

(* A type the calculus declares: a record or a variant type, at its arguments. *)
and declared cx (i : Hir.item) args = fst (declared_args cx i args)

(* A record or a variant type, at its arguments: declared once, with its type
   parameters, which each use gives its arguments (declarations.type-parameters
   and declarations.type-arguments), when every part of its declaration is a form
   of the calculus there; and otherwise, as for a type with value parameters, once
   for each list of arguments, named by them. *)
and declared_args cx (i : Hir.item) args =
  if generic cx i args then (item_name i, List.map (ty cx) args)
  else (declared_at cx i args, [])

(* Whether the calculus declares [i] once, with its type parameters: decided at
   the first use, by writing its declaration's types at its parameters. *)
and generic cx (i : Hir.item) args =
  let value a = match norm a with Types.Value _ -> true | _ -> false in
  match List.find_opt (fun inst -> inst.item = i) cx.types with
  | Some inst -> inst.generic && not (List.exists value args)
  | None -> (
      let ps = params cx i in
      let parts =
        match Env.type_info cx.env i with
        | Some { Env.def = Env.Record fields; _ } when declared_record i ->
            Some (List.map snd fields)
        | Some { Env.def = Env.Variants ctors; _ } ->
            Some (List.concat_map snd ctors)
        | _ -> None
      in
      match parts with
      | Some parts
        when ps <> []
             && List.length ps = List.length args
             && not (List.exists value args) -> (
          let inst =
            {
              key = item_name i;
              item = i;
              args = List.map (fun v -> Types.Param v) ps;
              generic = true;
            }
          in
          cx.types <- inst :: cx.types;
          try
            List.iter (fun t -> ignore (ty cx t)) parts;
            true
          with Outside _ ->
            cx.types <- List.filter (fun j -> j != inst) cx.types;
            false)
      | _ -> false)

(* A type the calculus declares once for each list of arguments, named by them. *)
and declared_at cx (i : Hir.item) args =
  (match Env.type_info cx.env i with
  | Some { Env.params; def = Env.Variants _; _ }
    when List.length params = List.length args ->
      ()
  | Some { Env.params; def = Env.Record _; _ }
    when List.length params = List.length args && declared_record i ->
      ()
  | Some { Env.def = Env.Record _; _ } -> outside "a record of the library"
  | Some { Env.def = Env.Variants _; _ } ->
      outside "a variant type with arguments of another number"
  | _ -> outside "the type %s" (item_name i));
  if List.exists has_param args then
    outside "a type at a parameter of a type declared at its arguments";
  let key =
    match args with
    | [] -> item_name i
    | _ ->
        item_name i ^ "<"
        ^ String.concat ", " (List.map (type_arg cx) args)
        ^ ">"
  in
  if not (List.exists (fun inst -> inst.key = key) cx.types) then
    cx.types <- { key; item = i; args; generic = false } :: cx.types;
  key

(* An anonymous record type, which the calculus declares as a record named by the type's
   own text, [{ f: T, … }], with its fields in the alphabetical order of their names
   (records.anonymous-types and records.field-order), a name no declaration can have. *)
and anonymous cx fields =
  let field (f, t) = f ^ ": " ^ Model_json.to_string (ty cx t) in
  let key = "{ " ^ String.concat ", " (List.map field fields) ^ " }" in
  if not (List.exists (fun inst -> inst.key = key) cx.types) then
    cx.types <-
      { key; item = Types.anonymous; args = [ Record fields ]; generic = false }
      :: cx.types;
  key

(* An array type, which the calculus declares as a record named by the type's own text,
   [std.array.Array<T, n>], of one field, the list of its elements (generics.arrays). *)
and array_record cx args =
  let key =
    item_name array_item ^ "<"
    ^ String.concat ", " (List.map (type_arg cx) args)
    ^ ">"
  in
  if not (List.exists (fun inst -> inst.key = key) cx.types) then
    cx.types <- { key; item = array_item; args; generic = false } :: cx.types;
  key

(* The record the calculus declares for a record type: a declared record's instance, an
   anonymous record type's own, or an array's. *)
and record_name cx t =
  match norm t with
  | Con (i, args) when i = array_item -> array_record cx args
  | Con (i, args) when declared_record i -> declared cx i args
  | Record fields -> anonymous cx fields
  | _ -> outside "a record of a type the model lacks"

(* Whether a type parameter occurs in a type. *)
and has_param t =
  match norm t with
  | Param _ -> true
  | Con (_, ts) | Tuple ts -> List.exists has_param ts
  | Record fs -> List.exists (fun (_, t) -> has_param t) fs
  | Fn (ps, r, _, _) ->
      List.exists (fun (_, t) -> has_param t) ps || has_param r
  | _ -> false

(* The type arguments the calculus writes a record type with. *)
and record_args cx t =
  match norm t with
  | Con (i, args) when declared_record i -> snd (declared_args cx i args)
  | _ -> []

(* The type parameters of a declared type, by their names. *)
and type_params cx inst =
  if inst.generic then
    Arr (List.map (fun (v : Hir.var) -> Str v.name) (params cx inst.item))
  else Arr []

(* A type argument as an instance's name writes it: a type as the calculus has it, and a
   value argument as written (generics.value-parameters). *)
and type_arg cx a =
  match norm a with
  | Value text -> text
  (* traits.constructor-parameters: a constructor, as a constructor parameter's argument. *)
  | Con (i, []) when is_ctor cx i -> item_name i
  | a -> Model_json.to_string (ty cx a)

and is_ctor cx i =
  match Env.type_info cx.env i with
  | Some { params = _ :: _; _ } -> true
  | _ -> false

and row cx r =
  let io, raise = flat r in
  let raise = match raise with None -> Null | Some t -> ty cx t in
  let user (e, _) = e <> async_item in
  match List.filter user (Types.row_contents r).effects with
  | [] -> Arr [ Bool io; raise; Arr [] ]
  | effects ->
      let key (e, args) = Str (effect_key cx e args) in
      Arr [ Bool io; raise; Arr []; Arr (List.map key effects); Null ]

(* What an operation gives in the calculus, whose operations have no row: its result, or, for
   one whose row raises an error, a [Result] of the two. An operation's raise is the
   performance's alone (handlers.with), so the performance raises the error it is given. *)
and op_result b r =
  match (Types.row_contents r).raise with
  | None -> b
  | Some err -> Types.Con ({ home = "std.prelude"; name = "Result" }, [ b; err ])

(* An effect's operations at its arguments: each with its parameters as one value, [()]
   for none and a tuple for several, its result and its own row
   (handlers.declaring-effect). *)
and operations cx (eff : Hir.item) args =
  match Env.effect_info cx.env eff with
  | Some info when List.length info.eparams = List.length args ->
      let at = List.combine info.eparams args in
      let sub t = Types.subst at [] t in
      let param (_, t) = sub t in
      let one (name, (o : Env.operation_sig)) =
        let arg =
          match o.op_params with
          | [ p ] -> param p
          | ps -> Types.Tuple (List.map param ps)
        in
        (name, arg, sub o.op_ret, Types.subst_row at [] o.op_row)
      in
      List.map one info.ops
  | _ -> outside "the effect %s" (item_name eff)

(* An effect at its arguments, which the calculus declares once, named by them. *)
and effect_key cx (eff : Hir.item) args =
  let key =
    match args with
    | [] -> item_name eff
    | _ ->
        item_name eff ^ "<"
        ^ String.concat ", " (List.map (type_arg cx) args)
        ^ ">"
  in
  if not (List.mem_assoc key cx.effects) then (
    cx.effects <- (key, Null) :: cx.effects;
    let op (name, a, b, r) =
      Arr [ Str name; Arr [ ty cx a; ty cx (op_result b r) ] ]
    in
    let decl = Arr [ Str key; Arr (List.map op (operations cx eff args)) ] in
    cx.effects <- (key, decl) :: List.remove_assoc key cx.effects);
  key

(* The row of a handler's body for an operation of the row [r]: the operation's, and what the
   handler's type performs beyond it (handlers.handler-types). *)
and body_row (h : Types.handler) r =
  let own = Types.row_contents r and beyond = Types.row_contents h.hrow in
  let news = List.filter (fun e -> not (List.mem e own.effects)) in
  {
    beyond with
    io = own.io || beyond.io;
    raise = own.raise;
    effects = own.effects @ news beyond.effects;
  }

(* The row of the closure that a body is in the calculus, which gives the operation's error
   as a value ([op_result]) and holds [resume] when the handler takes control. *)
and clause_row cx (h : Types.handler) b r =
  let own = body_row h r in
  if own.raise <> None && h.answer <> None then
    outside "an operation that raises, of a handler that takes control";
  let resume =
    match h.answer with None -> Null | Some a -> Arr [ ty cx b; ty cx a ]
  in
  match row cx { own with raise = None } with
  | Arr (io :: raise :: vars :: effects) ->
      let effects = match effects with e :: _ -> e | [] -> Arr [] in
      Arr [ io; raise; vars; effects; resume ]
  | r -> r

(* A handler type, which the calculus declares as a record of closures, one for each
   operation under its name: each takes the operation's argument and gives its result, or the
   [with]'s for a handler that takes control (handlers.handler-types and handlers.resuming). *)
and handler_record cx (h : Types.handler) =
  let eff = effect_key cx h.eff h.hargs in
  let answer = Option.map (ty cx) h.answer in
  let key =
    "handler " ^ eff
    ^ (match answer with
      | Some r -> " -> " ^ Model_json.to_string r
      | None -> "")
    ^
    match row cx h.hrow with
    | Arr [ Bool false; Null; Arr [] ] -> ""
    | r -> " / " ^ Model_json.to_string r
  in
  if not (List.mem_assoc key cx.handlers) then (
    cx.handlers <- (key, Null) :: cx.handlers;
    let field (name, a, b, r) =
      let gives = Option.value h.answer ~default:(op_result b r) in
      let a = Arr [ Arr [ Str "let"; ty cx a ] ] in
      Arr [ Str name; tag "fn" [ a; ty cx gives; clause_row cx h b r ] ]
    in
    let fields = List.map field (operations cx h.eff h.hargs) in
    cx.handlers <-
      (key, Arr [ Str key; Arr fields ]) :: List.remove_assoc key cx.handlers);
  key

let with_args = function [] -> [] | args -> [ Arr args ]
