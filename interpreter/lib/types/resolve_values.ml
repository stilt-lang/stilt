(* Value parameters and value arguments (generics.value-parameters, generics.value-arguments and generics.constant-arguments). *)

open Hir
open Resolve_context
open Resolve_paths
open Resolve_constants

let value_type (t : ty) =
  match t.desc with
  | Ty_con ({ home; name }, [])
    when home = prelude && List.mem name value_type_names ->
      Some name
  | _ -> None

let array_item = { home = "std.array"; name = "Array" }

(* Declaring *)

(* generics.value-parameters: a value parameter [n: T], whose type [t] is an integer type
   or [bool] (E0345), and whose name no other generic of its list, nor of its
   impl, has (E0208). The module is in the meta tier (generics.meta-tier). *)
let declare ctx (n : name) (t : ty) =
  meta ctx;
  if t.desc <> Ty_error && Option.is_none (value_type t) then
    errorf ctx Code.e0345 t.loc
      "a value parameter's type is an integer type or `bool`, whose values \
       compare exactly, so that two types with equal arguments are one type";
  if is_primitive n.desc then
    errorf ctx Code.e0210 n.loc "`%s` is a primitive type name" n.desc;
  let v = fresh ctx n in
  if
    List.mem_assoc n.desc ctx.value_params || List.mem_assoc n.desc ctx.row_vars
  then (
    errorf ctx Code.e0208 n.loc "`%s` is already a generic here" n.desc;
    (ctx, v))
  else ({ ctx with value_params = (n.desc, (v, t)) :: ctx.value_params }, v)

(* Arguments *)

(* E0347: [what] is given for a value parameter. *)
let misplaced ctx (arg : Ast.ty) what =
  errorf ctx Code.e0347 arg.loc
    "%s, which can't be given for a value parameter: give a literal, a \
     constant or a value parameter"
    what;
  Ty_error

let wrong_type ctx (arg : Ast.ty) what found expected =
  errorf ctx Code.e0311 arg.loc
    "expected a value of `%s` for this value parameter, found %s of `%s`"
    expected what found;
  Ty_error

(* generics.array-sizes: an array's size is never negative. *)
let sized ctx ~size (arg : Ast.ty) v =
  if size && String.length v > 0 && v.[0] = '-' then (
    errorf ctx Code.e0347 arg.loc
      "an array's size is never negative, and this one is %s" v;
    Ty_error)
  else Ty_value v

let literal_arg ctx ~size expected (arg : Ast.ty) =
  match (arg.desc, expected) with
  | _, None -> Ty_error
  | Ty_bool b, Some "bool" -> Ty_value (string_of_bool b)
  | Ty_bool _, Some e -> wrong_type ctx arg "a literal" "bool" e
  | Ty_int _, Some "bool" -> wrong_type ctx arg "a literal" "{integer}" "bool"
  | Ty_int text, Some e -> (
      match int_value e text with
      | Some v -> sized ctx ~size arg v
      | None ->
          errorf ctx Code.e0320 arg.loc "the literal %s doesn't fit in `%s`"
            text e;
          Ty_error)
  | _ -> Ty_error

(* A [lower] name given for a value parameter: a value parameter in scope,
   whose type is the parameter's (E0311), and anything else that the name
   means there is E0347 (generics.value-arguments). *)
let lower_arg ctx expected (n : name) (arg : Ast.ty) =
  if is_primitive n.desc then misplaced ctx arg ("`" ^ n.desc ^ "` is a type")
  else
    match List.assoc_opt n.desc ctx.value_params with
    | Some (v, t) -> (
        match (value_type t, expected) with
        | Some found, Some e when found <> e ->
            wrong_type ctx arg ("the value parameter `" ^ n.desc ^ "`") found e
        | Some _, Some _ -> Ty_param v
        | _ -> Ty_error)
    | None -> (
        match lookup ctx Values ~locals:true n.desc with
        | Some Broken_ref -> Ty_error
        | Some m ->
            misplaced ctx arg
              (Printf.sprintf "`%s` is %s" n.desc (describe_meaning m))
        | None when List.mem_assoc n.desc ctx.row_vars ->
            misplaced ctx arg (Printf.sprintf "`%s` is a row variable" n.desc)
        | None ->
            unknown_name ctx ~name:n.desc n.loc "unknown name `%s`" n.desc;
            Ty_error)

(* A path given for a value parameter: a constant of its type (E0311),
   computed, whose computation doesn't panic (E0347). *)
let constant_arg ctx ~size expected path (arg : Ast.ty) =
  let report (n : name) what =
    ignore (misplaced ctx arg (Printf.sprintf "`%s` is %s" n.desc what))
  in
  match
    walk ctx ~want:Values ~noun:"a constant" ~misplaced:report ~locals:false
      path
  with
  | Broken_ref, _, _ -> Ty_error
  | walked -> (
      match (named_constant ctx (List.hd path) walked, expected, walked) with
      | _, None, _ -> Ty_error
      | Private home, _, (_, _, rest) ->
          let last = List.nth rest (List.length rest - 1) in
          errorf ctx Code.e0213 last.loc "`%s` is private to module `%s`"
            (dotted_path path) home;
          Ty_error
      | Several, _, (_, _, rest) ->
          let last = List.nth rest (List.length rest - 1) in
          errorf ctx Code.e0319 last.loc
            "`%s` is a member of several traits that the type implements; \
             rename it in one of them"
            last.desc;
          Ty_error
      | None_such, _, (m, last, []) ->
          misplaced ctx arg
            (Printf.sprintf "`%s` is %s" last.desc (describe_meaning m))
      | None_such, _, _ ->
          misplaced ctx arg
            (Printf.sprintf "`%s` is no constant" (dotted_path path))
      | One key, Some e, _ -> (
          let shown = Printf.sprintf "the constant `%s`" (dotted_path path) in
          match compute ctx.env key with
          | Value (t, v) when t = e -> sized ctx ~size arg v
          | Panics t when t = e ->
              errorf ctx Code.e0347 arg.loc
                "computing `%s` panics, so it gives this argument no value"
                (dotted_path path);
              Ty_error
          | Written t when t = e ->
              errorf ctx Code.e0347 arg.loc
                "a macro's use writes the value of `%s`, or part of it, which \
                 a type can't read"
                (dotted_path path);
              Ty_error
          | (Value (t, _) | Panics t | Written t | Unknown (Some t)) when t <> e
            ->
              wrong_type ctx arg shown t e
          | Unknown _ | Value _ | Panics _ | Written _ -> Ty_error))

(* Whether a name is a [lower] identifier's, whose first letter after its
   underscores is lowercase (lexical.case). *)
let is_lower name =
  match Seq.find (fun c -> c <> '_') (String.to_seq name) with
  | Some 'a' .. 'z' -> true
  | _ -> false

(* generics.value-arguments: the argument [arg] given for a value parameter whose type
   is named [expected], [None] when that type has an error. [size] tells
   whether it is an array's size (generics.array-sizes). *)
let value_arg ctx ~size expected (arg : Ast.ty) =
  match arg.desc with
  | Ty_int _ | Ty_bool _ -> literal_arg ctx ~size expected arg
  | Ty_named ([ n ], []) when is_lower n.desc -> lower_arg ctx expected n arg
  | Ty_named (path, []) -> constant_arg ctx ~size expected path arg
  | Ty_named (_, _ :: _)
  | Ty_tuple _ | Ty_record _ | Ty_spread _ | Ty_fn _ | Ty_handler _ | Ty_macro _
  | Ty_splice _ ->
      misplaced ctx arg "a type is given"

(* generics.value-arguments: a type parameter takes a type, so a value given for one,
   a literal, a constant or a value parameter, is E0347, and so is any other
   name that means no type there. *)
let not_a_type ctx (arg : Ast.ty) what =
  errorf ctx Code.e0347 arg.loc "%s, but a type parameter takes a type" what

let type_arg_misplaced ctx (arg : Ast.ty) =
  match arg.desc with
  | Ty_int text -> Some (Printf.sprintf "%s is a value" text)
  | Ty_bool b -> Some (Printf.sprintf "%b is a value" b)
  | Ty_named ([ n ], []) when List.mem_assoc n.desc ctx.value_params ->
      Some (Printf.sprintf "`%s` is a value parameter" n.desc)
  | _ -> None
