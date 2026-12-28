(* Effects and handlers as the calculus writes them (formal/Stilt/Handling.lean): a
   performance, a handler literal, a [with] and a [resume]. What a handler's body writes
   to the output, and the shared values it changes, stay in the world the performance
   resumes in. *)

open Model_json
open Model_types
open Model_ops
open Model_forms

type callbacks = {
  expr : Tast.expr -> Model_json.t;
  block : Tast.block -> Model_json.t;
}

(* The operation [name] among an effect's, or among a handler's. *)
let operation name ops =
  match List.find_opt (fun (n, _, _, _) -> n = name) ops with
  | Some op -> op
  | None -> outside "an operation its effect lacks"

(* [Ok(x)] or [Err(x)] of the type [t], a [Result]: a value, and an arm that binds [x]. *)
let result_type cx t =
  match norm t with
  | Con (i, args) -> declared_args cx i args
  | _ -> outside "a result"

let result cx t ctor x =
  let name, args = result_type cx t in
  tag "variant" ((Str name :: with_args args) @ [ Str ctor; Arr [ x ] ])

let result_arm cx t ctor x body =
  let bind = tag "bind" [ Str x ] in
  let pattern =
    tag "variant" [ Str (fst (result_type cx t)); Str ctor; Arr [ bind ] ]
  in
  Arr [ pattern; Arr [ Str x ]; body ]

(* The value of a performance, [call], of an operation of the result [b] and the row [r]. The
   calculus's operations have no row, and [with] gives a raise of a handler's body to its own
   context, where handlers.with gives it to the performance alone. So such a body gives a
   [Result], an encoding, and the performance raises the error it holds. *)
let performed cx (loc : Ast.loc) b r call =
  match (Types.row_contents r).raise with
  | None -> call
  | Some _ ->
      let t = op_result b r in
      let given = temp "given" loc and raised = temp "raised" loc in
      let again = tag "raise" [ var_e raised ] in
      let arms =
        [
          result_arm cx t "Ok" given (var_e given);
          result_arm cx t "Err" raised again;
        ]
      in
      tag "match" [ call; ty cx b; Arr arms ]

(* [E.op(args)]: its arguments as one value, [()] for none and a tuple for several
   (handlers.performing-operation). *)
let perform cb cx (e : Tast.expr) eff name targs (args : Tast.arg list) =
  let key = effect_key cx eff targs in
  let arg =
    match args with
    | [ a ] -> cb.expr a.value
    | args ->
        op (Str "tuple") (List.map (fun (a : Tast.arg) -> cb.expr a.value) args)
  in
  let arg = match args with [] -> unit_e | _ -> arg in
  let _, _, b, r = operation name (operations cx eff targs) in
  performed cx e.loc b r (tag "perform" [ Str key; Str name; arg ])

(* [resume(v)], a performance of the reserved operation, whose value is the rest of the
   block's (handlers.resuming). *)
let resume cb v =
  let v = match v with Some x -> cb.expr x | None -> unit_e in
  tag "perform" [ Str "resume"; Str "resume"; v ]

(* The parameters of an operation's body, bound from its argument [arg] of the type [a]. *)
let params cx (a : Types.ty) result arg (ps : Tast.pattern list) body =
  let types =
    match (ps, norm a) with [ _ ], _ -> [ a ] | _, Tuple ts -> ts | _ -> []
  in
  if List.length types <> List.length ps then
    outside "an operation's parameters";
  let one i (p : Tast.pattern) t acc =
    let v =
      if List.length ps = 1 then arg
      else tag "field" [ arg; Str (string_of_int i) ]
    in
    match p.pat with
    | P_bind x -> tag "letIn" [ Str (var_name x); ty cx t; v; acc ]
    | _ -> tag "match" [ v; result; Arr [ arm cx p acc ] ]
  in
  let rec go i ps ts =
    match (ps, ts) with
    | p :: ps, t :: ts -> one i p t (go (i + 1) ps ts)
    | _ -> body
  in
  go 0 ps types

(* An operation's body as a closure: it takes the argument, binds it, and gives its value
   (handlers.handler-literals). One that raises is called in a closure that gives the value or
   the error it raises as a [Result], for the performance ([performed]). *)
let clause cb cx (e : Tast.expr) (h : Types.handler) (name, a, b, r)
    (f : Tast.expr) =
  match f.desc with
  | Closure (ps, _, body) -> (
      let arg = temp ("operation-" ^ name) e.loc in
      let closure arg result row body =
        let param = Arr [ Str "let"; Str arg; ty cx a; Null ] in
        tag "closure" [ Arr [ param ]; ty cx result; row; body ]
      in
      let gives = Option.value h.answer ~default:b in
      let own = body_row h r in
      let body = raises_in cx own (fun () -> cb.expr body) in
      let body = params cx a (ty cx gives) (var_e arg) ps body in
      let outer = clause_row cx h b r in
      match own.raise with
      | None -> closure arg gives outer body
      | Some err ->
          let t = op_result b r in
          let asked = temp ("asked-" ^ name) e.loc in
          let raised = temp ("raised-" ^ name) e.loc in
          let body = closure arg b (row cx own) body in
          let call = call_e cx body [ tag "value" [ var_e asked ] ] b in
          let ok = result cx t "Ok" (tag "try" [ call ]) in
          let err_ = result cx t "Err" (var_e raised) in
          closure asked t outer
            (tag "tryCatch" [ ok; ty cx err; Str raised; err_; ty cx t ]))
  | _ -> outside "an operation of a handler that isn't a closure literal"

(* A handler literal: the record of its operations' bodies (handlers.handler-literals). *)
let handler cb cx (e : Tast.expr) (h : Tast.handler) =
  match norm e.ty with
  | Handler ht ->
      let key = handler_record cx ht in
      let ops = operations cx ht.eff ht.hargs in
      let field (name, f) =
        Arr [ Str name; clause cb cx e ht (operation name ops) f ]
      in
      tag "record" [ Str key; Arr (List.map field h.ops) ]
  | _ -> outside "a handler of a type the model lacks"

(* [with h { block }] (handlers.with and handlers.resuming). A handler that takes control
   and drops the rest of the block lets go of the shared values a [when] in that rest
   holds (shared.when). *)
let with_ cb cx (h : Tast.expr) eff targs (b : Tast.block) =
  let key = effect_key cx eff targs in
  let control =
    match norm h.ty with
    | Handler { answer = Some _; _ } -> true
    | Handler _ -> false
    | _ -> outside "a handler of a type the model lacks"
  in
  let h = cb.expr h in
  let row = { cx.allowed with effects = (eff, targs) :: cx.allowed.effects } in
  tag "with"
    [ Str key; Bool control; h; allowing cx row (fun () -> cb.block b) ]

(* A handler literal, a [with] or a [resume]. *)
let form cb cx (e : Tast.expr) =
  match e.desc with
  | With (h, eff, _, b) when eff = async_item ->
      (* tasks.with-waits: the tasks under it have ended once its block has, in the
         sequential run, where each runs to its end when it starts. *)
      tag "asyncWith" [ cb.expr h; cb.block b ]
  | Handler h -> handler cb cx e h
  | With (h, eff, targs, b) -> with_ cb cx h eff targs b
  | Resume v -> resume cb v
  | _ -> outside "an expression the model lacks"
