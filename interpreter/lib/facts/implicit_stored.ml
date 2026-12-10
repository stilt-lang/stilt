(* Stored calls (facts.stored-calls): the calls through function values that no
   rule counts where the value is written. *)

open Tast
module T = Types
module N = Implicit_names

type site = { loc : Ast.loc; limits : Ast.limit list; what : string }

(* The limits of a function type, or of a polymorphic one's body
   (declarations.function-type-limits). *)
let rec type_limits ty =
  match T.resolve ty with
  | Fn (_, _, _, l) -> T.limits_of l
  | Forall p -> type_limits p.body
  | _ -> []

let erroneous ty = match T.resolve ty with Error -> true | _ -> false

(* What a value called, or given to a non-escaping parameter, is: [None] when
   the call counts where the value is written, as a closure literal, a function
   named as a value, a constructor or a parameter of [exempt] is, and otherwise
   what the value holds. A value of the error type is none, since no diagnostic
   arises from it (errors.error-type). *)
let rec stored ~exempt (f : expr) =
  match f.desc with
  | _ when erroneous f.ty -> None
  | Instantiate (f, _) | Generalize (_, f) -> stored ~exempt f
  | Closure _ | Callee _ | Constructor _ -> None
  | Local v when exempt v -> None
  | Local v -> Some (Printf.sprintf "the function value that `%s` holds" v.name)
  | Field (_, name) ->
      Some (Printf.sprintf "the function value of the field `%s`" name)
  | _ -> Some "a stored function value"

let callee_sig env : callee -> Env.fn_sig option = function
  | Function item -> N.signature env (Function item)
  | Member (owner, name) -> N.signature env (Member (owner, name))
  | Trait_method (trait, name, _) -> N.signature env (Built_in (trait, name))
  | Operation _ -> None

(* A stored function value given as the argument of a non-escaping parameter
   counts as a call through it, at the argument, since the callee calls it. *)
let passed env ~exempt c (args : arg list) =
  match callee_sig env c with
  | None -> []
  | Some s ->
      List.concat
        (List.mapi
           (fun i (a : arg) ->
             match (List.nth_opt (Env.passing s) i, stored ~exempt a.value) with
             | Some true, Some held ->
                 [
                   {
                     loc = a.value.loc;
                     limits = type_limits a.value.ty;
                     what = "this argument, which its call calls, is " ^ held;
                   };
                 ]
             | _ -> [])
           args)

let sites env ~exempt block =
  let found = ref [] in
  let add ss = found := List.rev_append ss !found in
  Walk.iter_block
    (fun (e : expr) ->
      match e.desc with
      | Call_value (f, _) -> (
          match stored ~exempt f with
          | Some held ->
              add
                [
                  {
                    loc = e.loc;
                    limits = type_limits f.ty;
                    what = "this calls " ^ held;
                  };
                ]
          | None -> ())
      (* A performance calls its handler's operation, whose type names no
         limit. *)
      | Call (Operation (eff, name), _, _, _) ->
          add
            [
              {
                loc = e.loc;
                limits = [];
                what =
                  Printf.sprintf
                    "this performs `%s.%s`, which calls its handler" eff.name
                    name;
              };
            ]
      | Call (c, _, args, _) | Project (c, _, args, _) ->
          add (passed env ~exempt c args)
      | _ -> ())
    block;
  List.rev !found

let open_for limit s = not (List.mem limit s.limits)

(* The natives that call a stored function value whose type names no limit. *)
let native = function
  | N.Member ({ home = "std.lazy"; name = "Lazy" }, "get")
  | Function { home = "std.task"; name = "spawn" }
  | Member ({ home = "std.task"; name = "Scope" }, "spawn") ->
      true
  | _ -> false
