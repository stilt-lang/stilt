(* What an export keeps of the code it is writing: the types, functions and effects it has met,
   and where that code is, by which [Model_types], which includes all of it, writes them. *)

include Model_basics

type instance = {
  key : string;
  item : Hir.item;
  args : Types.ty list;
  generic : bool;
}

type target =
  | Function of Hir.item
  | Member of Hir.item * string
  | Impl of Hir.item * Hir.item * string
  | Default of Hir.item * Hir.item * string

type fn_instance = {
  fkey : string;
  target : target;
  types_of : (Hir.var * Types.ty) list;
  rows_of : (Hir.var * Types.row) list;
}

(* A projection's body written for one access (projections.when-projection-runs): its
   [yield p] calls [k] with [p] and the places the access threads through it, [extras], all
   [inout], and keeps what [k] gives in the one-element list [res], which the body ends
   with. *)
type access = {
  res : string;
  result : Types.ty;
  k : Tast.expr;
  extras : Tast.expr list;
}

(* What a writable binding stands for (projections.writable-bindings): the variable that
   holds its source, an [inout] parameter of the closure that its scope is, or of the
   function whose parameter it is, and the variables that hold its part's start and end
   in the source. *)
type writable = { src : string; start : string; stop : string; part : Types.ty }

type cx = {
  env : Env.t;
  program : Tast.program;
  args : string list;
  module_limits : (string * Ast.limit list) list;
  mutable types : instance list;
  mutable fns : fn_instance list;
  mutable reads_input : bool;
  mutable effects : (string * Model_json.t) list;
  mutable handlers : (string * Model_json.t) list;
  mutable lazy_met : bool;
  mutable when_met : bool;
  mutable raises : Types.ty option;
  mutable marked : bool;
  mutable helpers : (string * Model_json.t) list;
      (* The functions the export writes of its own: [par.fold]'s tree at each type. *)
  mutable projections : (Hir.item * (Env.fn_sig * Tast.fn_def * access)) list;
  mutable yielding : access option;
      (* The access of the projection whose body is being written. *)
  mutable writable : (string * writable) list;
      (* The bindings of a view type that write their sources, by their names: [var]s
         and [inout] parameters (projections.writable-bindings). *)
  mutable consts : (string * Tast.expr) list;
  mutable allowed : Types.row;
      (* The row the code being written may perform: its function's or closure's, with
         the effects of the [with]s around it and the error of a [catch] around it. *)
}

(* Runs [f] with [r] as the row the code it writes may perform. *)
let allowing cx r f =
  let saved = cx.allowed in
  cx.allowed <- r;
  Fun.protect ~finally:(fun () -> cx.allowed <- saved) f

(* Runs [f] where a call that raises is marked by a [try], or isn't (effects.marking). *)
let marking cx marked f =
  let saved = cx.marked in
  cx.marked <- marked;
  Fun.protect ~finally:(fun () -> cx.marked <- saved) f

(* Runs [f] with [r]'s error type as the error type of the code it writes, and [r] as the
   row that code may perform. *)
let raises_in cx r f =
  let saved = cx.raises in
  cx.raises <- snd (flat r);
  Fun.protect
    ~finally:(fun () -> cx.raises <- saved)
    (fun () ->
      marking cx false (fun () -> allowing cx (Types.row_contents r) f))

let params cx i =
  match Env.type_info cx.env i with Some info -> info.params | None -> []

let instantiated cx inst t =
  Types.subst (List.combine (params cx inst.item) inst.args) [] t

(* The calculus's key types (formal/Stilt/Maps.lean, [Ty.Key]), whose values a map compares
   part by part: the integer types, [bool], [str] and [()], whose [Eq] and [Hash] are built in,
   and the tuples, lists, records and variant types made of them whose impls are the
   structural ones, which the program writes for none of them (traits.structural-impls). *)
let key cx t =
  let written i name =
    Env.trait_impl cx.env ~trait:{ Hir.home = "std.prelude"; name } i <> None
  in
  let rec go seen t =
    match norm t with
    | Con ({ home = "std.prelude"; name }, []) ->
        List.mem name Types.integer_types || name = "bool" || name = "str"
    | Con ({ home = "std.prelude"; name = "List" }, [ e ]) -> go seen e
    | Con (i, [ e; _ ]) when i = array_item -> go seen e
    | Tuple ts -> List.for_all (go seen) ts
    | Record fields -> List.for_all (fun (_, t) -> go seen t) fields
    | Con (i, _) when List.mem i seen -> true
    | Con (i, args) when not (written i "Eq" || written i "Hash") -> (
        let sub t =
          instantiated cx { key = ""; item = i; args; generic = false } t
        in
        let parts ts = List.for_all (fun t -> go (i :: seen) (sub t)) ts in
        match Env.type_info cx.env i with
        | Some { Env.def = Env.Record fields; _ } when declared_record i ->
            parts (List.map snd fields)
        | Some { Env.def = Env.Variants ctors; _ } ->
            List.for_all (fun (_, ts) -> parts ts) ctors
        | _ -> false)
    | _ -> false
  in
  go [] t

(* The writable binding a variable is, if it is one. *)
let writable_of cx (v : Hir.var) = List.assoc_opt (var_name v) cx.writable

(* Records a writable binding by what it stands for. *)
let bind_writable cx (v : Hir.var) w =
  cx.writable <- (var_name v, w) :: cx.writable

(* Records an [inout] parameter of a view type as writable (projections.writable-bindings):
   the calculus writes it as three parameters, its source's place, [inout], and its part's
   start and end. *)
let writes cx (m : Ast.mode) (v : Hir.var) t =
  match (m, viewed t) with
  | Ast.Inout, Some u ->
      let n = var_name v in
      bind_writable cx v
        { src = n; start = n ^ "/start"; stop = n ^ "/end"; part = u }
  | _ -> ()
