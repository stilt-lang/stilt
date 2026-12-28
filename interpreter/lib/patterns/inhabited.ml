module T = Types

let is_prelude ty name =
  match T.resolve ty with
  | Con (item, _) -> item = T.prelude_item name
  | _ -> false

let subst (info : Env.type_info) args t =
  if List.length info.params = List.length args then
    T.subst (List.combine info.params args) [] t
  else T.Error

let array_size ty =
  Option.bind (Check_arrays.parts ty) (fun (_, size) ->
      Check_arrays.known_size size)

(* The types met while a type is read, and those shown to have values: a declared type with
   arguments that stand for its own, or a type parameter with a record bound. *)
type state = {
  env : Env.t;
  met : (T.ty, unit) Hashtbl.t;
  shown : (T.ty, unit) Hashtbl.t;
}

(* Meets a type, and tells whether it is shown to have values so far. *)
let meet st ty =
  Hashtbl.replace st.met ty ();
  Hashtbl.mem st.shown ty

(* Whether a type has values, as far as the types shown so far tell, meeting every type it
   reads. *)
let rec has_values st ty =
  match T.resolve ty with
  | _ when is_prelude ty "Never" -> false
  | Tuple ts -> List.for_all (has_values st) ts
  | Record fields -> List.for_all (fun (_, t) -> has_values st t) fields
  | t when Option.is_some (Check_arrays.parts t) -> (
      match array_size t with
      | Some k when k <= 0 -> k = 0
      | Some _ -> has_values st (fst (Option.get (Check_arrays.parts t)))
      (* A size that isn't known here may be 0. *)
      | None -> true)
  | Con (item, args) -> (
      match Env.type_info st.env item with
      | Some { def = Variants _ | Record _; _ } ->
          meet st (T.Con (item, List.map (standing st) args))
      | Some { def = Builtin; _ } | None -> true)
  | Param _ as t when Option.is_some (Env.record_fields st.env t) -> meet st t
  | Param _ | App _ | Spread _ | Fn _ | Forall _ | Handler _ | Var _ | Value _
  | Error ->
      true

(* What stands for an argument of a declared type: a value itself, which an array's size may
   be, and [()] or [Never] for a type, by whether it has values. *)
and standing st arg =
  match T.resolve arg with
  | Value _ as v -> v
  | t -> if has_values st t then T.unit else T.never

(* Whether one of the constructors of a type met has fields whose types all have values. *)
let builds st ty =
  let all = List.for_all (has_values st) in
  match ty with
  | T.Con (item, args) -> (
      match Env.type_info st.env item with
      | Some ({ def = Variants vs; _ } as info) ->
          List.exists
            (fun (_, payload) -> all (List.map (subst info args) payload))
            vs
      | Some ({ def = Record fields; _ } as info) ->
          all (List.map (fun (_, t) -> subst info args t) fields)
      | Some { def = Builtin; _ } | None -> true)
  | t ->
      let fields = Env.record_fields st.env t in
      all (List.map snd (Option.value ~default:[] fields))

(* The types that have values are the smallest set such that a type has values when one of its
   constructors has fields whose types all have values. Whether a declared type has values
   depends only on its value arguments and on which of its other arguments have values, so the
   set is built over a type constructor and that choice, which are finitely many: each type met
   is tried with [()] or [Never] for an argument, until no try adds a type. *)
let inhabited env ty =
  let st = { env; met = Hashtbl.create 16; shown = Hashtbl.create 16 } in
  let rec settle () =
    let size = (Hashtbl.length st.met, Hashtbl.length st.shown) in
    let answer = has_values st ty in
    Hashtbl.fold (fun t () types -> t :: types) st.met []
    |> List.iter (fun t -> if builds st t then Hashtbl.replace st.shown t ());
    if (Hashtbl.length st.met, Hashtbl.length st.shown) = size then answer
    else settle ()
  in
  settle ()
