(* The functions whose rows lack a raise, and what each body reports once those
   rows raise the error type (errors.rows-that-lack-a-raise). *)

type body = {
  file : string;
  at : Ast.loc;
  errors : Diagnostic.t list;
  later : Diagnostic.t list;
  own_raise : Diagnostic.t option;
  lacking : Env.row_owner option;
}

type kept = file:string -> Ast.loc -> Diagnostic.t option

module Rows = Set.Make (struct
  type t = Env.row_owner

  let compare = compare
end)

let lacking env ~raises (s : Env.fn_sig) (owner : Env.row_owner) =
  let names (row : Types.row) = Option.is_some row.raise in
  match owner with
  | Function_row _ | Member_row _ -> raises && not (names s.row)
  | Trait_row (trait, name) ->
      let lacks (m : Env.trait_method) =
        m.method_name = name && not (names m.method_sig.row)
      in
      let declared (t : Env.trait_info) = List.exists lacks t.methods in
      (raises || names s.row)
      && Option.fold ~none:false ~some:declared (Env.trait_info env trait)

let found b = b.errors <> [] || b.later <> []
let place b = (b.file, b.at)

let name : Env.row_owner -> string = function
  | Function_row item -> item.name
  | Member_row (_, name) | Trait_row (_, name) -> name

let settle ~raising ~recheck ~owned ~names env first =
  let of_first = Hashtbl.create 64 and last = Hashtbl.create 64 in
  List.iter (fun b -> Hashtbl.replace of_first (place b) b) first;
  let kept ~file at =
    Option.bind (Hashtbl.find_opt of_first (file, at)) (fun b -> b.own_raise)
  in
  let found_first b =
    Option.fold ~none:false ~some:found (Hashtbl.find_opt of_first (place b))
  in
  let lacking bodies =
    List.concat_map
      (fun b -> List.filter (owned b) (Option.to_list b.lacking))
      bodies
    |> Rows.of_list
  in
  (* The bodies with a diagnostic that name a function, by its name. *)
  let naming =
    lazy
      (let naming = Hashtbl.create 64 in
       List.iter
         (fun b ->
           if found b then List.iter (fun n -> Hashtbl.add naming n b) (names b))
         first;
       naming)
  in
  let rec go env rows fresh =
    if not (Rows.is_empty fresh) then (
      let env = Rows.fold (fun row env -> raising env row) fresh env in
      let rows = Rows.union rows fresh in
      let users row = Hashtbl.find_all (Lazy.force naming) (name row) in
      let bodies =
        List.concat_map users (Rows.elements fresh)
        |> List.sort_uniq (fun a b -> compare (place a) (place b))
      in
      let again = List.filter found_first (recheck env kept bodies) in
      List.iter (fun b -> Hashtbl.replace last (place b) b) again;
      go env rows (Rows.diff (lacking again) rows))
  in
  go env Rows.empty (lacking first);
  List.map
    (fun b -> Option.value (Hashtbl.find_opt last (place b)) ~default:b)
    first
