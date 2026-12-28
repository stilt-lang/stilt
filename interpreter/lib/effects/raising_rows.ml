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

let settle ~recheck ~owned first =
  let kept ~file at =
    Option.bind
      (List.find_opt (fun b -> place b = (file, at)) first)
      (fun b -> b.own_raise)
  in
  let lacking b = Option.to_list b.lacking |> List.filter (owned b) in
  let rec go rows bodies =
    let more =
      Rows.union rows (Rows.of_list (List.concat_map lacking bodies))
    in
    if Rows.equal more rows then bodies
    else
      let again = recheck (Rows.elements more) kept in
      let last b =
        if found b then
          Option.value ~default:b
            (List.find_opt (fun a -> place a = place b) again)
        else b
      in
      go more (List.map last first)
  in
  go Rows.empty first
