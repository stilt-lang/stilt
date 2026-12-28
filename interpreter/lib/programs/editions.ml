(* The editions, the methods of [std] that each renames, and the first edition of what a release
   added to [std] (editions.edition, editions.renames and editions.added-methods). *)

type rename = { owner : string * string; from : string; to_ : string }

type named =
  | Declared of string
  | Renamed of { to_ : string; edition : string }

let of_2028 =
  let list = ("std.prelude", "List") and str = ("std.prelude", "str") in
  [
    { owner = ("std.prelude", "Map"); from = "extend"; to_ = "merge" };
    { owner = str; from = "find"; to_ = "index_of" };
    { owner = str; from = "rfind"; to_ = "last_index_of" };
    { owner = str; from = "count"; to_ = "count_of" };
    { owner = list; from = "remove"; to_ = "remove_at" };
    {
      owner = ("std.net", "Stream");
      from = "set_timeout";
      to_ = "set_timeout_ms";
    };
    {
      owner = ("std.net", "Socket");
      from = "set_timeout";
      to_ = "set_timeout_ms";
    };
  ]

(* Oldest first, each with what it renames. *)
let editions = [ ("2027", []); ("2028", of_2028) ]
let all = List.map fst editions
let first = List.hd all
let newest = List.hd (List.rev all)

let listed =
  match List.rev all with
  | [] -> ""
  | [ one ] -> one
  | last :: init -> String.concat ", " (List.rev init) ^ " and " ^ last

(* What later releases than the first added to the inherent [impl] blocks of [std], each with its
   first edition, but for the new names of renamed methods. *)
let added = [ (("std.prelude", "List", "pop_at"), "2028") ]

(* An edition is named for its year, so the names' order is the editions'. *)
let yields ~edition ({ home; name = owner } : Hir.item) name =
  let gives (_, renames) =
    List.exists (fun r -> r.owner = (home, owner) && r.to_ = name) renames
  in
  match List.assoc_opt (home, owner, name) added with
  | Some first -> edition < first
  | None -> (
      match List.find_opt gives editions with
      | Some (first, _) -> edition < first
      | None -> false)

(* A method that a later edition than the package's renames has both names there. One that the
   package's edition or an earlier one renamed has the name that they give it. *)
let resolve ~edition ({ home; name = owner } : Hir.item) written =
  let renamed name renames =
    List.find_opt (fun r -> r.owner = (home, owner) && r.from = name) renames
  in
  let past, later = List.partition (fun (e, _) -> e <= edition) editions in
  let taken =
    List.fold_left
      (fun found (edition, renames) ->
        let name = match found with Some (to_, _) -> to_ | None -> written in
        match renamed name renames with
        | Some r -> Some (r.to_, edition)
        | None -> found)
      None past
  in
  match taken with
  | Some (to_, edition) -> Renamed { to_; edition }
  | None ->
      Declared
        (List.fold_left
           (fun name (_, renames) ->
             match renamed name renames with Some r -> r.to_ | None -> name)
           written later)
