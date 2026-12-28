(* The editions, and the first edition of what a release added to [std]
   (editions.edition and editions.added-methods). *)

let all = [ "2027" ]
let first = List.hd all

let listed =
  match List.rev all with
  | [] -> ""
  | [ one ] -> one
  | last :: init -> String.concat ", " (List.rev init) ^ " and " ^ last

(* What later releases than the first added to the inherent [impl] blocks of [std], each with its
   first edition. *)
let added =
  [
    (("std.prelude", "List", "pop_at"), "2028");
    (("std.net", "Stream", "closing"), "2028");
  ]

(* An edition is named for its year, so the names' order is the editions'. *)
let yields ~edition ({ home; name = owner } : Hir.item) name =
  match List.assoc_opt (home, owner, name) added with
  | Some first -> edition < first
  | None -> false
