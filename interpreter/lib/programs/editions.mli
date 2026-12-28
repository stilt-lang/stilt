(** The editions of the language (editions.edition), and what an edition says of
    the functions and constants that a release adds to a type of [std]
    (editions.added-methods). *)

val all : string list
(** The editions, oldest first, each named for its year. *)

val first : string
(** The first edition, which a package without an [edition] is of. *)

val listed : string
(** The editions as messages list them, as [2027], or [2027 and 2028]. *)

val yields : edition:string -> Hir.item -> string -> bool
(** Whether the inherent function or constant of this name, of a type of [std],
    is one that a release added and that yields to a trait's in a package of
    [edition]: one whose first edition is later. *)
