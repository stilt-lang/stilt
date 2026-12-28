(** The editions of the language (editions.edition), the methods of [std] that
    each renames (editions.renames), and what an edition says of the functions
    and constants that a release adds to a type of [std]
    (editions.added-methods). *)

val all : string list
(** The editions, oldest first, each named for its year. *)

val first : string
(** The first edition, which a package without an [edition] is of. *)

val newest : string
(** The newest edition, which [std] is written in. *)

val listed : string
(** The editions as messages list them, as [2027 and 2028]. *)

val yields : edition:string -> Hir.item -> string -> bool
(** Whether the inherent function or constant of this name, of a type of [std],
    is one that a release added and that yields to a trait's in a package of
    [edition]: one whose first edition is later. *)

(** What a method's name written in a package means (editions.renames): [std]
    declares each method by its newest name. *)
type named =
  | Declared of string  (** What [std] declares by this name, if anything. *)
  | Renamed of { to_ : string; edition : string }
      (** Nothing: [edition], the package's or an earlier one, gave the method
          the name [to_]. *)

val resolve : edition:string -> Hir.item -> string -> named
(** What a name written as a member of a type of [std] names in a package of
    [edition]. Where a later edition renames the method, both names name it. *)
