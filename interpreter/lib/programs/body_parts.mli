(** Each body of a program on its own, so that one is checked again without the
    rest (errors.rows-that-lack-a-raise). *)

type part = {
  module_ : Hir.module_;
      (** The body's module, with the declaration that holds the body and no
          other. *)
  names : string list Lazy.t;
      (** The names of the functions, members and fields that the declaration's
          bodies write, its macros' expansions included. *)
}

val index : Hir.program -> string * Ast.loc -> part option
(** The part of a program that holds the body known by a place, its file and the
    position that {!Raising_rows.body} gives. *)
