(** Type checking: phase 1 of errors.phases, after name resolution.

    Each body is checked on its own against the signatures in {!Env}, with
    inference local to the body, and elaborated into {!Tast}. A body is a
    function, a test, a doc example or a constant's initializer. Checking a body
    fits its effects to its declared row (effects.inference). *)

val check :
  ?kept:Raising_rows.kept ->
  Env.t ->
  Hir.program ->
  Tast.program * Raising_rows.body list * Diagnostic.t list
(** The elaborated program, the type errors of every body in the program, and
    the constant cycles (declarations.constant-cycles). Bodies of the standard
    library are checked too, and an error in one is a bug in it. [kept] is what
    an earlier check found that this one reports if it doesn't find it
    (errors.rows-that-lack-a-raise).

    @raise Failure if the standard library has errors. *)
