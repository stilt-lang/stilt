(** The foreign functions of a program, which C gives (c.foreign-functions and
    c.types-c-takes). *)

val check :
  Env.t ->
  Program.packages ->
  (Program.source * Ast.module_) list ->
  Hir.program ->
  Diagnostic.t list
(** E0353 at each part of a foreign function's signature that C can't take: a
    generic's name, [self], the name of an [inout] or [escaping] parameter, the
    type of another parameter or of the result, and a row's element other than
    [io], in the order they are written. Its types are read as [hir] resolves
    them, so that [c.Ptr] is [std.c]'s. Then E0354 at each string that gives a C
    symbol which no function of C has, and at each foreign function whose types
    disagree with those of the first of its package with its symbol
    (c.foreign-symbols). *)
