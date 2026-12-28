(** Spreads at an instance of a function, whose packs are known tuples
    (variadics.spread-expressions). *)

val expand : (Hir.var * Types.ty) list -> Tast.expr -> Tast.expr
(** [expand types e]: a tuple, a list or a call with each spread among its
    elements or its arguments replaced by one copy of what it spreads for each
    element of its pack, in order. [types] gives the instance's packs, as
    tuples. Any other expression is itself. *)
