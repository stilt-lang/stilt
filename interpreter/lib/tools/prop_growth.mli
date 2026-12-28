(** Whether a type holds infinitely many types (tests.growth-test), decided
    without expanding any of them. The nodes are the type parameters of the
    declarations that the types hold; an edge from [D.p] to [E.j] says that a
    field or payload of [D] holds [E] with an argument [j] in which [p] occurs,
    and it grows when [p] occurs strictly inside that argument. What an argument
    is written with is held only where the declaration that takes it holds its
    parameter. The types hold infinitely many exactly when a cycle has a growing
    edge. *)

val infinite : Env.t -> Types.ty list -> bool
(** Whether the types that these hold are infinitely many. *)

val grows : Env.t -> shut:(Types.ty -> bool) -> Types.ty -> bool
(** Whether a type is one of a declaration that grows as it holds itself: one of
    its parameters is on a cycle with a growing edge, when a declaration whose
    type at its own parameters is [shut] holds nothing. The walk of
    meta.types-without-shape ends at such a type. *)
