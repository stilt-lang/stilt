(** What the items without a body of their own have of the implicit effects: the
    natives of the standard library (facts.native-allocation;
    effects.panicking-operations; facts.capability-natives) and foreign
    functions (c.effects). *)

val built_in_allocates : Env.t -> Implicit_names.key -> bool
(** Whether the key is a method of a built-in impl that allocates: one whose
    declared result type, or an [inout] parameter's, names [str], [List] or
    [Map]. *)

val foreign : Env.t -> Implicit_names.key -> bool option
(** Whether the key is a foreign function, with whether its row holds [io]. *)

val native : Env.t -> Ast.limit -> Implicit_names.key -> bool
(** Whether a native or foreign function has the effect that the limit limits.
*)
