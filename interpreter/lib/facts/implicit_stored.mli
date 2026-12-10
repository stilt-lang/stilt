(** Stored calls (facts.stored-calls): calls through function values that no
    rule counts where the value is written, each with the limits of the called
    value's type. *)

type site = {
  loc : Ast.loc;
  limits : Ast.limit list;  (** The limits of the called value's type. *)
  what : string;  (** What the operation calls, as a message says it. *)
}

val type_limits : Types.ty -> Ast.limit list
(** The limits of a function type, or of a polymorphic one's body; none for any
    other type (declarations.function-type-limits). *)

val sites : Env.t -> exempt:(Hir.var -> bool) -> Tast.block -> site list
(** The stored calls of a block, closures included, in the order they are
    written: a call through a function value other than a closure literal where
    it is written, a function named as a value or a local of [exempt], such as a
    non-escaping parameter; such a value given as the argument of a non-escaping
    parameter, at the argument; and a performance of an operation, whose type
    names no limit. *)

val open_for : Ast.limit -> site -> bool
(** Whether the called value's type doesn't name the limit. *)

val native : Implicit_names.key -> bool
(** Whether the item is [Lazy.get], [task.spawn] or [s.spawn], which make a
    stored call through a value whose type names no limit. *)
