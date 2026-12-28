(** Shapes in the export: at an instance of a function every type is known, so a
    shape is one case, and a loop over fields goes over fields that are known
    (meta.shapes, meta.fields and meta.variant-cases). A shape is [()], and so
    is each accessor but a field and a case, which are their positions. *)

val i64 : Types.ty
val str : Types.ty
val bool : Types.ty
val unit : Types.ty

val at : Tast.expr -> Tast.expr_desc -> Types.ty -> Tast.expr
(** [at e desc ty] is [desc], of the type [ty], where [e] is. *)

val meta : Types.ty -> (string * Types.ty list) option
(** The type of [std.meta] that a type is, with its arguments. *)

val is_shape : Types.ty -> bool

val is_position : Types.ty -> bool
(** Whether a type is a field's or a case's. *)

val case_of : Model_types.cx -> Types.ty -> Meta_shapes.case
val fields_of : Model_types.cx -> Types.ty -> (string * Types.ty) list

val variants_of : Model_types.cx -> Types.ty -> (Hir.item * Types.ty list) list
(** A type's shape, its fields and its variants, in order. A type without them
    is outside the model. *)

type bound = {
  tokens : (Hir.var * Tast.expr) list;
  types : (Hir.var * Types.ty) list;
}
(** Names with the tokens they stand for, and fresh types with the types that
    they stand for (meta.fresh-types). *)

val nothing : bound

val named : Tast.pattern -> Tast.expr_desc -> (Hir.var * Tast.expr) list
(** A pattern's name, if it has one, with its token. *)

val put_expr : bound -> Tast.expr -> Tast.expr
(** An expression with each name replaced by its token, and each fresh type by
    its type. *)

val matched :
  Model_types.cx -> Tast.expr -> Tast.expr -> Tast.arm list -> Tast.expr option
(** [matched cx e x arms]: the [match] [e] of [x], a shape or a tuple that holds
    one, as the arms that the type's shape takes, on what is left of [x]. [None]
    when [x] holds no shape. *)

val if_let :
  Model_types.cx ->
  Tast.expr ->
  Tast.pattern ->
  Tast.expr ->
  Tast.block ->
  Tast.expr option ->
  Tast.expr option
(** An [if let], as {!matched} its two arms. *)

val let_else :
  Model_types.cx -> Tast.binding -> Tast.expr -> Tast.block -> Tast.block
(** [let_else cx b other rest]: what a [let] of a shape with the [else] [other]
    stands for, before the statements [rest] (patterns.let-else): those, or
    [other] when the type has another shape. *)

val by_position :
  Tast.expr -> Tast.expr -> int list -> (int -> Tast.expr) -> Tast.expr
(** [by_position e x is body]: [body] at the position that [x] is, one of [is],
    where [e] is. *)

val loop :
  Model_types.cx ->
  Tast.expr ->
  Tast.pattern ->
  string ->
  Types.ty ->
  Tast.block ->
  Tast.expr
(** [loop cx e p name t b]: the loop [e] over the [name], [Fields] or [Cases],
    of [t], as one over their positions (meta.fields and meta.variant-cases). *)
