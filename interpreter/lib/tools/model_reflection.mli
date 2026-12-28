(** Reflection in the export: at an instance of a function every type is known,
    so a shape is one case, and a loop over fields goes over fields that are
    known (meta.shapes, meta.fields and meta.variant-cases). *)

val desugar : Model_types.cx -> Tast.expr -> Tast.expr
(** An expression of reflection as the code it stands for at its instance's
    types: a [match] of a shape as the arm of the type's shape, a loop over
    fields or cases as one over their positions, an accessor of [std.meta] as
    what it reads or makes, a name as its text, and an [if] on a bound test as
    the branch it takes (meta.fresh-types and meta.bound-tests). A type's shape
    is [()], and a field or a case is its position. Any other expression is
    itself. *)
