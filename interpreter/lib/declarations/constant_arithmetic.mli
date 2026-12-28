(** The integer operators in constants' values
    (declarations.constant-arithmetic), computed once every constant has its
    types. *)

type key =
  | Named of Check_state.constant
  | Default of Hir.item * string
      (** The value that a trait, first, gives one of its constants. *)

type entry = {
  key : key;
  module_ : Hir.module_;  (** The module that declares it. *)
  value : Tast.expr Tast.definition;
}

val is_operation : Tast.expr -> bool
(** Whether an expression is an integer operator applied to its operands, one
    whose operands have an error among them. *)

val operands : Tast.expr -> Tast.expr list
(** The operands of an operator, from left to right. *)

val faults : entry list -> (key * Hir.module_ * Diagnostic.t) list
(** The constants with an operation that would panic, each with its E0355, at
    the first such operation in evaluation order. *)

val literal_constants : Tast.program -> Check_state.constant -> string option
(** The value, in decimal, of each literal constant of a program: one of a
    module or of an inherent impl, written as an integer literal, with or
    without a [-], or by the integer operators from those and from other literal
    constants (facts.known-signs). *)
