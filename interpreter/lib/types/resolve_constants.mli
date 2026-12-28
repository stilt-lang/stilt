(** The constants that value arguments name (generics.value-arguments), computed
    from their syntax while the program is checked
    (generics.constant-arguments), before any body has its types. *)

open Resolve_context

val value_type_names : string list
(** The types that a value parameter can have: the integer types and [bool]
    (generics.value-parameters). *)

val int_value : string -> string -> string option
(** [int_value name text] is the value of the integer literal [text], which may
    start with [-], as a value of the integer type [name], in decimal, if it is
    one (numbers.negative-literals). *)

(** The constant that a path names. *)
type member =
  | One of constant_key
  | Private of string
      (** One of an inherent impl that only this module sees
          (program.visibility). *)
  | Several
      (** Constants of several traits that the type implements
          (traits.shared-member-names). *)
  | None_such

val named_constant :
  ctx -> Hir.name -> Resolve_paths.meaning * Hir.name * Hir.name list -> member
(** [named_constant ctx first walked] is the constant that a walked path, which
    starts with [first], names: one of a module, or of a type, as [Type.NAME].
*)

val constant_of : ctx -> Hir.name list -> constant_key option
(** The constant that a path names where the context is, found quietly: one of a
    module, or of a type, as [Type.NAME]. *)

val compute : env -> constant_key -> computed
(** What a constant's value computes to, computed once. *)
