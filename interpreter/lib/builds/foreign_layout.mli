(** What C holds, and where it holds each part of it (c.records): the one rule
    of the layout of a struct, which the checks, the facts and the evaluator
    read. Addresses are 8 bytes wide, as on every machine that runs the
    reference interpreter. *)

val ptr : Hir.item
(** The type [c.Ptr] of [std.c]. *)

val str : Hir.item
(** The type [c.Str] of [std.c]. *)

type t = {
  size : int64;  (** The bytes of a value, a multiple of its alignment. *)
  align : int64;
  form : form;
}
(** How C holds the values of a type. *)

and form =
  | Scalar of Types.ty  (** A number, [bool] or an address. *)
  | Elements of t * int64  (** An array's elements, and how many. *)
  | Members of Hir.item * (string * int64 * t) list
      (** A record's fields, in their order, each with its offset. *)

(** Why C doesn't hold a type (c.types-c-takes). *)
type refusal =
  | Field of Hir.item * string * Types.ty
      (** The record's first field that C can't hold, and the field's type. *)
  | Whole  (** The type itself. *)

val of_type : Env.t -> Types.ty -> t option
(** How C holds the values of a type that [read] takes: a number, [bool], an
    address or a C record (c.element-types). [None] for any other, one of 2^63
    bytes or more among them. A type with an error is held, since its error is
    reported (errors.error-type). *)

val points : Env.t -> Types.ty -> bool
(** Whether a [c.Ptr] that C takes may point at the type (c.types-c-takes): one
    that [of_type] takes, [()] or a handle type. *)

val is_record : Env.t -> Types.ty -> bool
(** Whether a type is a declared record without generics, whatever its fields.
*)

val is_c_record : Env.t -> Types.ty -> bool
(** Whether a type is a C record (c.records), whose lists are lent to C as
    copies (c.lending-methods). *)

val refusal : Env.t -> Types.ty -> refusal
(** Why C doesn't hold a type that {!of_type} gives [None] for. *)
