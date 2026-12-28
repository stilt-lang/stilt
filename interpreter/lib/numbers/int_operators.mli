(** The integer operators, on values of a kind, as bodies and constants compute
    them (numbers.integer-panics, numbers.wrapping, numbers.shifts and
    numbers.bitwise-operators). Those that panic raise {!Fault.Panic}. *)

val same_type : Ast.binary -> (Ints.kind -> int64 -> int64 -> int64) option
(** An operator whose two operands have one integer type, if it is one. *)

val shift :
  Ast.binary -> (Ints.kind -> by:Ints.kind -> int64 -> int64 -> int64) option
(** A shift, whose amount has an integer type of its own (numbers.shifts), if
    the operator is one. *)
