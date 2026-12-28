(** The variables and [inout] parameters that hold the lists of
    {!Csmith_loops_writes}: a list alone, or lists in a record, a tuple, a
    record in a record, and an array, after other words and between them, some
    of them after an array of many words. *)

type t = {
  kind : string;  (** A name for it, as part of a function's name. *)
  ty : string -> string;  (** Its type, from the type of the lists' elements. *)
  value : (unit -> string) -> string;
      (** A value of it, from what gives each of its lists. *)
  paths : (string -> string) list;
      (** The place of each list, as what follows the variable's name, from an
          integer that is never negative and that the place may compute its
          index from. No such index is out of bounds. *)
}

val alone : t
(** A list. *)

val pick : Pick.t -> t
(** A list alone about as often as something that holds lists. *)

val decls : Code.line list list
(** The types that hold lists. *)

val stir : t -> string -> i:string -> x:string -> string
(** The call that gives the variable of a name to its kind's function, with an
    index that is never negative and an element. {!alone} has no such function.
*)

val helpers : Context.program -> Code.line list list
(** The function of each kind of holder but {!alone}, which writes to the lists
    of its [inout] parameter while they are shared, exchanged or moved out. *)
