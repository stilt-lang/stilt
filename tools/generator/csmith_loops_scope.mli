(** What the statements of {!Csmith_loops_writes} name: the variables that hold
    lists, the places of those lists, and the integers in scope. *)

type place = {
  at : string;  (** The place, as programs write it. *)
  root : string;  (** The variable that holds it. *)
  guard : string option;
      (** The condition for the place to exist, for a row of a list of lists. *)
}
(** A list that can change. *)

type scope = {
  holders : (string * Csmith_loops_holders.t) list;
      (** The variables that hold lists that can change. *)
  lets : string list;  (** Lists that can't change. *)
  grids : string list;  (** Variables that hold lists of lists. *)
  counters : string list;  (** Integers that are never negative. *)
  values : string list;  (** Small integers. *)
  calls : string list;  (** Calls of closures, each an integer. *)
  frozen : string list;  (** Variables that a loop reads (modes.law). *)
  loop : bool;
  long : bool;  (** In a loop as long as a list, where appends are capped. *)
}

type cx = {
  f : Csmith_loops_parts.t;
  e : Csmith_loops_elems.t;  (** The elements of every list. *)
}
(** The function being made. *)

val r : cx -> Pick.t
val one : cx -> 'a list -> 'a

val guarded : string option -> Code.line list -> Code.line list
(** The lines, run only if the condition holds when there is one. *)

val free : scope -> string -> bool
(** Whether a variable can change here. *)

val index : cx -> scope -> string
(** An integer that is never negative. *)

val value : cx -> scope -> string
(** A small integer. *)

val place : cx -> scope -> string * Csmith_loops_holders.t -> place
(** The place of one of a variable's lists, whose index the program computes if
    it has one. *)

val change : cx -> scope -> (place -> Code.line list) -> Code.line list
(** The code that is made of a list that can change here. *)

val source : cx -> scope -> string
(** A list in scope, to read. *)

val lists : cx -> scope -> string
(** The value of a list, for a variable or a place to hold: one in scope, more
    often than a new one. *)
