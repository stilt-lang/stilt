(** What the functions of {!Csmith_loops} are made of: their parameters, the
    parts of the value they return, the traps that panic in the risky ones, and
    what a loop's body does beside its own work. *)

type part = {
  ty : string;
  value : string;
  early : string;  (** A value of the type that names no local. *)
}
(** A part of the value that a function returns. *)

type held = { name : string; e : Csmith_loops_elems.t }
(** A list, and its elements. *)

type check = {
  reads : string;  (** The [i64] that is read, once the check has passed. *)
  holds : string;  (** The condition that proves the check. *)
  fails : (int * string) list;
      (** The arguments [at] that make it fail, with their weights. 1 doesn't.
      *)
}
(** A check that depends on a function's argument [at] alone. *)

type t = {
  p : Context.program;  (** Where names, marks and choices come from. *)
  risky : bool;  (** Whether arguments can make the function panic. *)
  io : bool;  (** Whether the function prints. *)
  counted : bool;
      (** Whether the first loop's traps count elements, and don't look at their
          values. *)
  same : check option;
      (** The check that each of its loops makes, if they make the same one, so
          that one loop's proves the next one's. *)
  carries : bool;
      (** Whether its loops do nothing but fill lists and change a variable that
          they alone read, which the turns of a loop around them carry, while
          the last loop stops early. *)
  mutable parts : part list;
  mutable elems : Csmith_loops_elems.t list;
      (** The elements of its lists, whose helpers the program declares. *)
}
(** A function being made. Its body can name the hash [h] and the count [c],
    which are variables, the parameters [k] and [n], small integers, and [run0]
    to [run4], a variable for each loop, which starts at [k]. *)

type func = {
  fname : string;
  from : Csmith_loops_elems.t;  (** The elements of its parameter [xs]. *)
  inout : Csmith_loops_holders.t option;
      (** What its [inout] parameter after [xs] is, if it has one. *)
  f : t;
  lines : Code.line list;
}
(** A function made. *)

val spf : ('a, unit, string) format -> 'a
val start : Context.program -> risky:bool -> t
val fresh : t -> string -> string

val named : t -> string -> Csmith_loops_elems.t -> held
(** The list of a name, whose elements' helpers the function then uses. *)

val add : t -> part -> unit
(** Adds a part to the value that the function returns. *)

val int : string -> part
(** An [i64] as a part. *)

val mix : ?nth:int -> t -> string -> Code.line list
(** A step of the function's hash that takes an [i64], or perhaps of the sum of
    the loop of number [nth], which the hash takes at the end. *)

val cond : t -> string -> string
(** A condition on a small integer, or on what the function counted. *)

val trap : t -> nth:int -> string -> Code.line list
(** Code of the loop of number [nth] that panics on one of its elements, which
    the arguments choose, where [v] is an integer read from the element. *)

val leaving : t -> string -> Code.line list
(** Code of a loop's body that leaves it, or the function, when a condition on
    [v] holds. *)

val asides : t -> nth:int -> string -> Code.line list
(** What the body of the loop of number [nth] does beside its own work with an
    element from which [v] is read. *)

val checked : ?nth:int -> t -> Code.line list
(** The check that each loop makes, if there is one, for the loop of number
    [nth], or for the code between two loops. *)

val total : held -> string
(** A call that reads the whole list and gives an [i64]. *)

val helpers : Context.program -> Csmith_loops_elems.t -> Code.line list list
(** The functions that a program declares for the lists of one type. *)

val shared : Code.line list list
(** The functions that every program declares. *)

val declaration :
  t -> name:string -> params:string -> Code.line list -> Code.line list
(** The function whose body's own lines are given, and whose value is its parts.
*)
