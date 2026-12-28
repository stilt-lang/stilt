(** The elements of the lists that the loops of {!Csmith_loops} fill, each type
    with a layout of its own in a list: a word, a narrow scalar, several words,
    or a reference that is counted. *)

type t = {
  ty : string;  (** The type, as programs write it. *)
  tag : string;  (** A name for the type, as part of a function's name. *)
  make : string -> string;  (** An element made from an [i64]. *)
  read : string -> string;
      (** An [i64] read from an element, small if the element was made from a
          small one. *)
  step : Pick.t -> string -> string;  (** An element made from another. *)
  poke : Pick.t -> string -> string -> Code.line list;
      (** [poke r place v] changes the element that [place] holds, whole or in
          part, perhaps to one made from the [i64] [v]. *)
}
(** What a program does with elements of a type. None of it panics while the
    integers are small. *)

val i64 : t

val decls : Code.line list list
(** The types that the elements and the lists' holders name. *)

val number : Pick.t -> t
(** An element that isn't freed: a number, a [bool] or, now and then, one of
    {!empty}. *)

val empty : Pick.t -> t
(** An element that holds nothing: [()], a record without fields, or a tuple of
    them. *)

val pick : Pick.t -> t
(** A type of element, [i64] more often than the others. *)
