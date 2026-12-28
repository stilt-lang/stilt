(** A function that raises and whose row names no [raise]
    (errors.rows-that-lack-a-raise), with callers of it that would be right if
    it did. The one diagnostic of the program is at the [raise]. *)

val wanted : int -> bool
(** Whether the program from a seed has this mistake: one in four. *)

val items : int -> Code.line list list
(** The items that make the mistake, varied by the seed, the [raise] annotated
    with the diagnostic the Reference requires for it. They name nothing but
    what they declare, and each name starts with [planted] or [Planted]. *)

val scatter :
  int -> Code.line list list -> Code.line list list -> Code.line list list
(** [scatter seed planted items]: [items] with each of [planted] at a place that
    the seed picks, before or after what it names. *)
