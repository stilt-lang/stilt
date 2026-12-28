(** Values of recursive types that loops build, change and let go of: chains of
    tens of thousands of links, trees whose two sides are one tree, and nodes
    that hold lists of nodes, half of them held by another name too. *)

val types : Code.line list list
(** The types of these values, but the chain's, which {!Csmith_loops_elems}
    declares. *)

val helpers : Context.program -> Code.line list list
(** The functions that these values need. *)

val func : Context.program -> Csmith_loops_parts.func
(** A function that builds such a value, changes it and reads it. *)
