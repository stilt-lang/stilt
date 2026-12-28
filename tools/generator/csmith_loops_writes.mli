(** Loops that write to lists in place while other names may hold them
    (values.independent-copies): variables, fields, rows of a list of lists and
    an [inout] parameter, assigned from one another before, inside and between
    the loops, whatever their lengths, captured by closures and passed to
    functions. The loops nest, run zero times or more, and leave early. *)

val func : Context.program -> risky:bool -> Csmith_loops_parts.func
(** A function that runs such loops. *)
