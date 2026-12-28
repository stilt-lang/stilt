(** Chains of two to four loops, each reading the list that the one before
    filled, written out or as the standard library's operations, which a release
    build may run as one loop (builds.fusion). Most have something else that
    reads a list between them, or something else that fusion must respect: a
    second append, a value that one loop computes and the other reads, an early
    end, an output, an outer loop, or, in a risky function, a panic. *)

val func : Context.program -> risky:bool -> Csmith_loops_parts.func
(** A function that runs such a chain over its parameter. *)
