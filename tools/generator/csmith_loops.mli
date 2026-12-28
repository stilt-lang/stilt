(** Programs of loops over lists, on which an optimiser goes wrong, for
    comparing release builds with the reference interpreter: chains of loops
    that a build may run as one (builds.fusion), loops that write in place to
    lists that other names may hold (values.independent-copies), loops over two
    lists at once that end with the shorter, and recursive values that loops
    build and let go of.

    The programs are apart from {!Csmith}'s, so that each holds many such
    functions for one run of the C compiler, and so that the seeds of [csmith]
    keep their programs. A program ends: each loop counts to a bound or reads a
    list. Its lists are made from an integer that is an argument of the program,
    3 without one, so the compiler can't compute what they hold.

    [main] calls every function, on lists of several lengths, zero among them.
    Then it calls the risky ones with arguments that make them panic, in the
    first of two loops, in the second or in both, until one does. The program's
    first argument is the number of the first of these calls, so that one build
    can run them all, and its seed chooses it otherwise. *)

val program : int -> string
(** The program made from a seed. *)
