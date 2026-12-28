(** Loops over two lists at once, or over a part of one, after the loops that
    fill them: [zip] in both orders, one index for two lists, the standard
    library's ways to take a list by parts, the lazy iterators of [std.view],
    and list patterns. The second list is shorter than the first, as long or
    longer, and in most of the functions its elements hold nothing, so that the
    loop's end is all that depends on it (builds.fusion). *)

val func : Context.program -> risky:bool -> Csmith_loops_parts.func
(** A function that fills two lists and walks them. A risky one reads past the
    end of the shorter list where its arguments make them differ. *)
