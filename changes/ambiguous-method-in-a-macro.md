kind: fix

A macro whose template calls an ambiguous method, on a receiver that the use gives after the arguments, no longer stops the compiler with an internal error: the use is E0319.
