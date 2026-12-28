kind: fix

A program edited while `stilt run` runs it could crash, or print wrong values, when the edit changed a function's signature, what a closure captures or which type parameters a function reflects on. Now a changed signature starts the program again, as a changed type does, with a note that says what changed, and a closure that captures other variables than before keeps the code it was made with.
