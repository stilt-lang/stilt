kind: fix

A program edited while `stilt run` runs it starts again when the edit changes what an `impl` of `Hash`, `Eq` or `Ord` answers, with a note that says so. Before, a map lost the keys that it held, and a heap its order. The REPL drops a binding of a map, a set or a heap with such keys, with a note too.
