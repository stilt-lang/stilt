kind: fix

A record type without fields, such as `type Mark = {}`, works wherever a value does. The compiler stopped on an internal error for a program that took such a value from a list or a map with `get`, `pop` or `remove`, passed one as `inout`, raised one through a function value, or had one as the result of a task or a `Lazy`. An iterator that paired one with a number or a string, as `zip` and `enumerate` do, gave wrong values or ended the program with a crash, and so did `par.both`.
