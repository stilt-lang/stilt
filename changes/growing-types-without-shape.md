kind: fix

`stilt check` ends on a program that gives a function that reflects, such as `json.to_text`, a type that holds itself at ever larger arguments, as `type Nested<T> = | Flat(T) | Nest(Nested<List<T>>)` does. It is E0350, and the message names the type. A program that reads the name of such a type, or its own variants alone, now runs in a debug build.
