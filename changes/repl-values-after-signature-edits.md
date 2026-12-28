kind: fix

In `stilt repl`, editing a function's signature drops the bindings that hold a function, a handler, a `Lazy` or an `Iter`, with a note that names what changed. Calling one of them after such an edit read the arguments as values of another type, and could end the session with a segmentation fault. A closure that a function of the program made keeps running the code it was made with when an edit changes what the closure captures.
