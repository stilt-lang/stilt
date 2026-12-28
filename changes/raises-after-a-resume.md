kind: fix

A handler's code that raises after its `resume` ends the program, with `fatal: an operation raised after it resumed` and exit status 134, unless it catches the error. Before, the error left the `with`, in code that wasn't checked to take it. This corrects a fault, against the paragraph `handlers.with`: a raise in an operation's row is the performance's alone, and the performance is over once the handler has resumed.

- Where the code around the `with` raises another type, safe code read the error as a value of that type. With `effect Risky { fn risky(n: i64) -> i64 / raise<str> }` and a handler whose code is `{ let r = resume(n); if r > 1 { raise "large" }; r }`, a function that raises `i64` around `with h { try Risky.risky(5) catch { _ => 0 } }` raised the address of `"large"` as its `i64`.
- Where the code around the `with` raises the same type, a `catch` around it took the error. So a program that went on from there now ends. For the same handler in a function that raises `str`, `try run(5) catch { why => why.len() }` gave `5`.
- Where the code around the `with` raises nothing, the program ended there with no message and exit status 0.

To keep such a failure, raise before `resume`, catch the error in the handler, or give it in the handler's value, whose type `R` can be a `Result`. In a macro, such a raise is E0226. The paragraph `handlers.raise-after-resume` states the rule.
