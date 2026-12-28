kind: fix

A macro may install a handler whose code raises its operation's error before it calls `resume`, or without calling it. The error is raised where the macro performed the operation, as in a program's run. Before, stilt stopped on an internal error. This corrects a fault, against the paragraph `handlers.with`. With `effect Risky { fn risky(n: i64) -> i64 / raise<str> }` and a handler whose code is `{ if n > 9 { raise "{n} is large" }; resume(n) }`, `try Risky.risky(10) catch { _ => 0 }` in a macro now gives `0`.
