kind: tools

A hole that expects a function type now lists the functions whose own type fits it, named as values, so `let score: fn(Order) -> i64 = ?` shows `weight` and every other function from `Order` to `i64` that the code may name.
