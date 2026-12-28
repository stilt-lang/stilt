kind: fix

A `match` on a value whose type is a type parameter with a record bound is E0329 when its arms leave a value of the bound's fields, as `patterns.non-exhaustive-matches` says. The release before accepted `fn f<P: { x: bool, .. }>(o: P) -> i64 { match o { { x: true, .. } => 1 } }`, which ended the program when `x` was `false`. Add an arm for each value that the message names, or a last `_ => …` arm. An arm for the values that are left, as `{ x: false, .. }` after `{ x: true, .. }`, is no longer reported as unreachable.
