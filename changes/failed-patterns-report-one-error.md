kind: fix

A pattern whose macro fails reports that error alone. The names that its arguments write are of unknown type in its scope, whatever they name outside. With an `x: i64` before the `match`, an arm `bad.some!(x) => x.len()` also reported that `i64` has no method `len`, though the pattern could have bound `x` to a `str`. An alternative written beside a failed one, as in `bad.some!(x) | Some(x)`, was also reported for binding other names.
