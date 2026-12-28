kind: fix

A call that needs an impl, as `Reading.read(xs, 1)` or a call of a function with a bound `T: Reading`, is no longer reported when that impl exists and has an error of its own, such as an invalid type.
