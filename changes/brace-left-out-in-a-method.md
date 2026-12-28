kind: fix

A `}` left out in a method of a trait or an `impl` gives one error. The methods after it are read, so calling one of them is no longer an error too.
