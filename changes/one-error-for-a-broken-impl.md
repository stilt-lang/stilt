kind: fix

A use of a method on its type, as `List.read(xs, 1)`, is no longer reported as a type that can't be inferred when the impl that gives the method has an error of its own.
