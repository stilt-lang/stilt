kind: library
rfc: 0005

`xs.pop_at(i)` removes element `i` of a list and gives it in a `Some`. Where `xs.remove(i)` panics because `i` is out of range, it gives `None` and leaves the list as it was.
