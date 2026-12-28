kind: language

A `without` clause may follow a comma that ends a `where` clause, as in `fn largest<C: Collection>(c: C) -> C.Item where C.Item: Ord, without panic { … }`. `stilt fmt` writes it without the comma.
