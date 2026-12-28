kind: fix

In `let f: fn() without alloc = g`, the syntax error is now at `alloc`, where the `{` of the type's limits is missing, instead of at `without`.
