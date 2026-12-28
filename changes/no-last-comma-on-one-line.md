kind: tools

`stilt fmt` leaves out the comma after the last element of every list that stays on one line, as in `Map<str, i64,>`, `{io, e,}`, `without {alloc,}` and `where C.Item: Ord,`, as it did in arguments and lists.
