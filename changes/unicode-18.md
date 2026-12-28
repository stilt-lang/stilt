kind: library
rfc: 0006

`std.text` holds Unicode 18.0.0; it held 17.0.0. Results change for the characters that 18.0.0 adds, 13007 of them, and for these that 17.0.0 had:

- `text.upper`: U+0277, U+027C, U+AB4B, U+AB4C

If you store data made from the tables, such as keys folded by `text.lower`, make it again where the `text.unicode_version()` stored beside it is another.
