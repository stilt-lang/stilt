kind: language
rfc: 0008

A `c.Ptr<T>` can point at a record, which C reads and writes as the struct with the same members in the same order: `read`, `write`, `read_list`, `offset`, `with_ptr` and `with_mut_ptr` take one. A record with no fields, as `type Database = {}`, names a struct that C doesn't show, and `c.zero()` makes a value whose bytes are all 0. A `c.Ptr` can also point at a `c.Str`. `with_ptr` of a list of C records lends a copy, so it has the fact `alloc`.
