kind: fix

A `bool` that C set to a byte other than 0 or 1 is read as `true`, by `read`, `read_list` and the list that `with_mut_ptr` lent. On WebAssembly, a list of `c.Ptr` is read, written and lent with addresses of 4 bytes.
