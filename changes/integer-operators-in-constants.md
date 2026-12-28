kind: language
rfc: 0007

A constant's value may use the integer operators, as `const CELLS: i64 = ROWS * COLS` does, and `CELLS` can be an array's size. The operators are computed while the program is checked, and one that would panic is the new error E0355.
