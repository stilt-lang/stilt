kind: fix

A C file can include the headers of two libraries whose names differ only in capitals or in other bytes than letters and digits, as `my-lib` and `my_lib`. Both headers had the guard `MY_LIB_H`, so the second one declared nothing. A library whose name holds anything but small letters, digits and `_`, or starts with a `_` or a digit, now has a guard with a hash of its name.
