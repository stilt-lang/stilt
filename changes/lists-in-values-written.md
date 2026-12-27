kind: fix

A release build no longer loses a write to an element of a list that a record, a tuple or an array holds, nor frees memory that is still used, when another value shares the list: `t.1[i] = x` could change nothing, change the other value, or crash the program.
