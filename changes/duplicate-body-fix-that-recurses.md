kind: fix

The fix of W0302, *duplicate body*, is offered only where the program stays right after it. A copy whose original still called it was fixed into two functions that call each other, which have `div`: under `without div`, the fixed program had two errors, and a `pub` function could break a dependent's `without div`. A function with a type parameter that its body alone reads was fixed into a call that can't be typed. Both keep the warning, without a fix ([docs.duplicate-body-fix](../reference/04-programs.md#docs.duplicate-body-fix)).
