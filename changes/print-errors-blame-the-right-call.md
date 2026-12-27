kind: fix

A call with the wrong number of arguments inside a `print`, as in `print("{add(1)}")`, is now reported as that call's mistake. The message used to say that `print` takes one string.
