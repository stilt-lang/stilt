kind: fix

When a line leaves open a string and another string inside its `{…}`, as `print("a{b + "c)` does, the error is at the opening quote of the outer one, where the missing quote usually belongs.
