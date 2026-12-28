kind: fix

When a line leaves open a string and another string inside its `{…}`, as `print("a{b + "c)` does, the error is at the opening quote of the outer one, where the missing quote usually belongs. Nothing that follows that quote on the line is reported in its place: a `///` there is no misplaced doc comment, and the brackets don't count as nesting.
