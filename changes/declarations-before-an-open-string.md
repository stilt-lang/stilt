kind: fix

When a function with a syntax error is followed by a string that isn't closed, the declarations after that string are read. Before, the compiler could say that `main` was missing.
