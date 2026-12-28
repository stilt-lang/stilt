kind: tools

A function that raises without a `raise` in its row gives one error, in the function. The code that calls it gets no error or warning of its own from that mistake: a `try` around the call isn't reported as useless, and a `catch` or a `Result.of` around it is checked as if the `raise` were there. Before, one missing `raise` could give a dozen diagnostics.
