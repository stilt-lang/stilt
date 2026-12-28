kind: fix

In an `impl` block with a syntax error, the `pub` methods without an error keep their signatures when an `impl` of a trait or a `for` loop comes before it in the file, so that a call of one with the wrong types is reported along with the syntax error.
