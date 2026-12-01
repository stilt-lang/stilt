kind: fix

The error at a `::` before type arguments, Rust's turbofish, is now explained in time proportional to the statement's length, so that a long chain of `::<` that no `>` closes no longer stalls the compiler and the editor.
