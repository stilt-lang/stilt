kind: fix

A file whose syntax errors make reading resume at line after line, such as one whose lines each open a `<` that no newline closes, is now read in time proportional to its length rather than to its square, so that a long one no longer stalls the compiler and the editor.
