kind: fix

A string written in backticks, as JavaScript writes one, no longer crashes the compiler when a character of more than one byte comes just before its closing backtick, and its fix now turns a `${` just before that backtick into `{` as it does elsewhere in the string.
