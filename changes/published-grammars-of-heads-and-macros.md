kind: fix

The published grammars, `stilt.lark`, `stilt.gbnf` and the tree-sitter grammar, accept `@`, `#` and `'` in the patterns, templates and uses of macros. They refuse a `quote` in the head of an `if`, `match`, `while` or `for`, and a second comma before the `..` of a record bound, as the compiler does.
