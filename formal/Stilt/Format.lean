import Stilt.Format.Braces
import Stilt.Format.Indentation
import Stilt.Format.Keeps.Source
import Stilt.Format.SameText

/-!
# The canonical format

`Stilt.Format.format` writes the canonical text of a file (syntax.format) as `stilt fmt` does. The
source is parsed by `Stilt.Grammar`, each token of its tree is dressed with how the source writes it
and with the comments before it (`Read`), the tree is walked into a row of tokens with gaps and
groups (`Forms`, `Decls`, `Exprs`, `Postfix`, `Macros`, `Walk`), and the row is laid out (`Stream`,
`Render`). `stilt-syntax fmt` writes it for the comparison with `stilt fmt`.

What is proved of it:

- `format_keeps`: each token and each comment is written as the source has it, in order, and nothing
  else but blanks, line breaks, commas and semicolons is, except for the edits of `Edited`.
- `format_same`: what the text depends on beside the tree and the comments. Where the source broke
  its lines isn't in it.
- `render_indented`: indentation is two spaces for each level.
- `group_on_line` and `own_gap_breaks`: a construct that fits is on one line, which ends within 100
  columns, and one that doesn't breaks at each of its gaps.
- `Constructs`: which gaps each construct has. `block_lines` and `arms_lines` say that nothing but a
  line break is written between two statements or two arms.
- `if_breaks`, `limits_break`, `else_brace` and `catch_brace`: the branches of an `if`, the
  `without` clause of a signature, and the braces after an `else` and a `catch`.

What isn't proved is that the text reads back as the tree that it was written from, and so that
formatting it again changes nothing. It isn't true of every file: `t. 0x1` is a field, and `t.0x1`
isn't read as tokens (lexical.digits-after-dot). `stilt fmt` reads what it is about to write, and
leaves a file as it is when its tree or its comments would change. `stilt-syntax fmt` says of each
file it is given whether its text has another tree, and whether formatting it again changes it.
-/
