import Stilt.Grammar.Checked
import Stilt.Grammar.Commented
import Stilt.Grammar.DeclExamples
import Stilt.Grammar.Docs
import Stilt.Grammar.Examples
import Stilt.Grammar.FirstError
import Stilt.Grammar.Heads
import Stilt.Grammar.NextPart
import Stilt.Grammar.Operators
import Stilt.Grammar.Parser
import Stilt.Grammar.PartLaws
import Stilt.Grammar.Placement
import Stilt.Grammar.Precedence
import Stilt.Grammar.Readings
import Stilt.Grammar.Reports.Order
import Stilt.Grammar.Reports.OrderExamples
import Stilt.Grammar.Reports.Syntax
import Stilt.Grammar.Reports.Warnings
import Stilt.Grammar.RoundTrip
import Stilt.Grammar.Rules.Declarations
import Stilt.Grammar.Rules.Expressions
import Stilt.Grammar.Rules.TreeItems
import Stilt.Grammar.Rules.TreeText
import Stilt.Grammar.Rules.Types
import Stilt.Grammar.Rules.Words
import Stilt.Grammar.Unambiguous
import Stilt.Grammar.Ways
import Stilt.Grammar.Written

/-!
# Syntax

The productions of the Syntax chapter, a parser that follows them, and what is proved of
both. `one_tree` is the claim that the chapter makes of itself: with the rules that settle
its choices, no text has two trees. `parseAs_eq_tree` says that the parser finds that tree,
and `error_first` that it reports an error at the first token from which no program goes on.
`readings` holds what makes that exact: the classes that tokens could have, before others follow.
`print_parse` gives a tree back from its text. `fileErrors` gives every syntax error of a file,
one for each of its parts (`textReader`), and `breaks_at_next` says that a declaration that leaves a
bracket open breaks by the next one. `opTree_allowed` and `allowed_written` say that the levels of
an expression are the table of precedence, no more and no less.

`isCode_iff` says which comments hold code that is commented out: those whose text has a tree.

`Rules/` has what the chapter says of its forms beside the productions, such as what an `else`
belongs to and what can come before a struct literal's `{`, and what the lexical chapter says of
where a token stands. Each is a theorem about a production wherever it `Occurs` in the tree of a
text, and most are decided by the kernel, which goes through every point of the production. Its
`Tree` modules have the tables of the tree form row by row, with lists of any length, and
`Sx.write_inj` says that the text of a tree determines the tree.

`Reports/` is about the diagnostics of a text beside its tree: the codes of its syntax errors, the
warnings that are reported beside errors, and the order in which a command lists a program's
diagnostics, a cause before what it may have caused.

The parser reads classes of tokens, some of which depend on the tokens after them, such as a
`lower` before a `:`. `error_first` says of real tokens that no program goes on from an error, and
of classes that one goes on from the tokens before it.
-/
