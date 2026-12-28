import Stilt.Lexical.Chars
import Stilt.Lexical.Source
import Stilt.Lexical.Words
import Stilt.Lexical.Punct
import Stilt.Lexical.Numbers
import Stilt.Lexical.Longest
import Stilt.Lexical.Munch
import Stilt.Lexical.Escapes
import Stilt.Lexical.Specs
import Stilt.Lexical.Lexer
import Stilt.Lexical.Rules
import Stilt.Lexical.Agreement
import Stilt.Lexical.Faults
import Stilt.Lexical.Positions
import Stilt.Lexical.Levels
import Stilt.Lexical.Terminators
import Stilt.Lexical.Separators
import Stilt.Lexical.Nesting
import Stilt.Lexical.Stream
import Stilt.Lexical.Printing
import Stilt.Lexical.Comments
import Stilt.Lexical.Ordinary
import Stilt.Lexical.Single
import Stilt.Lexical.Examples

/-!
# The lexical structure of the language

The lexer, as an executable function, and its rules, as relations that follow the
Reference's lexical chapter. The two agree: the lexer reads a text exactly as the
rules let it, in one way, and reports an error exactly where the text breaks one.
-/
