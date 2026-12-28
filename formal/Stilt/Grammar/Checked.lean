import Stilt.Grammar.Solve
import Stilt.Grammar.Docs

/-!
# The grammar's choices

The Reference says that its productions are ambiguous on their own, and that the rules
of its chapter settle every ambiguity. `choices` lists the places where the
productions leave a choice, each with the rule that settles it. The check goes through
every point of every production, and shows that there are no others.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The binary operators of a level. -/
def Level.operators : Level → List Class
  | fallback => [.keyword .else]
  | or => [.punct .pipePipe]
  | and => [.punct .ampAmp]
  | compare => [.eqEq, .bangEq, .lt, .le, .gt, .ge].map .punct
  | bitOr => [.punct .pipe]
  | bitXor => [.punct .caret]
  | bitAnd => [.punct .amp]
  | shift => [.punct .shl, .firstHalf]
  | add => [.plus, .minus, .plusWrap, .minusWrap].map .punct
  | mul => [.star, .slash, .percent, .starWrap].map .punct

/-- The tokens that go on with a production, though it could end before them, and what comes after
it could begin with them. -/
def goesOn : Name → List Class
  /- A `/` gives its row to the innermost type that has none yet, and a `without {` its limits
  (syntax.rows, syntax.function-type-limits). -/
  | .type => [.punct .slash]
  | .fnType => [.punct .slash, .withoutBrace]
  /- After the comma of a `where` clause, a `without` that a `.` follows begins another bound, and
  any other begins the limit clause (syntax.contextual-keywords). -/
  | .whereClause => [.withoutDot]
  /- An `else` after the block of an `if` is its own (syntax.else-attachment). -/
  | .if => [.keyword .else]
  /- The operands of `try`, `raise` and `return`, and the bodies of a closure and of a `catch` arm,
  extend as far as they can. So the operator after an operand inside one is inside it
  (syntax.longest-operands). -/
  | .expr l _ => l.operators
  /- A `return` takes an operand whenever the next token can begin one, and those three can begin
  one or be a binary operator (syntax.longest-operands). A `catch` belongs to the innermost
  `try` (syntax.catch-attachment). -/
  | .unary _ => [.punct .minus, .punct .pipe, .punct .pipePipe, .keyword .catch]
  | _ => []

/-- The terminals that are taken before another symbol that begins with the same token. -/
def goesFirst : Name → List Term
  /- A contextual keyword is one wherever a production accepts it (syntax.contextual-keywords):
  `escaping` before a parameter, and `io` in a row (syntax.rows). -/
  | .item | .fn | .traitMember | .operation | .macro => [.word .escaping]
  | .row => [.word .io]
  /- An `Upper` and a `:` after `if` begin a bound test (syntax.bound-tests). -/
  | .if => [.upperColon]
  /- A `{` before a `lower` and a `:`, before `..`, or before a splice and a `:`, begins a record
  (syntax.record-literal-braces, syntax.quotes). -/
  | .postfix false => [.recordBrace]
  /- A name and a `:` in a variant's payload are a field's: a type is never followed by a `:`. -/
  | .payload => [.lowerColon]
  /- After `catch`, a `{` that begins no pattern begins the arms (syntax.patterns). -/
  | .unary false => [.armsBrace]
  | _ => []

def tables : Grammar.Tables Term Name where
  names := Name.all
  complete := Name.mem_all
  follow n := row followTable n.index
  choices := { goesOn := fun n => setOf (goesOn n), first := goesFirst }
  rank n := row rankTable n.index
  bound := 80
  fuel := 100000

/-- Every point of every production: its symbols begin with different tokens, but for the choices
above. -/
theorem checked : grammar.check tables := by decide +kernel

/-- The table of terminals holds the classes of each. -/
theorem mask_eq (t : Term) : grammar.mask t = setOf t.classes := by
  cases t with
  | punct p => cases p <;> decide +kernel
  | keyword k => cases k <;> decide +kernel
  | word w => cases w <;> decide +kernel
  | _ => decide +kernel

end Stilt.Grammar
