import Stilt.Grammar.Operators
import Stilt.Grammar.Parser

/-!
# The chapter's rules, accepting and rejecting

Texts that each rule accepts, with the tree form of what they parse to, and texts that it
rejects, with the place of the error. The kernel computes them.
-/

namespace Stilt.Grammar.Examples

open Stilt.Lexical

/-- How many characters come before the first error of a file, or `none` for a program. -/
def errorAt (cs : Text) : Option (String × Nat) :=
  match parseFile cs with
  | .tree _ => none
  | .error e => some (e.code, e.offset)

/-- The body of a function `f`. -/
def inBody (e : Text) : Text := text% "fn f() {\n" ++ e ++ text% "\n}"

/-- The offset of an error in the body of `f`, counted from the body's start. -/
def bodyErrorAt (e : Text) : Option Nat := (errorAt (inBody e)).map (·.2 - 9)

/-- Both texts are bodies, and they have the same tree but for the places of their tokens and for
parentheses around one expression, which the tree form leaves out (syntax.tree-form). -/
def same (a b : Text) : Bool :=
  match parseFile (inBody a), parseFile (inBody b) with
  | .tree f, .tree g => printFile f == printFile g
  | _, _ => false

/-- Contextual keywords are names wherever no production accepts the keyword
(syntax.contextual-keywords). -/
example : errorAt (text% "fn panic(io: i64) { let without = escaping + io }") = none
    ∧ errorAt (text% "fn f(escaping g: fn() -> i64 / io) {}") = none
    ∧ errorAt (text% "fn f(escaping: i64) {}") = some ("E0100", 13)
    ∧ errorAt (text% "fn fn() {}") = some ("E0100", 3) := by decide +kernel

/-- Only a module's function is foreign, and it has no body, `where` or hole. Its C symbol comes
last (syntax.extern-functions). -/
example : errorAt (text% "extern fn f(x: i32) -> i32 without panic, alloc") = none
    ∧ errorAt (text% "pub extern fn f() -> i64 { 1 }") = none
    ∧ errorAt (text% "extern fn f() { 1 }") = some ("E0100", 14)
    ∧ errorAt (text% "extern fn f() = ?") = some ("E0100", 16)
    ∧ errorAt (text% "extern fn f() where T: Show") = some ("E0100", 14)
    ∧ errorAt (text% "pub extern fn f() without panic = \"F\"") = none
    ∧ errorAt (text% "extern fn f() = \"F\" without panic") = some ("E0100", 20)
    ∧ errorAt (text% "fn f() = \"F\"") = some ("E0100", 9) := by decide +kernel

/-- `>>` closes two lists of type arguments, and shifts in an expression
(syntax.closing-angle-brackets). -/
example : errorAt (text% "type A = { x: List<List<i64>> }") = none
    ∧ same (text% "a >> b") (text% "(a >> b)") = true
    ∧ errorAt (text% "type A = { x: List<i64>> }") = some ("E0100", 22) := by decide +kernel

/-- A struct literal needs a path that ends with an `Upper`, and none stands in a head
(syntax.expression-paths, syntax.heads). -/
example : bodyErrorAt (text% "orders.Order { id: 1 }") = none
    ∧ bodyErrorAt (text% "g() { id: 1 }") = some 4
    ∧ bodyErrorAt (text% "(A) { id: 1 }") = some 4
    ∧ bodyErrorAt (text% "if (A { x: 1 }).ok() { 1 }") = none
    ∧ bodyErrorAt (text% "if a == A { x: 1 } { 1 }") ≠ none := by decide +kernel

/-- Operators bind as the table says, and comparisons don't chain (syntax.operator-precedence). -/
example : same (text% "a + b * c - d") (text% "(a + (b * c)) - d") = true
    ∧ same (text% "a || b && c == d | e") (text% "a || (b && (c == (d | e)))") = true
    ∧ same (text% "-a * !b") (text% "(-a) * (!b)") = true
    ∧ same (text% "a else b else c") (text% "a else (b else c)") = true
    ∧ same (text% "a - b - c") (text% "a - (b - c)") = false
    ∧ bodyErrorAt (text% "a < b < c") = some 6
    ∧ bodyErrorAt (text% "a == b != c") = some 7 := by decide +kernel

/-- Operands of `try`, `raise` and `return` and bodies of closures extend as far as they can, and
`return` takes one whenever the next token can start one (syntax.longest-operands). -/
example : same (text% "try a + b") (text% "try (a + b)") = true
    ∧ same (text% "|x| x + 1") (text% "|x| (x + 1)") = true
    ∧ same (text% "return - 1") (text% "return (-1)") = true
    ∧ same (text% "return + 1") (text% "(return) + 1") = true
    ∧ same (text% "if return { 1 }") (text% "if (return) { 1 }") = true := by decide +kernel

/-- A `catch` belongs to the innermost open `try`, and an `else` to the `if` before it
(syntax.catch-attachment, syntax.else-attachment). -/
example : same (text% "try try a catch e => b") (text% "try (try a catch e => b)") = true
    ∧ same (text% "try g(try a) catch e => b") (text% "try (g((try a))) catch e => b") = true
    ∧ same (text% "if a { b } else { c } else d") (text% "(if a { b } else { c }) else d") = true
    := by decide +kernel

/-- An `else` before the `{` of an `if let` is a fallback in its head, and a line that ends with
the head is an error (syntax.if-let-heads). -/
example : same (text% "if let Some(x) = a else b { x }") (text% "if let Some(x) = (a else b) { x }")
      = true
    ∧ bodyErrorAt (text% "if let Some(x) =\n  a { x }") = none
    ∧ bodyErrorAt (text% "if let Some(x) = a\n{ x }") = some 18 := by decide +kernel

/-- A bound test is a whole condition (syntax.bound-tests). -/
example : bodyErrorAt (text% "if T: Show + Eq { 1 } else if U: Eq { 2 }") = none
    ∧ bodyErrorAt (text% "if a && T: Show { 1 }") = some 9 := by decide +kernel

/-- A closure parameter marked `inout` is a name (syntax.closure-parameters). -/
example : bodyErrorAt (text% "|inout a, (b, c)| a") = none
    ∧ bodyErrorAt (text% "|inout (a, b)| a") = some 7 := by decide +kernel

/-- `comptime` stands before an `if`, a `match` or a `for`, and never after `else`
(syntax.staging-annotations). -/
example : bodyErrorAt (text% "comptime if a { 1 } else { 2 }") = none
    ∧ bodyErrorAt (text% "comptime g()") = some 9
    ∧ bodyErrorAt (text% "if a { 1 } else comptime if b { 2 }") = some 16 := by decide +kernel

/-- Parentheses around an expression are no tuple, unless they hold a comma
(syntax.expression-parentheses). -/
example : same (text% "(a)") (text% "a") = true ∧ same (text% "(a,)") (text% "a") = false
    ∧ bodyErrorAt (text% "()") = none := by decide +kernel

/-- `?` is a hole before a `.` too (syntax.holes-before-dots). -/
example : same (text% "?.len()") (text% "(?).len()") = true := by decide +kernel

/-- A `///` comment stands directly before a declaration only (syntax.doc-comment-placement). A
separator that the end of its line inserts comes before it (syntax.inserted-token-positions), so
the error of a head without a body is there. -/
example : errorAt (text% "/// A.\n/// B.\nfn f() {}") = none
    ∧ errorAt (text% "/// A.\nimpl A {}") = some ("E0100", 0)
    ∧ errorAt (text% "/// A.\n\nfn f() {}") = some ("E0100", 0)
    ∧ errorAt (text% "fn f() {} /// A.") = some ("E0100", 10)
    ∧ errorAt (text% "fn f() /// A.\n{}") = some ("E0100", 6)
    ∧ errorAt (text% "fn f(); /// A.\nfn g() {}") = some ("E0100", 6) := by decide +kernel

/-- One that no code follows, before a lexical error or the end of the file, is an error at the
comment. One that a string left open holds comes after that error, and isn't read
(syntax.doc-comment-placement, syntax.lexical-errors). -/
example : errorAt (text% "fn f() {\n/// a\n007\n}") = some ("E0100", 9)
    ∧ errorAt (text% "fn f() {\n/// a\n") = some ("E0100", 9)
    ∧ errorAt (text% "fn f() {}\n/// a\n007") = some ("E0100", 10)
    ∧ errorAt (inBody (text% "\"a{b /// c")) = some ("E0005", 9) := by decide +kernel

/-- An example is an expression, and its error is at its place in the file (syntax.doc-examples). -/
example : errorAt (text% "/// ex: f() == 1\nfn f() -> i64 { 1 }") = none
    ∧ errorAt (text% "/// ex: f( == 1\nfn f() -> i64 { 1 }") = some ("E0100", 11) := by decide +kernel

/-- Of a lexical error and a grammar error, the first in the file is reported, and the tokens
before a lexical error are read without a terminator after them (syntax.lexical-errors,
syntax.first-error). -/
example : errorAt (text% "fn f( {}\n\"a") = some ("E0100", 6)
    ∧ errorAt (text% "fn f() {}\n\"a") = some ("E0005", 10)
    ∧ errorAt (text% "fn f()\n`") = some ("E0002", 7) := by decide +kernel

/-- A `$` could begin a splice, and a `without` after a function type its limits, so the error is at
the token after them (syntax.grammar-errors). After another type, `without` is the error. -/
example : errorAt (text% "fn f() { quote { $..x } }") = some ("E0100", 18)
    ∧ errorAt (text% "fn f() { quote type { $..x } }") = some ("E0100", 23)
    ∧ errorAt (text% "fn f(g: fn() without 5) {}") = some ("E0100", 21)
    ∧ errorAt (text% "fn f() { let g: fn() without alloc = h }") = some ("E0100", 29)
    ∧ errorAt (text% "fn f() -> fn() without 5 {}") = some ("E0100", 23)
    ∧ errorAt (text% "fn f(g: i64 without 5) {}") = some ("E0100", 12) := by decide +kernel

/-- An error at the end of a file is after its last token (syntax.inserted-token-positions). -/
example : errorAt (text% "fn f(\n\n") = some ("E0100", 5)
    ∧ errorAt (text% "fn f() {;; ") = some ("E0100", 10) := by decide +kernel

end Stilt.Grammar.Examples
