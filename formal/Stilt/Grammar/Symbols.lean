import Stilt.Grammar.Classes
import Stilt.Grammar.Engine

/-!
# The symbols of the grammar

The terminals of the Reference's productions, with the classes of tokens that each
stands for, and the names of the productions.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The terminals (syntax.token-classes). -/
inductive Term where
  /-- A token spelled as it is. -/
  | punct (p : Punct)
  | keyword (k : Keyword)
  /-- A contextual keyword (syntax.contextual-keywords). -/
  | word (w : Contextual)
  | lower | upper
  /-- A `lower` that can begin a path where a limit clause can start: a `without` doesn't, unless a
  `.` follows it (syntax.contextual-keywords). -/
  | pathStart
  /-- A `lower` or an `Upper` that a `:` follows. -/
  | lowerColon | upperColon
  | wildcard | int | float | str | strHead | strMid | strTail | format | doc
  /-- `SEP`. -/
  | sep
  /-- `TOKEN`. -/
  | token
  /-- The `>` that closes a list, or either half of a `>>`. -/
  | close
  | firstHalf | secondHalf
  /-- A `{` that begins a record literal. -/
  | recordBrace
  /-- A `{` that begins the arms of a `catch`, and no pattern. -/
  | armsBrace
  /-- A `without` that a `{` follows. -/
  | withoutBrace
  /-- The `$` of a splice, and that of a spread. -/
  | splice | spread
  | endOfFile
  deriving DecidableEq, Repr

/-- The binary operators' levels, from the loosest (expressions.precedence). -/
inductive Level where
  | fallback | or | and | compare | bitOr | bitXor | bitAnd | shift | add | mul
  deriving DecidableEq, Repr

/-- The names of the productions. A name with `head` stands for two: the production of an
expression, and that of a head (syntax.heads). -/
inductive Name where
  | file | item | inherentMember | implMember | limits
  | fn | generics | generic | bound | whereClause | implWhere | whereBound | nextBound
  | typeDecl | field | variant | payload | trait | traitMember | const | test
  | effect | operation
  | «syntax» | macroArm | matcher | templateItem | paren | bracket | brace | macro
  | type | fnType | effectRef | row
  | pattern | alt | fieldPattern
  | block | stmt | quote | splice | spread | fieldInit | «if» | matchArm | iterable
  | expr (l : Level) (head : Bool) | unary (head : Bool) | postfix (head : Bool)
  | catchArm (head : Bool)
  deriving DecidableEq, Repr

/-! ## The classes of a terminal -/

/-- The set of a list of classes. -/
def setOf (cs : List Class) : Nat := cs.foldl (fun n c => n ||| 1 <<< c.index) 0

/-- Every contextual keyword's classes. -/
def wordClasses : List Class :=
  Contextual.all.map .word ++ Contextual.all.map .wordColon ++ [.withoutBrace, .withoutDot]

/-- The brackets, `$` and `;`, which `TOKEN` leaves out (syntax.macros). -/
def notTokens : List Punct :=
  [.lparen, .rparen, .lbracket, .rbracket, .lbrace, .rbrace, .dollar, .semi, .shr]

/-- The classes of the tokens that a terminal stands for. -/
def Term.classes : Term → List Class
  | punct .lbrace => [.punct .lbrace, .recordBrace, .nameBrace]
  | punct .dollar => [.punct .dollar, .spliceDollar, .spreadDollar]
  | punct p => [.punct p]
  | keyword k => [.keyword k]
  | word .without => [.word .without, .wordColon .without, .withoutBrace, .withoutDot]
  | word w => [.word w, .wordColon w]
  | lower => [.lower, .lowerColon] ++ wordClasses
  | pathStart => [.lower, .lowerColon] ++ wordClasses.filter fun c =>
      c != .word .without && c != .wordColon .without && c != .withoutBrace
  | upper => [.upper, .upperColon]
  | lowerColon => .lowerColon :: Contextual.all.map .wordColon
  | upperColon => [.upperColon]
  | wildcard => [.wildcard] | int => [.int] | float => [.float] | str => [.str]
  | strHead => [.strHead] | strMid => [.strMid] | strTail => [.strTail] | format => [.format]
  | doc => [.doc] | sep => [.punct .semi]
  | token =>
    ((Punct.all.filter (· ∉ notTokens)).map .punct) ++ Keyword.all.map .keyword ++ wordClasses
      ++ [.firstHalf, .secondHalf, .lower, .lowerColon, .upper, .upperColon, .wildcard, .int,
        .float, .str, .strHead, .strMid, .strTail, .format]
  | close => [.punct .gt, .firstHalf, .secondHalf]
  | firstHalf => [.firstHalf] | secondHalf => [.secondHalf]
  | recordBrace => [.recordBrace]
  | armsBrace => [.punct .lbrace]
  | withoutBrace => [.withoutBrace]
  | splice => [.spliceDollar] | spread => [.spreadDollar]
  | endOfFile => [.endOfFile]

/-- A terminal that is read as itself wherever it can stand, before any other symbol: a
contextual keyword (syntax.contextual-keywords), a name before its `:`, and the brace of a record
(syntax.record-literal-braces) or of the arms of a `catch`. -/
def Term.special : Term → Bool
  | word _ | lowerColon | upperColon | recordBrace | armsBrace => true
  | _ => false

/-! ## Numbers, by which the kernel compares symbols -/

def Term.index : Term → Nat
  | punct p => p.ctorIdx
  | lower => 60 | upper => 61 | lowerColon => 62 | upperColon => 63 | wildcard => 64 | int => 65
  | float => 66 | str => 67 | strHead => 68 | strMid => 69 | strTail => 70 | format => 71
  | doc => 72 | sep => 73 | token => 74 | close => 75 | firstHalf => 76 | secondHalf => 77
  | recordBrace => 78 | armsBrace => 79 | withoutBrace => 80 | splice => 81 | spread => 82
  | endOfFile => 83 | pathStart => 84
  | keyword k => 90 + k.ctorIdx
  | word w => 140 + w.ctorIdx

/-- Every terminal. -/
def allTerms : List Term :=
  Punct.all.map .punct ++ Keyword.all.map .keyword ++ Contextual.all.map .word
    ++ [.lower, .pathStart, .upper, .lowerColon, .upperColon, .wildcard, .int, .float, .str,
      .strHead, .strMid, .strTail, .format, .doc, .sep, .token, .close, .firstHalf, .secondHalf, .recordBrace,
      .armsBrace, .withoutBrace, .splice, .spread, .endOfFile]

def Level.all : List Level :=
  [.fallback, .or, .and, .compare, .bitOr, .bitXor, .bitAnd, .shift, .add, .mul]

/-- Every name. -/
def Name.all : List Name :=
  [.file, .item, .inherentMember, .implMember, .limits, .fn, .generics, .generic, .bound,
    .whereClause, .implWhere, .whereBound, .nextBound, .typeDecl, .field, .variant, .payload, .trait,
    .traitMember, .const, .test, .effect, .operation, .syntax, .macroArm, .matcher, .templateItem, .paren,
    .bracket, .brace, .macro, .type, .fnType, .effectRef, .row, .pattern, .alt, .fieldPattern,
    .block, .stmt, .quote, .splice, .spread, .fieldInit, .if, .matchArm, .iterable]
  ++ [false, true].flatMap fun h =>
    Level.all.map (Name.expr · h) ++ [.unary h, .postfix h, .catchArm h]

theorem Name.mem_all (n : Name) : n ∈ all := by
  cases n with
  | expr l h => cases l <;> cases h <;> decide
  | unary h => cases h <;> decide
  | «postfix» h => cases h <;> decide
  | catchArm h => cases h <;> decide
  | _ => decide

end Stilt.Grammar
