import Stilt.Grammar.Symbols

/-!
# The productions

The grammar of the Reference's syntax chapter, production by production, with the
chapter's names. It differs in form where the chapter leaves a choice to the rules of
its last sections, or writes a rule on itself:

- Paths, `type_arg`, `param`, `binding` and the other short productions are written out
  where they are used, so that a choice between two forms that begin alike waits until
  they differ.
- `expr` has one production per level of the precedence table, and `built` and
  `postfix` are one production: a first form, then the fields, calls and indexes on it.
- `head` is what the names give with `head` true: the productions leave out there what
  the chapter says that a head can't hold.
- `pub extern` is followed by what `fn` and `fn_head [ limits ] [ "=" STRING ]` have in common,
  then by what is left of either.
- After `impl` and its generics, a type and a bound begin alike, so both are written out there.
- After a comma in the `where` clause of a function, `nextBound` begins with no `without`
  that starts a limit clause (syntax.contextual-keywords). An impl has no limit clause, so
  its `where` clause has a production of its own.
- A file ends with a token of its own.

`just formal-syntax` compares what each generates with what the chapter's production does.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- A right-hand side of the grammar. -/
abbrev Side := Rx Term Name

namespace Side

/-- `a b c`. -/
def all : List Side → Side
  | [] => .eps
  | [a] => a
  | a :: as => .seq a (all as)

/-- `a | b | c`. -/
def any : List Side → Side
  | [] => .eps
  | [a] => a
  | a :: as => .alt a (any as)

/-- `{ a }`. -/
def many (as : List Side) : Side := .star (all as)

/-- `[ a ]`. -/
def maybe (as : List Side) : Side := .opt (all as)

/-- A terminal. -/
def t (x : Term) : Side := .sym (.term x)

/-- A token by its spelling. -/
def p (x : Punct) : Side := t (.punct x)

/-- A keyword by its spelling. -/
def k (x : Keyword) : Side := t (.keyword x)

/-- A contextual keyword by its spelling. -/
def w (x : Contextual) : Side := t (.word x)

/-- A production. -/
def n (x : Name) : Side := .sym (.node x)

/-- `list1(a)`. -/
def list1 (a : Side) : Side := all [a, many [p .comma, a], maybe [p .comma]]

/-- `list(a)`. -/
def list (a : Side) : Side := maybe [list1 a]

/-- `[ a { SEP a } ]`. -/
def lines (a : Side) : Side := maybe [a, many [t .sep, a]]

/-- `"<" list1(a) ">"`. -/
def angles (a : Side) : Side := all [p .lt, list1 a, t .close]

/-- `"(" a ")"`, `"[" a "]"` and `"{" a "}"`. -/
def parens (a : Side) : Side := all [p .lparen, a, p .rparen]
def brackets (a : Side) : Side := all [p .lbracket, a, p .rbracket]
def braces (a : Side) : Side := all [p .lbrace, a, p .rbrace]

/-! ## Names and paths -/

/-- `lower_path`. -/
def lowerPath : Side := all [t .lower, many [p .dot, t .lower]]

/-- `use_path`. -/
def usePath : Side := all [t .lower, many [p .dot, any [t .lower, t .upper]]]

/-- `upper_path`. -/
def upperPath : Side :=
  all [any [t .upper, k .Self, all [lowerPath, p .dot, t .upper]], many [p .dot, t .upper]]

/-! ## Declarations -/

/-- `limit`, but for `unsafe`. -/
def limit : Side :=
  any ([.panic, .overflow, .alloc, .div, .copy, .fs, .net, .clock, .env, .console, .rand, .spawn,
    .exec, .locks].map w)

/-- `bounds`. -/
def bounds : Side := all [n .bound, many [p .plus, n .bound]]

/-- `type_param`. -/
def typeParam : Side := all [t .upper, maybe [p .colon, bounds]]

/-- `value_param`. -/
def valueParam : Side := all [t .lower, p .colon, n .type]

/-- `"{" field { "," field } [ "," [ ".." ] ] "}"`, a record type. -/
def recordType : Side :=
  braces (all [n .field, many [p .comma, n .field], maybe [p .comma, maybe [p .dotDot]]])

/-- `bound`. -/
def bound : Side := any [all [upperPath, maybe [angles (n .type)]], recordType]

/-- `param`. -/
def param : Side :=
  any [all [maybe [k .inout], t .lower, p .colon, n .type],
    all [w .escaping, t .lower, p .colon, n .fnType]]

/-- `self_param`. -/
def selfParam : Side := all [maybe [k .inout], k .self, maybe [p .colon, n .type]]

/-- `params`. -/
def params : Side := parens (any [list param, all [selfParam, maybe [p .comma, list param]]])

/-- `fn_head`. -/
def fnHead : Side :=
  all [k .fn, t .lower, maybe [n .generics], params, maybe [p .arrow, maybe [k .inout], n .type],
    maybe [p .slash, n .row]]

/-- `fn_body`. -/
def fnBody : Side := any [n .block, all [p .eq, p .question]]

/-- `fn`. -/
def fn : Side := all [fnHead, maybe [n .whereClause], maybe [n .limits], fnBody]

/-- `type_name`. -/
def typeName : Side := any [t .upper, all [p .dotDot, t .upper]]

/-- `type_def`. -/
def typeDef : Side :=
  let others := many [p .pipe, n .variant]
  any [braces (list (n .field)), all [p .pipe, n .variant, others],
    all [n .variant, p .pipe, n .variant, others]]

/-- `impl_generics`. -/
def implGenerics : Side := angles (any [typeParam, valueParam])

/-! ## Types -/

/-- `macro_use`. -/
def macroUse : Side := all [lowerPath, p .bang, any [n .paren, n .bracket]]

/-- `type_arg`. -/
def typeArg : Side := any [n .type, all [maybe [p .minus], t .int], k .true, k .false]

/-- `elem_type`. -/
def elemType : Side := any [n .type, all [p .dotDot, n .type]]

/-- `param_type`. -/
def paramType : Side := any [all [maybe [k .inout], n .type], all [p .dotDot, n .type]]

/-- `type`. -/
def type : Side :=
  any [t .lower, all [upperPath, maybe [angles typeArg]], parens (list elemType), recordType,
    n .fnType,
    all [k .handler, n .effectRef, maybe [p .arrow, n .type], maybe [p .slash, n .row]],
    macroUse, n .splice]

/-- `row_elem`. -/
def rowElem : Side :=
  any [w .io, k .async, all [k .raise, p .lt, n .type, t .close],
    all [upperPath, maybe [angles (n .type)]], t .lower]

/-! ## Patterns -/

/-- `field_patterns`. -/
def fieldPatterns : Side :=
  all [many [n .fieldPattern, p .comma],
    maybe [any [n .fieldPattern, all [p .dotDot, maybe [p .comma]]]]]

/-- `list_patterns`. -/
def listPatterns : Side :=
  all [many [n .pattern, p .comma],
    maybe [any [n .pattern, all [p .dotDot, maybe [t .lower], maybe [p .comma]]]]]

/-- `alt`. -/
def alt : Side :=
  any [t .wildcard, t .lower, all [maybe [p .minus], t .int], t .str, k .true, k .false,
    all [upperPath, maybe [any [parens (list1 (n .pattern)), braces fieldPatterns]]],
    parens (list (n .pattern)),
    braces (any [all [n .fieldPattern, maybe [p .comma, fieldPatterns]],
      all [p .dotDot, maybe [p .comma]]]),
    brackets listPatterns, macroUse, n .splice]

/-! ## Expressions -/

/-- `expr`. -/
def expr : Side := n (.expr .fallback false)

/-- `expr` or `head`. -/
def expression (head : Bool) : Side := n (.expr .fallback head)

/-- `assign_op`. -/
def assignOp : Side :=
  any ([.eq, .plusEq, .minusEq, .starEq, .slashEq, .percentEq, .plusWrapEq, .minusWrapEq,
    .starWrapEq, .ampEq, .pipeEq, .caretEq, .shlEq, .shrEq].map p)

/-- `binding`. -/
def binding : Side := all [n .pattern, maybe [p .colon, n .type], p .eq, expr]

/-- `elem`. -/
def elem : Side := any [expr, all [p .dotDot, expr], n .spread]

/-- `arg`. -/
def arg : Side := any [all [maybe [k .inout], expr], all [p .dotDot, expr], n .spread]

/-- `{ "," field_init } [ "," ]`. -/
def moreFields : Side := all [many [p .comma, n .fieldInit], maybe [p .comma]]

/-- The anonymous record literals of `primary`. -/
def recordLiteral : Side :=
  all [t .recordBrace,
    any [all [any [t .lower, n .splice], p .colon, expr], n .spread, all [p .dotDot, expr]],
    moreFields, p .rbrace]

/-- What follows the path of a `struct`. -/
def structBody : Side :=
  braces (any [all [p .dotDot, expr, moreFields], list (n .fieldInit)])

/-- `arms(a)`. -/
def arms (a : Side) : Side :=
  let sep := any [t .sep, p .comma]
  maybe [a, many [sep, a], maybe [sep]]

/-- A `match`. -/
def matchForm : Side := all [k .match, expression true, braces (arms (n .matchArm))]

/-- A `for`. -/
def forForm : Side := all [k .for, n .pattern, k .in, n .iterable, n .block]

/-- `interpolated`. -/
def interpolated : Side :=
  let hole := all [expr, maybe [t .format]]
  all [t .strHead, hole, many [t .strMid, hole], t .strTail]

/-- `quote`. -/
def quote : Side :=
  all [k .quote, any [n .block, all [k .type, braces (n .type)],
    all [w .pattern, braces (n .pattern)], all [w .field, braces (n .fieldInit)]]]

/-- The forms of `primary` that a head can't hold, but for those that begin with a path. -/
def braced : List Side :=
  [recordLiteral, n .block, n .if, n .quote, matchForm, all [k .loop, n .block],
    all [k .while, expression true, n .block], forForm,
    all [k .comptime, any [n .if, matchForm, forForm]],
    all [k .handler, n .effectRef, maybe [p .arrow, n .type], braces (lines (n .fn))],
    all [k .with, list1 (expression true), n .block],
    all [k .when, list1 (t .lower), n .block],
    all [k .unsafe, w .because, t .str, n .block]]

/-- The forms that begin with a path or `Self`: a name, a struct literal and a use of a macro. A
name's fields are `suffix`es. -/
def named (head : Bool) : List Side :=
  let name := any [t .lower, t .upper]
  if head then [name, k .Self, macroUse]
  else
    [name, all [many [name, p .dot], t .upper, structBody], all [k .Self, maybe [structBody]],
      all [macroUse, maybe [n .brace]]]

/-- The first form of a `postfix`. -/
def primary (head : Bool) : Side :=
  any (named head
    ++ [t .int, t .float, t .str, interpolated, k .true, k .false, k .self, p .question,
      all [p .dot, any [t .lower, t .int]], parens (list elem), brackets (list elem),
      n .splice]
    ++ if head then [] else braced)

/-- What `built` and `postfix` add to a form. -/
def suffix : Side :=
  any [all [p .dot, any [t .lower, t .upper, t .int, k .await, n .splice]], parens (list arg),
    brackets expr]

/-- The production of a level of the table: operands of the next level, and the operators between
them. `else` groups from the right, and comparisons don't chain (syntax.operator-precedence). -/
def level (l : Level) (head : Bool) : Side :=
  let left (next : Name) (ops : List Side) := all [n next, many [any ops, n next]]
  match l with
  | .fallback => all [n (.expr .or head), maybe [k .else, n (.expr .fallback head)]]
  | .or => left (.expr .and head) [p .pipePipe]
  | .and => left (.expr .compare head) [p .ampAmp]
  | .compare => all [n (.expr .bitOr head),
      maybe [any ([.eqEq, .bangEq, .lt, .le, .gt, .ge].map p), n (.expr .bitOr head)]]
  | .bitOr => left (.expr .bitXor head) [p .pipe]
  | .bitXor => left (.expr .bitAnd head) [p .caret]
  | .bitAnd => left (.expr .shift head) [p .amp]
  | .shift => left (.expr .add head) [p .shl, all [t .firstHalf, t .secondHalf]]
  | .add => left (.expr .mul head) ([.plus, .minus, .plusWrap, .minusWrap].map p)
  | .mul => left (.unary head) ([.star, .slash, .percent, .starWrap].map p)

/-- `closure_param`. -/
def closureParam : Side :=
  any [all [k .inout, t .lower, maybe [p .colon, n .type]], all [n .alt, maybe [p .colon, n .type]]]

/-- The forms of `expr` that begin with an operator or a word, and `postfix`. -/
def unary (head : Bool) : Side :=
  let e := expression head
  let oneArm := n (.catchArm head)
  let handled := if head then oneArm
    else any [oneArm, all [t .armsBrace, arms (n (.catchArm false)), p .rbrace]]
  any [all [any [p .minus, p .bang], n (.unary head)], all [k .try, e, maybe [k .catch, handled]],
    all [k .raise, e], all [k .return, maybe [e]], k .break, k .continue,
    all [p .pipe, list closureParam, p .pipe, e], all [p .pipePipe, e],
    all [k .resume, parens (maybe [expr])], n (.postfix head)]

/-! ## Macros -/

/-- `"(" { a | SEP } ")"`, `"[" … "]"` and `"{" … "}"`. -/
def groups (a : Side) : List Side :=
  let inner := many [any [a, t .sep]]
  [parens inner, brackets inner, braces inner]

/-- `( "(" … ")" | "[" … "]" )` around a macro's `matcher`s. -/
def pattern : Side :=
  let inner := many [any [n .matcher, t .sep]]
  any [parens inner, brackets inner]

/-- `"$" "(" { a | SEP } ")" [ "," | ";" ] ( "*" | "+" )`. -/
def repetition (a : Side) : Side :=
  all [p .dollar, parens (many [any [a, t .sep]]), maybe [any [p .comma, t .sep]],
    any [p .star, p .plus]]

/-- `tokens`. -/
def tokens : Side := many [any [t .token, t .sep, n .paren, n .bracket, n .brace]]

end Side

open Side

/-- The productions of programs and items. -/
def items : Name → Option Side
  | .file =>
    let rest := all [n .item, many [t .sep, n .item]]
    some (all [any [all [k .module, lowerPath, many [maybe [t .sep], n .limits],
      maybe [t .sep, rest]], maybe [rest]], t .endOfFile])
  | .limits =>
    let one := any [limit, k .unsafe]
    some (all [w .without, one, many [p .comma, one]])
  | .item =>
    let declared := any ([.typeDecl, .trait, .const, .syntax, .macro, .effect].map n)
    let doc := maybe [t .doc]
    let braced (a : Name) := braces (lines (n a))
    let filter := maybe [n .implWhere]
    let foreign := all [maybe [n .limits], maybe [p .eq, t .str]]
    some (any [all [maybe [w .meta], k .use, usePath],
      all [doc, maybe [k .pub], any [n .fn, declared]],
      all [doc, k .pub, k .extern, fnHead, any [foreign,
        all [maybe [n .whereClause], maybe [n .limits], fnBody]]],
      all [doc, k .extern, fnHead, foreign],
      all [doc, n .test],
      all [k .impl, maybe [implGenerics], type, filter, braced .inherentMember],
      all [k .impl, maybe [implGenerics], bound, k .for, n .type, filter, braced .implMember]])
  | .inherentMember =>
    some (all [maybe [t .doc], maybe [k .pub], any [n .fn, n .const]])
  | .implMember => some (all [maybe [t .doc], any [n .fn, n .const]])
  | _ => none

/-- The productions of declarations. -/
def declarations : Name → Option Side
  | .fn => some fn
  | .generics => some (angles (n .generic))
  | .generic =>
    some (any [typeParam, all [p .dotDot, typeParam], all [t .lower, maybe [p .colon, n .type]]])
  | .bound => some bound
  | .whereClause =>
    some (all [k .where, n .whereBound, many [p .comma, n .nextBound], maybe [p .comma]])
  | .implWhere => some (all [k .where, list1 (n .whereBound)])
  | .whereBound => some (all [upperPath, p .colon, bounds])
  | .nextBound =>
    let path := all [t .pathStart, many [p .dot, t .lower], p .dot, t .upper]
    some (all [any [t .upper, k .Self, path], many [p .dot, t .upper], p .colon, bounds])
  | .typeDecl =>
    some (all [k .type, t .upper, maybe [angles (any [typeName, valueParam])], p .eq,
      any [typeDef, p .question]])
  | .field => some (all [t .lower, p .colon, n .type])
  | .variant => some (all [t .upper, maybe [parens (list1 (n .payload))]])
  | .payload => some (all [maybe [t .lowerColon, p .colon], n .type])
  | .trait => some (all [k .trait, t .upper, maybe [angles typeName], braces (lines (n .traitMember))])
  | .traitMember =>
    some (all [maybe [t .doc], any [
      all [fnHead, maybe [n .whereClause], maybe [maybe [n .limits], fnBody]],
      all [k .const, t .upper, p .colon, n .type, maybe [p .eq, expr]]]])
  | .const => some (all [k .const, t .upper, p .colon, n .type, p .eq, expr])
  | .test => some (all [k .test, t .str, n .block])
  | .effect =>
    some (all [k .effect, t .upper, maybe [angles (t .upper)], braces (lines (n .operation))])
  | .operation =>
    some (all [maybe [t .doc], k .fn, t .lower, params, maybe [p .arrow, n .type],
      maybe [p .slash, n .row]])
  | _ => none

/-- The productions of macros. -/
def macros : Name → Option Side
  | .syntax => some (all [k .syntax, t .lower, braces (lines (n .macroArm))])
  | .macroArm =>
    some (all [Side.pattern, maybe [p .dollar, t .lower, p .colon, t .lower], p .fatArrow,
      n .templateItem, many [n .templateItem]])
  | .matcher =>
    some (any (all [p .dollar, t .lower, p .colon, any [t .lower, t .upper, k .type]]
      :: repetition (n .matcher) :: groups (n .matcher) ++ [t .token]))
  | .templateItem =>
    some (any (all [p .dollar, t .lower] :: repetition (n .templateItem)
      :: groups (n .templateItem) ++ [t .token]))
  | .paren => some (parens tokens)
  | .bracket => some (brackets tokens)
  | .brace => some (braces tokens)
  | .macro =>
    some (all [k .macro, t .lower, maybe [n .generics], params, p .arrow, n .type,
      maybe [p .slash, n .row], maybe [n .limits], n .block])
  | _ => none

/-- The productions of types and patterns. -/
def typesAndPatterns : Name → Option Side
  | .type => some type
  | .fnType =>
    some (all [k .fn, maybe [angles (any [typeParam, all [p .dotDot, typeParam]])],
      parens (list paramType), maybe [p .arrow, n .type], maybe [p .slash, n .row],
      maybe [t .withoutBrace, braces (list1 limit)]])
  | .effectRef => some (any [all [upperPath, maybe [angles (n .type)]], k .async])
  | .row => some (any [rowElem, braces (list rowElem)])
  | .pattern => some (all [n .alt, many [p .pipe, n .alt]])
  | .alt => some alt
  | .fieldPattern => some (all [any [t .lower, n .splice], maybe [p .colon, n .pattern]])
  | _ => none

/-- The productions of blocks and expressions. -/
def expressions : Name → Option Side
  | .block => some (braces (lines (n .stmt)))
  | .stmt =>
    some (any [all [k .let, binding], all [k .var, binding], all [k .assert, expr],
      all [k .yield, expr], all [expr, maybe [assignOp, expr]]])
  | .quote => some quote
  | .splice => some (all [t .splice, any [t .lower, parens expr]])
  | .spread => some (all [t .spread, p .dotDot, any [t .lower, parens expr]])
  | .fieldInit =>
    some (any [all [t .lower, maybe [p .colon, expr]], all [n .splice, p .colon, expr], n .spread])
  | .if =>
    let head := expression true
    some (all [k .if, any [all [k .let, n .pattern, p .eq, head],
      all [t .upperColon, p .colon, bounds], head], n .block, maybe [k .else, any [n .block, n .if]]])
  | .matchArm => some (all [n .pattern, maybe [k .if, expr], p .fatArrow, expr])
  | .iterable =>
    some (all [expression true, maybe [any [p .dotDot, p .dotDotEq], expression true]])
  | .expr l h => some (level l h)
  | .unary h => some (unary h)
  | .postfix h => some (all [primary h, many [suffix]])
  | .catchArm h =>
    let e := expression h
    some (all [n .pattern, maybe [any [all [k .if, e], all [w .because, t .str]]], p .fatArrow, e])
  | _ => none

/-- The production of each name. -/
def production (x : Name) : Side :=
  ((items x <|> declarations x) <|> macros x <|> typesAndPatterns x <|> expressions x).getD .eps

end Stilt.Grammar
