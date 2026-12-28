import Stilt.Grammar.Parser

/-!
# Rules about names, declarations, types and statements

Texts that each rule accepts, and texts that it rejects, with a `‸` before the token
that no program goes on with. The kernel computes them.
-/

namespace Stilt.Grammar.Examples

open Stilt.Lexical

/-- A file with no syntax error. -/
def accepts (cs : Text) : Bool :=
  match parseFile cs with
  | .tree _ => true
  | .error _ => false

/-- A file whose first syntax error is where the `‸` is. -/
def rejects (cs : Text) : Bool :=
  match parseFile (cs.filter (· ≠ '‸')) with
  | .tree _ => false
  | .error e => e.offset == (cs.takeWhile (· ≠ '‸')).length

/-- Both files parse, and to one tree form. -/
def alike (a b : Text) : Bool :=
  match parseFile a, parseFile b with
  | .tree f, .tree g => printFile f == printFile g
  | _, _ => false

/-! ## Names and separators -/

/-- A name of the wrong case is a syntax error (lexical.case.wrong-case). -/
example : [text% "fn ‸Parse() {}", text% "fn ‸_Parse() {}", text% "type ‸point = { x: i64 }",
    text% "const ‸limit: i64 = 1", text% "type P = { ‸X: i64 }", text% "trait T { fn ‸Get(self) }",
    text% "fn f(‸Count: i64) {}", text% "trait T<‸t> {}", text% "type S = | ‸circle",
    text% "trait ‸shape {}", text% "module ‸Std.io",
    text% "fn f() { let a = point ‸{ x: 0 } }"].all rejects := by decide +kernel

/-- Contextual keywords are names outside their places, and only a limit follows `without`
(lexical.contextual-keywords.as-names). -/
example : accepts (text% "use std.io\nfn f() / io { let escaping = 1 }")
    ∧ rejects (text% "fn f(escaping‸: i64) {}") ∧ rejects (text% "fn f() without ‸fast {}") := by
  decide +kernel

/-- No literal begins with `'` (lexical.no-characters). -/
example : rejects (text% "fn f() { let a = ‸'a' }") := by decide +kernel

/-- A field that lacks its comma is an error on its line (lexical.terminators-never-replace-commas). -/
example : accepts (text% "type S = {\n  w: i64,\n  h: i64\n}")
    ∧ rejects (text% "type S = {\n  w: i64‸\n  h: i64\n}")
    ∧ rejects (text% "fn f() {\n  let a = { x: 1‸\n    y: 2 }\n}")
    ∧ rejects (text% "fn f() {\n  let { x‸\n    y } = a\n}") := by decide +kernel

/-- `;` separates items, statements, and a header's path from its limits
(lexical.explicit-separators). -/
example : accepts (text% "module a.b; without panic; use std.cli; use std.fs")
    ∧ accepts (text% "fn f() { a; b }") ∧ rejects (text% "fn f() { a ‸b }") := by decide +kernel

/-- A `use` takes names of either case after its first (syntax.paths). -/
example : accepts (text% "use std.sync.Shared") ∧ rejects (text% "use ‸Std.io") := by decide +kernel

/-! ## Declarations -/

/-- The members of a trait impl take no `pub` (syntax.programs). -/
example : accepts (text% "impl A { pub fn f(self) {} }")
    ∧ accepts (text% "impl T for A { fn f(self) {} }")
    ∧ rejects (text% "impl T for A { ‸pub fn f(self) {} }") := by decide +kernel

/-- A function can be a projection, and a function type can't (syntax.projection-results). -/
example : accepts (text% "fn f(inout self) -> inout i64 { yield self }")
    ∧ rejects (text% "fn f(g: fn() -> ‸inout i64) {}") := by decide +kernel

/-- Row variables are a function's, and value parameters a function's, a type's or an impl's
(syntax.lowercase-generics). -/
example : accepts (text% "fn f<e, n: i64>() {}") ∧ accepts (text% "type P<n: i64> = { x: i64 }")
    ∧ accepts (text% "impl<n: i64> P<n> {}") ∧ rejects (text% "impl<e‸> P {}")
    ∧ rejects (text% "trait T<‸n: i64> {}") := by decide +kernel

/-- An `escaping` parameter has a function type and no mode (syntax.escaping-parameters). -/
example : accepts (text% "fn f(escaping g: fn()) {}")
    ∧ rejects (text% "fn f(escaping g: ‸(fn())) {}")
    ∧ rejects (text% "fn f(inout escaping ‸g: fn()) {}")
    ∧ rejects (text% "fn f(escaping ‸inout g: fn()) {}") := by decide +kernel

/-- Only functions and impls take bounds (syntax.bounds-placement). -/
example : accepts (text% "fn f<T: Show>(t: T) {}") ∧ accepts (text% "impl<T: Show> P<T> {}")
    ∧ rejects (text% "type P<T‸: Show> = { x: T }") ∧ rejects (text% "trait T<U‸: Show> {}") := by
  decide +kernel

/-- A list in `<…>` holds at least one (syntax.generic-lists). -/
example : [text% "fn f<‸>() {}", text% "type P<‸> = { x: i64 }", text% "impl<‸> P {}"].all rejects := by
  decide +kernel

/-- A single variant needs its `|`, and a payload a field (syntax.variants). -/
example : accepts (text% "type Id = | UserId") ∧ accepts (text% "type S = A | B(x: i64)")
    ∧ rejects (text% "type Id = UserId‸") ∧ rejects (text% "type V = | V(‸)") := by decide +kernel

/-- A `where` is on its signature's line, and a `without` there or on the next. The grammar takes
several clauses after a header (syntax.limit-clauses). -/
example : accepts (text% "module a\nwithout panic\nwithout alloc")
    ∧ accepts (text% "fn f<T>(t: T) where T: Show\nwithout panic {}")
    ∧ rejects (text% "fn f<T>(t: T)‸\nwhere T: Show {}") := by decide +kernel

/-- After the comma of a function's `where`, a `without` that a `.` follows begins a bound, and any
other begins the limit clause (syntax.contextual-keywords). The comma can be the last. -/
example : accepts (text% "fn f() where C.I: Show, {}")
    ∧ alike (text% "fn f() where C.I: Show, without panic {}")
      (text% "fn f() where C.I: Show without panic {}")
    ∧ accepts (text% "fn f() where C.I: Show, without.I: Show without panic {}")
    ∧ rejects (text% "fn f() where C.I: Show, without ‸I: Show {}")
    ∧ accepts (text% "pub extern fn f() where C.I: Show, without panic {}")
    ∧ accepts (text% "trait T { fn f() where C.I: Show, without panic {} }") := by decide +kernel

/-- An impl has no limit clause, so there a `without` is a name (syntax.contextual-keywords). -/
example : accepts (text% "impl A where C.I: Show, {}")
    ∧ accepts (text% "impl T for A where C.I: Show, without.I: Show {}")
    ∧ rejects (text% "impl A where C.I: Show, without ‸panic {}") := by decide +kernel

/-! ## Types -/

/-- A `lower` type takes no arguments (syntax.lowercase-types). -/
example : accepts (text% "fn f(x: Mod<i64>) {}") ∧ rejects (text% "fn f(x: i64‸<A>) {}") := by
  decide +kernel

/-- A type's arguments may be values, and none is computed (syntax.value-arguments). -/
example : accepts (text% "fn f(a: M<7>, b: A<T, -1>, c: F<true>, d: M<PRIME>, e: A<T, n>) {}")
    ∧ rejects (text% "fn f(a: A<T, n ‸+ 1>) {}") := by decide +kernel

/-- Record types, open ones, and spreads (syntax.record-types-and-spreads). -/
example : accepts (text% "fn f(a: { f: T }, b: { f: T, .. }, c: (..T, i64), d: fn(..T)) {}")
    ∧ rejects (text% "fn f(a: ‸..T) {}") := by decide +kernel

/-- One comma comes before the `..` of an open record, and may come after the last field of a closed
one (syntax.types, syntax.declarations). -/
example : accepts (text% "fn f<T: { x: i64, .. }>(a: { x: i64, }) {}")
    ∧ rejects (text% "fn f(a: { x: i64,‸, .. }) {}") ∧ rejects (text% "fn f<T: { x: i64,‸, .. }>() {}")
    ∧ rejects (text% "fn f(a: { x: i64, ..‸, }) {}") ∧ rejects (text% "fn f(a: { ‸.. }) {}") := by
  decide +kernel

/-- A function type's generics are type parameters (syntax.polymorphic-function-types). -/
example : accepts (text% "fn f(g: fn<T>(T) -> T) {}") ∧ rejects (text% "fn f(g: fn<‸e>()) {}") := by
  decide +kernel

/-- `(T)` is `T`, and `(T,)` a tuple (syntax.type-parentheses). -/
example : alike (text% "fn f(a: (T)) {}") (text% "fn f(a: T) {}")
    ∧ accepts (text% "fn f(a: (T,), b: ()) {}")
    ∧ alike (text% "fn f(a: (T,)) {}") (text% "fn f(a: T) {}") = false := by decide +kernel

/-- A `/` gives its row to the innermost function type that has none (syntax.rows). -/
example : alike (text% "fn f(g: fn() -> fn() / io / e) {}")
      (text% "fn f(g: fn() -> (fn() / io) / e) {}")
    ∧ alike (text% "fn f(g: fn() -> fn() / io) {}") (text% "fn f(g: fn() -> (fn()) / io) {}") = false
    := by decide +kernel

/-- A `without {` gives its limits to the innermost function type, and a `without` with a bare limit
is the function's (syntax.function-type-limits). -/
example : alike (text% "fn f(g: fn() -> fn() without {alloc}) {}")
      (text% "fn f(g: fn() -> (fn() without {alloc})) {}")
    ∧ alike (text% "fn f(g: fn() -> fn() without {alloc}) {}")
      (text% "fn f(g: fn() -> (fn()) without {alloc}) {}") = false
    ∧ alike (text% "fn f() -> fn() without alloc {}") (text% "fn f() -> (fn()) without alloc {}")
    ∧ accepts (text% "fn f() -> fn() without {alloc} {}")
    ∧ rejects (text% "fn f(g: fn() without {‸unsafe}) {}") := by decide +kernel

/-! ## Statements and expressions -/

/-- `yield` is a statement, and a let-else is a `let` of a fallback (syntax.statements). -/
example : accepts (text% "fn f() { yield a }") ∧ rejects (text% "fn f() { let a = ‸yield b }")
    ∧ alike (text% "fn f() { let Some(x) = a else b }") (text% "fn f() { let Some(x) = (a else b) }")
    := by decide +kernel

/-- `{ x }` is a block and `{ x: x }` a record, and a tuple may be one spread
(syntax.record-literal-braces). -/
example : accepts (text% "fn f() { let a = { x } }") ∧ accepts (text% "fn f() { let a = { x: x } }")
    ∧ rejects (text% "fn f() { let a = { x ‸, y: 1 } }") ∧ accepts (text% "fn f() { (..e) }")
    ∧ rejects (text% "fn f() { if a == ‸{ x: 1 } { b } }") := by decide +kernel

/-- A key path begins with a `.`, and goes on with fields, calls and indexes (syntax.key-paths). -/
example : accepts (text% "fn f() { xs.sort_by(.name.len()[0]); ys.map(.0) }")
    ∧ alike (text% "fn f() { .a.b }") (text% "fn f() { (.a).b }") := by decide +kernel

/-- A use of a macro is a primary, and takes no trailing block in a head (syntax.macro-uses). -/
example : accepts (text% "fn f() { swap!(a, b); m!(x).len(); m!(x) { a } }")
    ∧ accepts (text% "fn f() { if m!(x) { a } }")
    ∧ rejects (text% "fn f() { if m!(x) { a } ‸{ b } }")
    ∧ accepts (text% "fn f() { match a { m!(x) => b } }") := by decide +kernel

/-- Effects in rows, `await` as a member, and handlers in the heads of a `with`
(syntax.effect-forms). -/
example : accepts (text% "fn f() / {Log, async} { t.await() }")
    ∧ accepts (text% "fn f() { with (handler Log { fn log() { a } }) { b } }")
    ∧ rejects (text% "fn f() { with ‸handler Log { fn log() { a } } { b } }") := by decide +kernel

/-- `..` binds more loosely than every operator, and stands only in a `for`
(syntax.range-precedence). -/
example : alike (text% "fn f() { for i in 0..n + 1 { a } }")
      (text% "fn f() { for i in 0..(n + 1) { a } }")
    ∧ rejects (text% "fn f() { let a = 0‸..3 }") := by decide +kernel

/-- `$` stands only in a quote and in a `syntax` (syntax.macro-checks). -/
example : accepts (text% "fn f() { quote { $a } }") ∧ rejects (text% "fn f() { ‸$a }")
    ∧ accepts (text% "syntax m { ($x:expr) => $x }") := by decide +kernel

/-- A head's `{` can be a pattern's or a type's, in a `catch` arm or a closure's parameters, and
no record's or quote's (expressions.heads, syntax.heads). -/
example : accepts (text% "fn f() { if try g() catch { x } => x == 1 { a } }")
    ∧ accepts (text% "fn f() { if h == |r: { x: i64 }| r.x { a } }")
    ∧ rejects (text% "fn f() { if h == ‸{ x: 1 } { a } }")
    ∧ rejects (text% "fn f() { if h == ‸quote { 1 } { a } }")
    ∧ accepts (text% "fn f() { if h == (quote { 1 }) { a } }") := by decide +kernel

end Stilt.Grammar.Examples
