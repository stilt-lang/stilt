import Stilt.Check.DeclsProgram
import Stilt.Check.DeclsLimits

/-!
# Examples of checked declarations

One program's declarations that `Check.wellFormed` accepts, with a record, a variant type, a
trait and its impls, an effect, a bound that writes arguments and a member type, and beside them the
same declarations with one mistake each, which it refuses: every rule of `Decls.WellFormed` but
those of constants, whose values the checker of bodies types. Then limits: the set of functions
that keeps `without panic`, `without div` and `without alloc`, found and not.
-/

namespace Stilt.Examples.CheckDecls

open Check

/-- A checker of bodies that types none: only a constant's value asks for one here. -/
private def noBodies (D : Decls) : BodyChecker D := ⟨fun _ _ _ _ _ _ => .error "no body"⟩

private def ok (D : Decls) : Bool := (wellFormed (noBodies D)).toBool

private def tp (n : Name) (bounds : List Name := []) (args : List (Name × List Ty) := []) :
    TypeParam := ⟨n, bounds, args, [], none⟩

private def arg (n : Name) (τ : Ty) : Param := ⟨.let, n, τ, none⟩

private def fn (n : Name) (ps : List Param) (r : Ty) (ts : List TypeParam := []) : FnDecl :=
  ⟨n, ts, [], ps, r, Row.pure, .unit, {}⟩

private def i64 : Ty := .int .i64

private def pair : RecordDecl := ⟨"Pair", [("first", .param "A"), ("second", .param "A")], ["A"], []⟩
private def square : RecordDecl := ⟨"Square", [("side", i64)], [], []⟩
private def shape : VariantDecl := ⟨"Shape", [("Dot", []), ("Box", [.record "Square" []])], [], []⟩

/-- `trait Area { fn area(self) -> i64 }` and `trait Holds<Item> { fn get(self) -> Item }`. -/
private def area : TraitDecl := ⟨"Area", [("area", .fn [(.let, .param "Self")] i64 Row.pure)], []⟩
private def holds : TraitDecl :=
  ⟨"Holds", [("get", .fn [(.let, .param "Self")] (.param "Item") Row.pure)], ["Item"]⟩

private def squareArea : TraitImpl :=
  ⟨"Area", .record "Square", [fn "area" [arg "self" (.record "Square" [])] i64], [], []⟩

/-- `impl<A> Holds<A> for Pair<A>`. -/
private def pairHolds : TraitImpl :=
  ⟨"Holds", .record "Pair", [fn "get" [arg "self" (.record "Pair" [.param "A"])] (.param "A")],
    [.param "A"], [tp "A"]⟩

/-- `impl<A> Pair<A> { fn left(self) -> A }`. -/
private def pairLeft : ImplDecl :=
  ⟨"Pair", [fn "left" [arg "self" (.record "Pair" [.param "A"])] (.param "A")], [tp "A"]⟩

/-- `effect Ask { fn ask(()) -> i64 }`. -/
private def ask : EffectDecl := ⟨"Ask", [("ask", .unit, i64, Row.pure)]⟩

/-- `fn each(f: fn(i64)) { … }`, whose parameter is non-escaping. -/
private def each : FnDecl :=
  ⟨"each", [], ["f/row"], [⟨.let, "f", .fn [(.let, i64)] .unit ⟨false, none, ["f/row"], [], none⟩,
    some "f/row"⟩], .unit, ⟨false, none, ["f/row"], [], none⟩, .unit, {}⟩

/-- `fn total<C: Holds>(c: C) -> C.Item`, whose member type is a type parameter of its own, which
the bound gives its trait. -/
private def total : FnDecl :=
  fn "total" [arg "c" (.param "C")] (.param "C.Item")
    [tp "C" ["Holds"] [("Holds", [.param "C.Item"])], tp "C.Item"]

private def good : Decls :=
  ⟨[pair, square], [shape], [each, total], [pairLeft], [area, holds], [squareArea, pairHolds], [ask],
    []⟩

example : ok good := by decide +kernel

/-! ## Types -/

/-- declarations.unique-names: two records of one name, and one field twice. -/
example : ¬ ok { good with records := [pair, square, square] } := by decide +kernel
example : ¬ ok { good with records := [pair, square, ⟨"P", [("x", i64), ("x", i64)], [], []⟩] } := by
  decide +kernel

/-- declarations.type-parameters: a field, and a payload, of a parameter that nothing declares. -/
example : ¬ ok { good with records := [pair, square, ⟨"P", [("x", .param "B")], [], []⟩] } := by
  decide +kernel
example : ¬ ok { good with variants := [shape, ⟨"V", [("A", [.param "B"])], [], []⟩] } := by
  decide +kernel

/-- effects.row-variables: only functions declare row variables, so no field's type names one. -/
example : ¬ ok { good with records := [pair, square,
    ⟨"P", [("f", .fn [] .unit ⟨false, none, ["e"], [], none⟩)], [], []⟩] } := by decide +kernel

/-- declarations.namespaces: a record and an effect of one name. -/
example : ¬ ok { good with effects := [ask, ⟨"Pair", [("f", .unit, .unit, Row.pure)]⟩] } := by
  decide +kernel

/-- handlers.declaring-effect: an effect without operations, and one with an operation twice. -/
example : ¬ ok { good with effects := [⟨"None", []⟩] } := by decide +kernel
example : ¬ ok { good with effects := [⟨"Twice",
    [("a", .unit, .unit, Row.pure), ("a", .unit, i64, Row.pure)]⟩] } := by
  decide +kernel

/-- handlers.effects-in-rows: a row that names an effect, declared and not. -/
private def asks (E : Name) : FnDecl :=
  { fn "asks" [] .unit with row := ⟨false, none, [], [E], none⟩ }
example : ok { good with functions := [each, total, asks "Ask"] } := by decide +kernel
example : ¬ ok { good with functions := [each, total, asks "Tell"] } := by decide +kernel

/-! ## Functions -/

/-- declarations.unique-names: a function, a parameter and a type parameter twice. -/
example : ¬ ok { good with functions := [each, each, total] } := by decide +kernel
example : ¬ ok { good with functions := [each, total, fn "f" [arg "x" i64, arg "x" i64] i64] } := by
  decide +kernel
example : ¬ ok { good with functions := [each, total, fn "f" [] i64 [tp "T", tp "T"]] } := by
  decide +kernel

/-- traits.inherent-names: a method with a type parameter of the name of its block's. -/
example : ¬ ok { good with impls := [⟨"Pair", [fn "of" [] i64 [tp "A"]], [tp "A"]⟩] } := by
  decide +kernel

/-- declarations.function-declarations: a signature that names an unknown type parameter. -/
example : ¬ ok { good with functions := [each, total, fn "f" [arg "x" (.param "T")] i64] } := by
  decide +kernel

/-- effects.non-escaping-parameters: a non-escaping parameter that is `inout`, and one whose
implicit row variable the function's own row lacks. -/
example : ¬ ok { good with functions :=
    [{ each with params := each.params.map ({ · with mode := .inout }) }, total] } := by decide +kernel
example : ¬ ok { good with functions := [{ each with row := Row.pure }, total] } := by decide +kernel

/-- effects.repeated-elements: a row that writes two row variables. -/
example : ¬ ok { good with functions := [each, total, { fn "f" [] i64 with
    rowParams := ["a", "b"], row := ⟨false, none, ["a", "b"], [], none⟩ }] } := by decide +kernel

/-- traits.methods: `self` at the top level, after the first parameter, and of another type. -/
example : ¬ ok { good with functions := [each, total, fn "f" [arg "self" i64] i64] } := by
  decide +kernel
example : ¬ ok { good with impls := [⟨"Square",
    [fn "f" [arg "x" i64, arg "self" (.record "Square" [])] i64], []⟩] } := by decide +kernel
example : ¬ ok { good with impls := [⟨"Square", [fn "f" [arg "self" i64] i64], []⟩] } := by
  decide +kernel

/-- traits.impl-blocks: a block of no type, and one with too few type parameters. -/
example : ¬ ok { good with impls := [⟨"Circle", [], []⟩] } := by decide +kernel
example : ¬ ok { good with impls := [⟨"Pair", [], []⟩] } := by decide +kernel

/-- traits.bound-arguments: a bound that writes two arguments for one parameter. -/
example : ¬ ok { good with functions := [each,
    fn "f" [] i64 [tp "C" ["Holds"] [("Holds", [i64, i64])]]] } := by decide +kernel

/-- traits.member-types: a member type of a parameter whose bound has none, and of no parameter. -/
example : ¬ ok { good with functions := [each,
    fn "f" [] (.param "C.Item") [tp "C" ["Area"], tp "C.Item"]] } := by decide +kernel
example : ¬ ok { good with functions := [each, fn "f" [] (.param "C.Item") [tp "C.Item"]] } := by
  decide +kernel

/-! ## Traits and impls -/

/-- traits.declaring-trait: a trait's function that isn't of a function type, and one that names a
parameter that the trait lacks. -/
example : ¬ ok { good with traits := [area, holds, ⟨"T", [("n", i64)], []⟩] } := by decide +kernel
example : ¬ ok { good with traits := [area, holds, ⟨"T", [("f", .fn [] (.param "X") Row.pure)], []⟩] } := by
  decide +kernel

/-- traits.impl-members: an impl that lacks a function of its trait, and one that has another. -/
example : ¬ ok { good with traitImpls := [⟨"Area", .record "Square", [], [], []⟩] } := by
  decide +kernel
example : ¬ ok { good with traitImpls := [{ squareArea with
    fns := squareArea.fns ++ [fn "more" [] i64] }] } := by decide +kernel

/-- traits.impl-signatures: a function of another type than its trait's. -/
example : ¬ ok { good with traitImpls := [⟨"Area", .record "Square",
    [fn "area" [arg "self" (.record "Square" [])] .bool], [], []⟩] } := by decide +kernel

/-- `trait Mark {}`, and an impl of it for a type, whose parameters are `ps`. -/
private def mark : TraitDecl := ⟨"Mark", [], []⟩
private def marked (R : Name) (ps : List TypeParam) : TraitImpl := ⟨"Mark", .record R, [], [], ps⟩

/-- traits.coherence: two impls of a trait for one type. -/
example : ok { good with traits := [area, holds, mark], traitImpls := [marked "Square" []] } := by
  decide +kernel
example : ¬ ok { good with
    traits := [area, holds, mark], traitImpls := [marked "Square" [], marked "Square" []] } := by
  decide +kernel

/-- traits.trait-arguments: an impl that gives its trait no argument. -/
example : ¬ ok { good with traitImpls := [{ pairHolds with args := [] }] } := by decide +kernel

/-- traits.implementing-trait: an impl with no parameter for a type that has one. -/
example : ok { good with traits := [area, holds, mark], traitImpls := [marked "Pair" [tp "A"]] } := by
  decide +kernel
example : ¬ ok { good with traits := [area, holds, mark], traitImpls := [marked "Pair" []] } := by
  decide +kernel

/-- traits.name-clashes: an inherent function with the name of a function of a trait that the type
implements, by an impl that the program writes and by a structural one. A record that holds a
function has no structural `Eq`, so its `eq` clashes with nothing. -/
example : ¬ ok { good with impls := [⟨"Square", [fn "area" [] i64], []⟩] } := by decide +kernel
example : ¬ ok { good with impls := [⟨"Square", [fn "eq" [] i64], []⟩] } := by decide +kernel
example : ok { good with
    records := [pair, square, ⟨"Task", [("run", .fn [] .unit Row.pure)], [], []⟩]
    impls := [⟨"Task", [fn "eq" [] i64], []⟩] } := by decide +kernel

/-! ## Limits -/

private def call (f : Name) (args : List Expr := []) : Expr :=
  .call (.fnRef f [] []) (args.map .value) i64

private def named (n : Name) (body : Expr) (l : Limits) (ps : List Param := []) : FnDecl :=
  { fn n ps i64 with body := body, limits := l }

private def program (fns : List FnDecl) : Program :=
  ⟨⟨[], [], fns, [], [], [], [], []⟩, .unit, Row.pure, {}, {}⟩

private def kept (fns : List FnDecl) : Bool := (limitsKept (program fns)).toBool

/-- `1 / 0`, which adds `panic` alone. -/
private def divides : Expr := .op (.arith .div .i64) [.int 1, .int 0]

/-- facts.inference: a function limited by `without panic` that names one without the fact, and one
that names one with it; two functions that name each other are without it together. -/
example : kept [named "a" (call "b") { panic := true }, named "b" (.int 1) {}] := by decide +kernel
example : ¬ kept [named "a" (call "b") { panic := true }, named "b" divides {}] := by decide +kernel
example : kept [named "a" (call "b") { panic := true }, named "b" (call "a") {}] := by decide +kernel

/-- effects.without-overflow: `without overflow` alone lets a division panic, and no addition
overflow. -/
example : kept [named "a" divides { overflow := true }] := by decide +kernel
example : ¬ kept [named "a" (.op (.arith .add .i64) [.var "x", .int 1]) { overflow := true }
    [arg "x" i64]] := by decide +kernel

/-- facts.div: functions that name each other have `div`, and so has a function that calls itself
on the argument that it was given, but not one that calls another. -/
example : kept [named "a" (call "b") { div := true }, named "b" (call "c") {},
    named "c" (.int 1) {}] := by decide +kernel
example : ¬ kept [named "a" (call "b") { div := true }, named "b" (call "a") {}] := by decide +kernel
example : ¬ kept [named "a" (call "a" [.var "x"]) { div := true } [arg "x" i64]] := by decide +kernel

/-- facts.allocation: a list literal allocates, and a function that names one that makes it does. -/
example : kept [named "a" (call "b") { alloc := true, copy := true }, named "b" (.int 1) {}] := by
  decide +kernel
example : ¬ kept [named "a" (call "b") { alloc := true },
    named "b" (.seq (.letIn "xs" (.list i64) (.list i64 [.int 1]) .unit) (.int 1)) {}] := by
  decide +kernel

end Stilt.Examples.CheckDecls
