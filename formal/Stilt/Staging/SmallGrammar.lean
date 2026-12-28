import Stilt.Staging.Settled

/-!
# A small grammar, and the patterns it tells apart

`small` is a grammar of operands joined by operators, with closures `|a, b| e` and
`try e catch x => e`. It keeps the properties that `Grammar` asks, although its forms hold `,`
and `=>`. The examples below run on it: what each rule of macros.pattern-checks refuses fits a
use in two ways, and a use that its pattern allows matches as macros.matching says.
-/

namespace Stilt.Staging

/-- Where a reader of an expression stands, `tries` the `try`s whose `catch` is still to come. -/
inductive Reading where
  /-- An operand comes next. -/
  | operand (tries : Nat)
  /-- An operand was read: the expression may end when no `try` is open. -/
  | read (tries : Nat)
  /-- A closure's parameter comes next, or its `|`. -/
  | param (tries : Nat)
  | afterParam (tries : Nat)
  /-- The name a `catch` binds comes next, then its `=>`. -/
  | caught (tries : Nat)
  | arrow (tries : Nat)
  | failed
  deriving DecidableEq

/-- One tree read. -/
def Reading.step : Reading → Tree → Reading
  | .operand n, .group .paren _ => .read n
  | .operand n, .tok (.lower _) | .operand n, .tok (.upper _) => .read n
  | .operand n, .tok (.atom s) =>
    if s = "|" then .param n else if s = "try" then .operand (n + 1)
    else if s = "-" || s = "catch" then .failed else .read n
  | .read n, .tok (.atom s) =>
    if s = "-" then .operand n
    else match n with
      | n + 1 => if s = "catch" then .caught n else .failed
      | 0 => .failed
  | .param n, .tok (.lower _) => .afterParam n
  | .afterParam n, .tok .comma => .param n
  | .afterParam n, .tok (.atom s) => if s = "|" then .operand n else .failed
  | .caught n, .tok (.lower _) => .arrow n
  | .arrow n, .tok .arrow => .operand n
  | _, _ => .failed

/-- An expression of the small grammar. -/
def isExpr (ts : List Tree) : Bool := ts.foldl Reading.step (.operand 0) = .read 0

/-- A pattern or a type of the small grammar: a name, or an `Upper` one with a group. -/
def isName : List Tree → Bool
  | [.tok t] => !t.isStop
  | [.tok (.upper _), .group _ _] => true
  | _ => false

theorem Reading.failed_stays (ts : List Tree) : ts.foldl Reading.step .failed = .failed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

theorem Reading.stop {n : Nat} {t : Tok} (h : t.isStop = true) :
    Reading.step (.read n) (.tok t) = .failed ∧ Reading.step (.operand n) (.tok t) = .failed := by
  cases t <;> first | exact Bool.noConfusion h | exact ⟨rfl, rfl⟩

/-- The small grammar. -/
def small : Grammar where
  form
    | .expr, ts => isExpr ts
    | .pattern, ts | .type, ts => isName ts
    | _, _ => true
  nonempty k hk := by cases k <;> first | rfl | exact Bool.noConfusion hk
  starts k hk t a h := by
    cases ht : t.isStop with
    | false => rfl
    | true =>
      cases k with
      | expr =>
        simp only [isExpr, List.foldl_cons, (Reading.stop ht).2, Reading.failed_stays] at h
        exact Bool.noConfusion h
      | pattern | type => rcases a with _ | ⟨_, _ | _⟩ <;> cases t <;> simp_all [isName, Tok.isStop]
      | _ => exact Bool.noConfusion hk
  ends k hk a b ha hb hne hs := by
    rcases b with _ | ⟨⟨t⟩ | ⟨d, us⟩, b⟩
    · exact hne rfl
    · replace hs : t.isStop = true := hs
      cases k with
      | expr =>
        simp only [isExpr, decide_eq_true_eq] at ha hb
        rw [List.foldl_append, ha, List.foldl_cons, (Reading.stop hs).1, Reading.failed_stays] at hb
        exact Reading.noConfusion hb
      | pattern | type =>
        rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, a⟩⟩⟩
        · simp [isName] at ha
        all_goals
          cases x with
          | tok x => cases x <;> cases b <;> simp_all [isName]
          | group => simp [isName] at ha
      | _ => exact Bool.noConfusion hk
    · exact hs

/-! ## Names for the examples -/

private abbrev x : Tree := .tok (.lower "x")
private abbrev y : Tree := .tok (.lower "y")
private abbrev z : Tree := .tok (.lower "z")
private abbrev one : Tree := .tok (.atom "1")
private abbrev two : Tree := .tok (.atom "2")
private abbrev minus : Tree := .tok (.atom "-")
private abbrev bar : Tree := .tok (.atom "|")
private abbrev comma : Tree := .tok .comma
private abbrev colon : Tree := .tok (.atom ":")
private abbrev dots : Matcher := .tok (.atom ":")

/-- The forms that a pattern gives the fragments of a use, when it matches. -/
private def matched (ms : List Matcher) (ts : List Tree) : Option (List Found) :=
  match runAll small ms ts with
  | some (fs, []) => some fs
  | _ => none

/-! ## Followers -/

/-- An `expr` fragment followed by a `-` is refused (macros.pattern-checks): `x - 1 - 2` fits it
in two ways, with `$a` the form `x` or the form `x - 1`. -/
example : checkAll true [.frag "a" .expr, .tok (.atom "-"), .frag "b" .expr] = false ∧
    FitsAll small [.frag "a" .expr, .tok (.atom "-"), .frag "b" .expr] [x, minus, one, minus, two]
      [.frag "a" .expr [x], .tok, .frag "b" .expr [one, minus, two]] ∧
    FitsAll small [.frag "a" .expr, .tok (.atom "-"), .frag "b" .expr] [x, minus, one, minus, two]
      [.frag "a" .expr [x, minus, one], .tok, .frag "b" .expr [two]] :=
  ⟨by decide,
    .cons (a := [x]) (.frag (by decide)) (.cons (a := [minus]) .tok
      (.cons (a := [one, minus, two]) (b := []) (.frag (by decide)) .nil)),
    .cons (a := [x, minus, one]) (.frag (by decide)) (.cons (a := [minus]) .tok
      (.cons (a := [two]) (b := []) (.frag (by decide)) .nil))⟩

/-- `$($e: expr)*` breaks the rule for its fragment (macros.pattern-checks). In the whole language,
whose calls the small grammar leaves out, `f (x) (y)` is two rounds of it in two ways. -/
example : checkAll true [.rep [.frag "e" .expr] none false] = false := by decide

/-- A repetition with the separator `,` keeps the rule, and so does a fragment before a `;`
(macros.pattern-checks). -/
example : checkAll true [.rep [.frag "e" .expr] (some .comma) false] = true ∧
    checkAll true [.frag "n" .expr, .tok .semi, .rep [.frag "e" .expr] (some .comma) true] = true := by
  decide

/-- A fragment before a repetition is followed by what may come first: the repetition's first
matcher and, for `*`, what follows the repetition (macros.pattern-checks). So `$a: expr` stands
before `$(, $b: expr)*` and not before `$(, $b: expr)* - `. -/
example : checkAll true [.frag "a" .expr, .rep [.tok .comma, .frag "b" .expr] none false] = true ∧
    checkAll true [.frag "a" .expr, .rep [.tok .comma, .frag "b" .expr] none false,
      .tok (.atom "-")] = false ∧
    checkAll false [.frag "a" .expr, .rep [.tok .comma, .frag "b" .expr] none true,
      .tok .semi] = true := by
  decide

/-- A repetition without a fragment is refused (macros.pattern-checks). -/
example : checkAll true [.rep [.tok (.atom "-")] none false] = false := by decide

/-! ## Uses -/

/-- `$($e: expr),*` on `x - 1, |x, y| x, 2` gives three rounds: a closure's own `,` ends no
form, and each fragment takes the longest one (macros.matching). -/
example : matched [.rep [.frag "e" .expr] (some .comma) false]
    [x, minus, one, comma, bar, x, comma, y, bar, x, comma, two] =
      some [.rep [[.frag "e" .expr [x, minus, one]], [.frag "e" .expr [bar, x, comma, y, bar, x]],
        [.frag "e" .expr [two]]]] := by
  rfl

/-- An empty use runs no round, which `*` allows and `+` doesn't (macros.patterns). -/
example : matched [.rep [.frag "e" .expr] (some .comma) false] [] = some [.rep []] ∧
    matched [.rep [.frag "e" .expr] (some .comma) true] [] = none := ⟨rfl, rfl⟩

/-- A repetition stops before a separator that no round follows (macros.matching). So a pattern
that ends with its repetition refuses a trailing comma, and one written after it takes it. -/
example : matched [.rep [.frag "e" .expr] (some .comma) false] [x, comma] = none ∧
    matched [.rep [.frag "e" .expr] (some .comma) false, .tok .comma] [x, comma] =
      some [.rep [[.frag "e" .expr [x]]], .tok] := ⟨rfl, rfl⟩

/-- A round that fails after its first fragment matched is no round: `x: y, z` runs one round of
`$($a: name: $b: name),*` and leaves `, z` to what follows. -/
example : matched [.rep [.frag "a" .name, dots, .frag "b" .name] (some .comma) false, .tok .comma,
      .frag "c" .name] [x, colon, y, comma, z] =
    some [.rep [[.frag "a" .name [x], .tok, .frag "b" .name [y]]], .tok, .frag "c" .name [z]] := rfl

/-- Matching never goes back on a round (macros.matching): `$($a: name)* $b: name` takes every
name of `x y` for its repetition, and refuses a use that fits it. Its rounds have no separator
and a name follows them, which `settledAll` refuses. -/
example : checkAll true [.rep [.frag "a" .name] none false, .frag "b" .name] = true ∧
    settledAll (some []) [.rep [.frag "a" .name] none false, .frag "b" .name] = false ∧
    matched [.rep [.frag "a" .name] none false, .frag "b" .name] [x, y] = none ∧
    FitsAll small [.rep [.frag "a" .name] none false, .frag "b" .name] [x, y]
      [.rep [[.frag "a" .name [x]]], .frag "b" .name [y]] :=
  ⟨by decide, by decide, rfl,
    .cons (a := [x]) (.rep (.last (.cons (a := [x]) (b := []) (.frag (by decide)) .nil)) (by simp))
      (.cons (a := [y]) (b := []) (.frag (by decide)) .nil)⟩

/-- A pattern that leaves no choice on its rounds: `matches_iff_fits` holds of it. -/
example : checkAll true [.frag "n" .expr, .tok .semi, .rep [.frag "k" .expr, .tok .arrow,
      .frag "v" .expr] (some .comma) false] = true ∧
    settledAll (some []) [.frag "n" .expr, .tok .semi, .rep [.frag "k" .expr, .tok .arrow,
      .frag "v" .expr] (some .comma) false] = true := by
  decide

end Stilt.Staging
