/-!
# The special values of `std.math`

The functions of `std.math` are specified within a tolerance, but for a list of values that are
exact (std.math-special-values). The list is written by function and by argument, so one call may
match two of its items, as `pow(1.0, NaN)` does. `Special1.unique` and `Special2.unique` prove that
two items never disagree, and `Special1.neg` that the list keeps the symmetry of the odd functions.
-/

namespace Stilt

namespace Library.Math

/-- A value of `f64`, as the list tells them apart: NaN, an infinity or a zero with its sign, or
another number, by its sign and its magnitude. -/
inductive F64 where
  | nan
  | inf (neg : Bool)
  | zero (neg : Bool)
  | fin (neg : Bool) (magnitude : Rat)

namespace F64

def one : F64 := .fin false 1

/-- `-x`. -/
def neg : F64 → F64
  | .nan => .nan
  | .inf s => .inf !s
  | .zero s => .zero !s
  | .fin s q => .fin (!s) q

/-- A value below zero: `-0.0` isn't one. -/
inductive Negative : F64 → Prop
  | inf : Negative (.inf true)
  | fin {q : Rat} : Negative (.fin true q)

/-- A value beyond 1 or -1. -/
inductive Beyond : F64 → Prop
  | inf {s : Bool} : Beyond (.inf s)
  | fin {s : Bool} {q : Rat} : 1 < q → Beyond (.fin s q)

end F64

/-- The functions of one argument. -/
inductive Fn1 where
  | exp | log | log2 | log10 | sin | cos | tan | asin | acos | atan | sinh | cosh | tanh | cbrt
  deriving DecidableEq

/-- Those of two. -/
inductive Fn2 where
  | pow | atan2 | hypot
  deriving DecidableEq

def Fn1.isLog : Fn1 → Bool
  | .log | .log2 | .log10 => true
  | _ => false

/-- The functions that turn round, and so have no value at an infinity. -/
def Fn1.turns : Fn1 → Bool
  | .sin | .cos | .tan => true
  | _ => false

/-- Those with `f(-x) = -f(x)`. -/
def Fn1.odd : Fn1 → Bool
  | .sin | .tan | .asin | .atan | .sinh | .tanh | .cbrt => true
  | _ => false

open F64 in
/-- **The exact values of the functions of one argument** (std.math-special-values). -/
inductive Special1 : Fn1 → F64 → F64 → Prop
  | nan {f : Fn1} : Special1 f .nan .nan
  | expLow : Special1 .exp (.inf true) (.zero false)
  | expHigh : Special1 .exp (.inf false) (.inf false)
  | logZero {f : Fn1} {s : Bool} : f.isLog = true → Special1 f (.zero s) (.inf true)
  | logNegative {f : Fn1} {x : F64} : f.isLog = true → Negative x → Special1 f x .nan
  | logInf {f : Fn1} : f.isLog = true → Special1 f (.inf false) (.inf false)
  | logOne {f : Fn1} : f.isLog = true → Special1 f one (.zero false)
  | turns {f : Fn1} {s : Bool} : f.turns = true → Special1 f (.inf s) .nan
  | asin {x : F64} : Beyond x → Special1 .asin x .nan
  | acos {x : F64} : Beyond x → Special1 .acos x .nan
  | odd {f : Fn1} {s : Bool} : f.odd = true → Special1 f (.zero s) (.zero s)
  | cosZero {s : Bool} : Special1 .cos (.zero s) one
  | expZero {s : Bool} : Special1 .exp (.zero s) one

open F64 in
/-- **Those of two arguments** (std.math-special-values): a NaN gives NaN but where `pow` and
`hypot` say otherwise. -/
inductive Special2 : Fn2 → F64 → F64 → F64 → Prop
  | nan {f : Fn2} {x y : F64} : x = .nan ∨ y = .nan →
      (f = .pow → x ≠ one ∧ ∀ s, y ≠ .zero s) →
      (f = .hypot → ∀ s, x ≠ .inf s ∧ y ≠ .inf s) → Special2 f x y .nan
  | powZero {x : F64} {s : Bool} : Special2 .pow x (.zero s) one
  | powOne {y : F64} : Special2 .pow one y one
  | hypotLeft {y : F64} {s : Bool} : Special2 .hypot (.inf s) y (.inf false)
  | hypotRight {x : F64} {s : Bool} : Special2 .hypot x (.inf s) (.inf false)

/-- **No two items of the list disagree.** -/
theorem Special1.unique {f : Fn1} {x r r' : F64} (h : Special1 f x r) (h' : Special1 f x r') :
    r = r' := by
  cases h <;> cases h' <;> first
    | rfl
    | (rename_i h h'; revert h h'; cases f <;> simp [Fn1.isLog, Fn1.turns, Fn1.odd]; done)
    | (simp_all [Fn1.isLog, Fn1.turns, Fn1.odd]; done)
    | (rename_i h; cases h; done)
    | (rename_i h _; cases h; done)
    | (rename_i _ h; cases h; done)

theorem Special2.unique {f : Fn2} {x y r r' : F64} (h : Special2 f x y r)
    (h' : Special2 f x y r') : r = r' := by
  cases h <;> cases h' <;> first
    | rfl
    | (rename_i hp hh; simp_all; done)
    | (rename_i hn hp hh; first
        | exact absurd rfl (hp rfl).1
        | exact absurd rfl ((hp rfl).2 _)
        | exact absurd rfl (hh rfl _).1
        | exact absurd rfl (hh rfl _).2)

/-- **The odd functions are odd on the list too**: the value at `-x` is that at `x` with its sign
changed. -/
theorem Special1.neg {f : Fn1} (hf : f.odd = true) {x r : F64} (h : Special1 f x r) :
    Special1 f x.neg r.neg := by
  cases h with
  | nan => exact .nan
  | turns h => exact .turns h
  | asin h => cases h with
    | inf => exact .asin .inf
    | fin h => exact .asin (.fin h)
  | odd h => exact .odd h
  | acos _ | expLow | expHigh | cosZero | expZero => cases hf
  | logZero h | logNegative h | logInf h | logOne h => cases f <;> cases h <;> cases hf

-- NaN gives NaN, but `pow(NaN, -0.0)` is 1 and `hypot(NaN, -inf)` is `inf`.
example : Special1 .sin .nan .nan ∧ Special2 .atan2 .nan .one .nan ∧
    Special2 .pow .nan (.zero true) .one ∧ Special2 .hypot .nan (.inf true) (.inf false) :=
  ⟨.nan, .nan (.inl rfl) (by simp) (by simp), .powZero, .hypotRight⟩
-- `sin(-0.0)` is `-0.0`, and `log(-0.0)` is `-inf`, where the logarithm of any other value below
-- zero is NaN.
example : Special1 .sin (.zero true) (.zero true) ∧ Special1 .log (.zero true) (.inf true) ∧
    Special1 .log (.fin true 1) .nan :=
  ⟨.odd rfl, .logZero rfl, .logNegative rfl .fin⟩
-- The list says nothing of `cos(1.0)`, which only the tolerance does.
example (r : F64) : ¬ Special1 .cos .one r := fun h => by
  cases h with
  | logOne h => cases h
  | logNegative h _ => cases h

end Library.Math

end Stilt
