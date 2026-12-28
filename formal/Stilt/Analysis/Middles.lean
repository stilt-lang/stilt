import Stilt.Analysis.Keys

/-!
# The middle of a search

`a + (b - a) / c`, for `c` a literal at least 2, and `(a + b) / 2`, when `a` is proved at least 0,
lie between `a` and `b` when `a ≤ b` is proved, and below `b` when `a < b` is
(facts.relative-bounds). The bounds are facts between the operation's value and the terms of `a` and
`b`, so `a` and `b` are linear forms, read off the text of the operation (`Expr.linear`), and the
facts where the operation starts prove `a ≤ b`: no expression of a linear form changes a fact
(facts.linear-forms). A mark on a part of the operation doesn't hide it.
-/

namespace Stilt

/-- The linear form that an expression's text has, a term plus a number (facts.linear-forms). -/
def Expr.linear : Expr → Option (Term × Int)
  | .var x => some (.val x, 0)
  | .int k => some (.zero, k)
  | .op (.list .len) [.var xs] => some (.len xs, 0)
  | .op (.convert _ _) [e] => e.linear
  | .op (.arith .add _) [e, .int c] => e.linear.map fun l => (l.1, l.2 + c)
  | .op (.arith .sub _) [e, .int c] => e.linear.map fun l => (l.1, l.2 - c)
  | .form (.proved _) e => e.linear
  | _ => none

/-- The operands of the arithmetic operation `o`, marked or not. -/
def Expr.arith? (o : Arith) : Expr → Option (Expr × Expr)
  | .op (.arith o' _) [a, b] => if o' = o then some (a, b) else none
  | .form (.proved _) e => e.arith? o
  | _ => none

/-- The linear forms of `a` and `b` in `(a + b) / 2`, with `true`, and in `a + (b - a) / c` for `c`
at least 2, with `false`. -/
def middleOf (o : Op) (es : List Expr) : Option ((Term × Int) × (Term × Int) × Bool) :=
  match o, es with
  | .arith .div _, [e, .int 2] =>
    match e.arith? .add with
    | some (a, b) =>
      match a.linear, b.linear with
      | some la, some lb => some (la, lb, true)
      | _, _ => none
    | none => none
  | .arith .add _, [a, e] =>
    match e.arith? .div with
    | some (e, .int c) =>
      match e.arith? .sub with
      | some (b, a') =>
        match a.linear, b.linear, a'.linear with
        | some la, some lb, some la' => if 2 ≤ c ∧ la = la' then some (la, lb, false) else none
        | _, _, _ => none
      | none => none
    | _ => none
  | _, _ => none

/-- The bounds of the middle of `a` and `b`, of the linear forms `t + c` and `u + k`, against both,
where the facts `F` prove `a ≤ b`, and for `(a + b) / 2`, `half`, that `a` is at least 0
(facts.relative-bounds). -/
def middleBounds (F : Facts) : (Term × Int) × (Term × Int) × Bool → List Diff
  | ((t, c), (u, k), half) =>
    match F.bound t u with
    | some m =>
      if m ≤ k - c ∧ (half = true → (F.bound .zero t).any (· ≤ c)) then
        [⟨t, .res, -c⟩, ⟨.res, u, if m < k - c then k - 1 else k⟩]
      else []
    | none => []

/-- What an operation gives, from the facts `F` where it starts, with the bounds of its value when it
is the middle of a search. -/
def midRes (L : Bool) (F : Facts) (o : Op) (es : List Expr) (r : Res) : Res :=
  match middleOf o es with
  | some m =>
    let ds := middleBounds F.close m
    { r with post := (r.post.insertAll ds).tidy L, tt := (r.tt.insertAll ds).tidy L,
             ff := (r.ff.insertAll ds).tidy L }
  | none => r

theorem midRes_ok (L : Bool) (F : Facts) (o : Op) (es : List Expr) (r : Res) :
    (midRes L F o es r).ok = r.ok := by
  unfold midRes; split <;> rfl

end Stilt
