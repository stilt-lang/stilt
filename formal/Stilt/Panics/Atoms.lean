import Stilt.Ops

/-!
# The shapes of tests

What an expression is where a test, a guard or an index reads it: a variable, a literal, the
length of a list, the difference of two of them, or a comparison that gives facts (`Expr.test?`).
Each reader comes with the theorem that says what the expression it accepts is.
-/

namespace Stilt

/-- The variable an expression reads, if it is one. -/
def Expr.readVar? : Expr → Option Name
  | .var d => some d
  | _ => none

/-- Whether an expression is the literal `0`. -/
def Expr.isZero : Expr → Bool
  | .int 0 => true
  | _ => false

theorem Expr.eq_of_readVar? {e : Expr} {d : Name} (h : e.readVar? = some d) : e = .var d := by
  cases e <;> simp_all [Expr.readVar?]

theorem Expr.eq_of_isZero {e : Expr} (h : e.isZero = true) : e = .int 0 := by
  unfold Expr.isZero at h
  split at h
  · rfl
  · cases h

/-- The list whose length an expression reads, `xs.len()`. -/
def Expr.lenOf? : Expr → Option Name
  | .op (.list .len) [a] => a.readVar?
  | _ => none

theorem Expr.eq_of_lenOf? {e : Expr} {xs : Name} (h : e.lenOf? = some xs) :
    e = .op (.list .len) [.var xs] := by
  unfold Expr.lenOf? at h
  split at h
  · rw [Expr.eq_of_readVar? h]
  · cases h

/-- The integer literal an expression is, if it is one. -/
def Expr.intLit? : Expr → Option Int
  | .int k => some k
  | _ => none

/-- An arithmetic operation on `i64`, and its operands. -/
def Expr.arithOf? : Expr → Option (Arith × Expr × Expr)
  | .op (.arith o .i64) [a, b] => some (o, a, b)
  | _ => none

theorem Expr.eq_of_arithOf? {e a b : Expr} {o : Arith} (h : e.arithOf? = some (o, a, b)) :
    e = .op (.arith o .i64) [a, b] := by
  unfold Expr.arithOf? at h
  split at h
  · cases h; rfl
  · cases h

theorem Expr.eq_of_intLit? {e : Expr} {k : Int} (h : e.intLit? = some k) : e = .int k := by
  unfold Expr.intLit? at h
  split at h
  · cases h; rfl
  · cases h

/-- The list whose length less a non-negative literal an expression reads:
`xs.len()`, less `0`, and `xs.len() - c` (facts.range-loops). -/
def Expr.lenLess? (e : Expr) : Option (Name × Int) :=
  match e.arithOf? with
  | some (.sub, a, b) => match a.lenOf?, b.intLit? with
    | some xs, some c => if 0 ≤ c then some (xs, c) else none
    | _, _ => none
  | _ => e.lenOf?.map (·, 0)

theorem Expr.eq_of_lenLess? {e : Expr} {xs : Name} {c : Int} (h : e.lenLess? = some (xs, c)) :
    0 ≤ c ∧ (e = .op (.list .len) [.var xs] ∧ c = 0 ∨
      e = .op (.arith .sub .i64) [.op (.list .len) [.var xs], .int c]) := by
  unfold Expr.lenLess? at h
  split at h
  · rename_i a b he
    split at h
    · rename_i ys c' ha hb
      split at h
      · cases h
        exact ⟨by assumption, .inr (by rw [Expr.eq_of_arithOf? he, Expr.eq_of_lenOf? ha,
          Expr.eq_of_intLit? hb])⟩
      · cases h
    · cases h
  · cases he : e.lenOf? with
    | none => rw [he] at h; cases h
    | some ys =>
      rw [he] at h
      cases h
      exact ⟨Int.le_refl _, .inl ⟨Expr.eq_of_lenOf? he, rfl⟩⟩

/-- The variable and the literal offset an index reads: `j` with `0`, `j + k` with
`k`, and `j - k` with `-k`, for a literal `k` that isn't negative (facts.range-loops). -/
def Expr.offset? (e : Expr) : Option (Name × Int) :=
  match e.readVar? with
  | some j => some (j, 0)
  | none => match e.arithOf? with
    | some (o, a, b) => match a.readVar?, b.intLit? with
      | some j, some k =>
        if 0 ≤ k then
          match o with
          | .add => some (j, k)
          | .sub => some (j, -k)
          | _ => none
        else none
      | _, _ => none
    | none => none

theorem Expr.eq_of_offset? {e : Expr} {j : Name} {k : Int} (h : e.offset? = some (j, k)) :
    e = .var j ∧ k = 0 ∨ 0 ≤ k ∧ e = .op (.arith .add .i64) [.var j, .int k] ∨
      0 ≤ -k ∧ e = .op (.arith .sub .i64) [.var j, .int (-k)] := by
  unfold Expr.offset? at h
  split at h
  · rename_i j' hj
    cases h; exact .inl ⟨Expr.eq_of_readVar? hj, rfl⟩
  · split at h
    · rename_i o a b _ he
      split at h
      · rename_i j' k' ha hb
        split at h
        · rename_i hk
          rw [Expr.eq_of_arithOf? he, Expr.eq_of_readVar? ha, Expr.eq_of_intLit? hb]
          split at h <;> cases h
          · exact .inr (.inl ⟨hk, rfl⟩)
          · exact .inr (.inr ⟨by simpa using hk, by simp⟩)
        · cases h
      · cases h
    · cases h

/-- A test that gives facts: of a variable against `0`, of a variable against a list's
length, or of an integer literal against a list's length, with its comparison and whether the
variable, or the literal, is on the left. -/
inductive Atom where
  | zero (c : Cmp) (x : Name) (left : Bool)
  | len (c : Cmp) (x xs : Name) (left : Bool)
  | lit (c : Cmp) (k : Int) (xs : Name) (left : Bool)

/-- The test of an integer literal against a list's length, `0 < xs.len()` or
`xs.len() > 0`, if it is one. -/
def litTest? (c : Cmp) (a b : Expr) : Option Atom :=
  match a.intLit?, b.lenOf?, a.lenOf?, b.intLit? with
  | some k, some xs, _, _ => some (.lit c k xs true)
  | _, _, some xs, some k => some (.lit c k xs false)
  | _, _, _, _ => none

/-- The test that an expression is, if it is one. -/
def Expr.test? : Expr → Option Atom
  | .op (.compare c _) [a, b] =>
    match a.readVar?, b.isZero, a.isZero, b.readVar?, b.lenOf?, a.lenOf? with
    | some d, true, _, _, _, _ => some (.zero c d true)
    | _, _, true, some d, _, _ => some (.zero c d false)
    | some i, _, _, _, some xs, _ => some (.len c i xs true)
    | _, _, _, some i, _, some xs => some (.len c i xs false)
    | _, _, _, _, _, _ => litTest? c a b
  | _ => none

/-- The shapes of a test. -/
theorem Expr.test?_spec {e : Expr} {t : Atom} (h : e.test? = some t) : ∃ k,
    (∃ c d, t = .zero c d true ∧ e = .op (.compare c k) [.var d, .int 0]) ∨
    (∃ c d, t = .zero c d false ∧ e = .op (.compare c k) [.int 0, .var d]) ∨
    (∃ c i xs, t = .len c i xs true ∧ e = .op (.compare c k) [.var i, .op (.list .len) [.var xs]]) ∨
    (∃ c i xs, t = .len c i xs false ∧ e = .op (.compare c k) [.op (.list .len) [.var xs], .var i]) ∨
    (∃ c n xs, t = .lit c n xs true ∧ e = .op (.compare c k) [.int n, .op (.list .len) [.var xs]]) ∨
    (∃ c n xs, t = .lit c n xs false ∧ e = .op (.compare c k) [.op (.list .len) [.var xs], .int n]) := by
  unfold Expr.test? at h
  split at h
  · rename_i c k a b
    refine ⟨k, ?_⟩
    split at h <;> (try simp only [Option.some.injEq] at h) <;> (try subst h)
    · rename_i d ha hb; exact .inl ⟨c, d, rfl, by rw [Expr.eq_of_readVar? ha, Expr.eq_of_isZero hb]⟩
    · rename_i d ha hb _; exact .inr (.inl ⟨c, d, rfl, by rw [Expr.eq_of_isZero ha, Expr.eq_of_readVar? hb]⟩)
    · rename_i i xs ha hb _ _
      exact .inr (.inr (.inl ⟨c, i, xs, rfl, by rw [Expr.eq_of_readVar? ha, Expr.eq_of_lenOf? hb]⟩))
    · rename_i i xs ha hb _ _ _
      exact .inr (.inr (.inr (.inl ⟨c, i, xs, rfl, by rw [Expr.eq_of_readVar? ha, Expr.eq_of_lenOf? hb]⟩)))
    · unfold litTest? at h
      split at h <;> (try simp only [Option.some.injEq] at h) <;> (try subst h)
      · rename_i n xs ha hb
        exact .inr (.inr (.inr (.inr (.inl ⟨c, n, xs, rfl,
          by rw [Expr.eq_of_intLit? ha, Expr.eq_of_lenOf? hb]⟩))))
      · rename_i xs n hl hn _
        exact .inr (.inr (.inr (.inr (.inr ⟨c, n, xs, rfl,
          by rw [Expr.eq_of_lenOf? hl, Expr.eq_of_intLit? hn]⟩))))
      · cases h
  · cases h

end Stilt
