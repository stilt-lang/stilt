import Stilt.Arrays
import Stilt.Panics.Reaches

/-!
# The number of an array's elements

What the checks of arrays promise (`Program.ArraysKept`): a list literal that makes an
`Array<T, n>` gives, when its evaluation reaches a value, an array of `n` elements
(generics.array-literals), and a write to an element of an array, or to a place inside one, gives
an array of as many elements (generics.arrays).

They are the two steps of the paragraph's "a sequence of exactly `n` values": that every array of
a run has its type's size is left out. It would take the invariant through every step of the
evaluator, and a check that no other code writes the list of an array's record, which the calculus
allows to a hand-written program and the export never writes.
-/

namespace Stilt

variable {D : Decls}

/-- Evaluating a list of expressions reaches as many values. -/
theorem Eval.list_reaches_length {σ : Type} {run : Expr → Eval σ Value} :
    ∀ {es : List Expr} {s s' : σ} {vs : List Value}, (Eval.list run es s).Reaches vs s' →
      vs.length = es.length
  | [], _, _, _, h => by obtain ⟨rfl, -⟩ := Eval.pure_reaches h; rfl
  | e :: es, _, _, _, h => by
    obtain ⟨v, s₁, -, h⟩ := Eval.bind_reaches h
    obtain ⟨vs, s₂, h₁, h⟩ := Eval.bind_reaches h
    obtain ⟨rfl, -⟩ := Eval.pure_reaches h
    simp [Eval.list_reaches_length h₁]

/-- What an array's literal reaches is an array of the literal's elements. -/
theorem eval_arrayLit {M : Memory Copy.State} (h : D.Arrays) {R : Name} (hR : arrayName R = true)
    {τs : List Ty} {τ : Ty} {es : List Expr} {n : Nat} {s s' : Copy.State} {v : Value}
    (hv : (eval D M n (.record R τs [(arrayField, .list τ es)]) s).Reaches v s') :
    ∃ vs, v = .record R [(arrayField, .list vs)] ∧ vs.length = es.length := by
  cases n with
  | zero => cases hv
  | succ m =>
    obtain ⟨written, s₁, h₁, h₂⟩ := Eval.bind_reaches hv
    obtain ⟨u, s₂, h₃, h₄⟩ := Eval.bind_reaches h₁
    obtain ⟨rest, s₃, h₅, h₆⟩ := Eval.bind_reaches h₄
    obtain ⟨rfl, -⟩ := Eval.pure_reaches h₅
    obtain ⟨rfl, -⟩ := Eval.pure_reaches h₆
    cases m with
    | zero => cases h₃
    | succ k =>
      obtain ⟨vs, s₄, h₇, h₈⟩ := Eval.bind_reaches h₃
      obtain ⟨rfl, -⟩ := Eval.pure_reaches h₈
      refine ⟨vs, ?_, Eval.list_reaches_length h₇⟩
      unfold Eval.declare at h₂
      cases hr : D.record? R with
      | none => rw [hr] at h₂; cases h₂
      | some r =>
        rw [hr] at h₂
        have hm := List.mem_of_find?_eq_some hr
        have hn : r.name = R := by simpa using List.find?_some hr
        obtain ⟨-, -, σ, hf⟩ := h.records r hm (hn ▸ hR)
        simp only [hf] at h₂
        exact (Eval.pure_reaches h₂).1

/-- A write at an index of a list, or at a place inside the element there, keeps the list's
length. -/
theorem Value.set_index_length {vs : List Value} {i : Int} {p : Path} {w v : Value}
    (h : (Value.list vs).set (.index i :: p) w = .ok v) : ∃ us, v = .list us ∧ us.length = vs.length := by
  simp only [Value.set] at h
  split at h
  · rename_i x _
    cases hx : x.set p w with
    | error e => simp [hx, Functor.map, Except.map] at h
    | ok x' =>
      simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h
      exact ⟨_, h.symm, List.length_set⟩
  · cases h

/-- A write to an element of an array, or inside one, keeps the array's number of elements. -/
theorem Value.set_element {R : Name} {vs : List Value} {i : Int} {p : Path} {w v : Value}
    (h : (Value.record R [(arrayField, .list vs)]).set (.field arrayField :: .index i :: p) w = .ok v) :
    ∃ us, v = .record R [(arrayField, .list us)] ∧ us.length = vs.length := by
  rw [Value.set] at h
  simp only [List.lookup_cons_self] at h
  cases hx : (Value.list vs).set (.index i :: p) w with
  | error e => simp [hx, Functor.map, Except.map] at h
  | ok x' =>
    obtain ⟨us, rfl, hl⟩ := Value.set_index_length hx
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨us, by rw [← h]; simp [assocSet], hl⟩

/-- What the checks of arrays promise. `literals`: each list literal that the program writes for an
`Array<T, n>`, run with any fuel from any state, whatever the order of write-back, reaches nothing
but arrays of `n` elements (generics.array-literals). `writes`: a write to an element of an array,
or to a place inside one, leaves an array of as many elements (generics.arrays).

Missing from generics.arrays: that every array of a run has as many elements as its type says.
`from_list` and `Array.map` build an array from a list whose length only a test, or the body of the
library's `List.map`, gives, so no rule that types an array's record knows it. -/
structure Program.ArraysKept (p : Program) : Prop where
  literals : ∀ l ∈ p.recordLits, arrayName l.1 = true → ∀ τ es, l.2 = [(arrayField, Expr.list τ es)] →
    ∀ (w : WriteBack) (n : Nat) (τs : List Ty) (s s' : Copy.State) (v : Value),
      (eval p.decls (Copy.memoryWith w) n (.record l.1 τs l.2) s).Reaches v s' →
      ∃ vs, v = .record l.1 [(arrayField, .list vs)] ∧ arraySize? l.1 = some (vs.length : Int)
  writes : ∀ (R : Name) (vs : List Value) (i : Int) (path : Path) (w v : Value),
    (Value.record R [(arrayField, .list vs)]).set (.field arrayField :: .index i :: path) w = .ok v →
    ∃ us, v = .record R [(arrayField, .list us)] ∧ us.length = vs.length

/-- The checks of arrays keep their promise. -/
theorem Program.ArrayLiterals.kept {p : Program} (h : p.ArrayLiterals) (hD : p.decls.Arrays) :
    p.ArraysKept where
  literals l hl hR τ es he w n τs s s' v hv := by
    rw [he] at hv
    obtain ⟨vs, rfl, hlen⟩ := eval_arrayLit hD hR hv
    exact ⟨vs, rfl, by rw [h l hl hR τ es he, hlen]⟩
  writes _ _ _ _ _ _ h := Value.set_element h

end Stilt
