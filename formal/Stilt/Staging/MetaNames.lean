import Stilt.Staging.FillHoles
import Stilt.Staging.Meta

/-!
# The names of an expansion

Three kinds of names stand in the code of the expansion `k`: those of the use's parts, those that
its quotes bind, which `mark k` marks, and those that `fresh` makes. `Apart k` holds of the first:
a name that a program writes (`written_apart`), and a name that another expansion made
(`own_apart`, `fresh_apart`), which a use inside an expansion may have in its parts.
-/

namespace Stilt.Staging.Meta

/-- A name that a program can write. -/
def Written (x : Name) : Prop := '#' ∉ x.toList ∧ '$' ∉ x.toList

/-- A name that a quote binds in the expansion `k` (macros.quote-hygiene). -/
def Own (k : Nat) (x : Name) : Prop := ∃ y, Written y ∧ x = mark k y

/-- A name that is no hole, and that the expansion `k` doesn't make. -/
structure Apart (k : Nat) (x : Name) : Prop where
  hole : x.toList.head? ≠ some '$'
  own : ¬Own k x
  fresh : ∀ i s, x ≠ freshName k i s

theorem run_length {c d : Char} (h : d ≠ c) : ∀ {n m : Nat} {l l' : List Char},
    List.replicate n c ++ d :: l = List.replicate m c ++ d :: l' → n = m ∧ l = l'
  | 0, 0, _, _, e => ⟨rfl, by simpa using e⟩
  | 0, _ + 1, _, _, e => by simp [List.replicate_succ, h] at e
  | _ + 1, 0, _, _, e => by simp [List.replicate_succ, Ne.symm h] at e
  | n + 1, m + 1, l, l', e => by
    have := run_length h (n := n) (m := m) (l := l) (l' := l') (by simpa [List.replicate_succ] using e)
    exact ⟨congrArg (· + 1) this.1, this.2⟩

theorem fresh_toList (k n : Nat) (s : String) : (freshName k n s).toList =
    List.replicate (k + 1) '#' ++ '~' :: (List.replicate n '~' ++ '.' :: s.toList) := by
  simp [freshName, List.replicate_succ]

/-- **A name from `fresh` is distinct from every other** (macros.tokens-and-code): of another
expansion, of another call, which has other steps left, and of another text. -/
theorem fresh_inj {k k' n n' : Nat} {s s' : String} (h : freshName k n s = freshName k' n' s') :
    k = k' ∧ n = n' ∧ s = s' := by
  have h := congrArg String.toList h
  rw [fresh_toList, fresh_toList] at h
  obtain ⟨hk, h⟩ := run_length (by decide) h
  obtain ⟨hn, h⟩ := run_length (by decide) h
  exact ⟨by omega, hn, String.ext h⟩

theorem mark_toList (k : Nat) (y : Name) :
    (mark k y).toList = y.toList ++ List.replicate (k + 1) '#' := by simp [mark]

/-- No quote binds a name that `fresh` made. -/
theorem own_ne_fresh {k k' i : Nat} {s : String} {x : Name} (h : Own k x) : x ≠ freshName k' i s := by
  obtain ⟨y, hy, rfl⟩ := h
  intro h
  have h := congrArg String.toList h
  rw [mark_toList, fresh_toList] at h
  cases hl : y.toList with
  | nil =>
    rw [hl, List.nil_append] at h
    have : '~' ∈ List.replicate (k + 1) '#' := h ▸ by simp
    exact absurd (List.eq_of_mem_replicate this) (by decide)
  | cons c l =>
    rw [hl, List.replicate_succ (n := k'), List.cons_append, List.cons_append, List.cons.injEq] at h
    exact hy.1 (by rw [hl, h.1]; exact List.mem_cons_self)

theorem written_apart {k : Nat} {x : Name} (h : Written x) : Apart k x where
  hole hx := h.2 (List.mem_of_mem_head? hx)
  own := by
    rintro ⟨y, _, rfl⟩
    exact h.1 (by rw [mark_toList]; simp)
  fresh i s := by
    rintro rfl
    exact h.1 (by rw [fresh_toList]; simp)

/-- What a quote of another expansion binds is apart from this one's names. -/
theorem own_apart {k k' : Nat} (hk : k' ≠ k) {x : Name} (h : Own k' x) : Apart k x where
  hole := by
    obtain ⟨y, hy, rfl⟩ := h
    rw [mark_toList]
    intro hx
    cases hl : y.toList with
    | nil => rw [hl] at hx; simp [List.replicate_succ] at hx
    | cons c l =>
      rw [hl] at hx
      exact hy.2 (by rw [hl]; simp_all)
  own := by
    obtain ⟨y, hy, rfl⟩ := h
    rintro ⟨z, hz, h⟩
    exact hk (mark_inj hy.1 hz.1 h).1
  fresh _ _ := own_ne_fresh h

/-- And so is what `fresh` makes in another expansion. -/
theorem fresh_apart {k k' : Nat} (hk : k' ≠ k) (i : Nat) (s : String) : Apart k (freshName k' i s) where
  hole := by rw [fresh_toList]; simp [List.replicate_succ]
  own h := own_ne_fresh h rfl
  fresh _ _ h := hk (fresh_inj h).1

theorem drop_run {c : Char} : ∀ (n : Nat) {d : Char} (l : List Char), d ≠ c →
    (List.replicate n c ++ d :: l).dropWhile (· == c) = d :: l
  | 0, d, l, h => by simp [h]
  | n + 1, _, l, h => by
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons, ite_eq_left (by simp)]
    exact drop_run n l h

/-- The text of a fresh name is the one that `fresh` was given (macros.tokens-and-code). -/
theorem text_fresh (k n : Nat) (s : String) : textOf (freshName k n s) = s := by
  unfold textOf
  rw [fresh_toList, List.replicate_succ, List.cons_append]
  change String.ofList ((((List.replicate k '#' ++ '~' :: (List.replicate n '~' ++ '.' :: s.toList)).dropWhile
    (· == '#')).dropWhile (· == '~')).drop 1) = s
  rw [drop_run k _ (by decide)]
  change String.ofList (((List.replicate (n + 1) '~' ++ '.' :: s.toList).dropWhile _).drop 1) = s
  rw [drop_run (n + 1) _ (by decide)]
  simp

/-- The text of a name that a program writes is the name. -/
theorem text_written {x : Name} (h : Written x) : textOf x = x := by
  unfold textOf
  split
  · rename_i cs hx; exact absurd (hx ▸ List.mem_cons_self) h.1
  · simp

/-- The names that a macro's run may have with `n` steps left: those of its parts, `U`, and those
that its calls of `fresh` made, each with as many steps left or more. -/
def Known (U : Name → Prop) (k n : Nat) (x : Name) : Prop := U x ∨ ∃ i s, n ≤ i ∧ x = freshName k i s

theorem Known.mono {U : Name → Prop} {k n n' : Nat} (hn : n' ≤ n) {x : Name} (h : Known U k n x) :
    Known U k n' x := h.imp id fun ⟨i, s, hi, hx⟩ => ⟨i, s, Nat.le_trans hn hi, hx⟩

/-- **A name from `fresh` is new at each call** (macros.tokens-and-code): the call that leaves `n`
steps makes a name that no value had before it. -/
theorem fresh_new {U : Name → Prop} {k n : Nat} (hU : ∀ x, U x → Apart k x) (s : String) :
    ¬Known U k (n + 1) (freshName k n s) := by
  rintro (h | ⟨i, s', hi, h⟩)
  · exact (hU _ h).fresh _ _ rfl
  · have := (fresh_inj h).2.1; omega

theorem Known.hole {U : Name → Prop} {k n : Nat} (hU : ∀ x, U x → Apart k x) {x : Name}
    (h : Known U k n x) : x.toList.head? ≠ some '$' := by
  rcases h with h | ⟨i, s, _, rfl⟩
  · exact (hU _ h).hole
  · rw [fresh_toList]; simp [List.replicate_succ]

end Stilt.Staging.Meta
