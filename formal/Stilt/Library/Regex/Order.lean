import Stilt.Library.Regex.Machine

/-!
# The match that the machine finds

`run` gives every way through a program from an instruction and a position, in the order in
which its forks prefer them, by trying each to its end. Where that ends, `search` finds the
first of them, from the leftmost position that has any (`search_eq`).

The proof gives each thread the matches that it leads to. Dropping a thread whose instruction
the list already has drops no first match. The thread before it leads to a match whenever the
dropped one does.
-/

namespace Stilt.Library.Regex

section
variable (P : List Op) (points : List Nat)

/-- The slots of each way through the program to its end, in order, or `none` when `n` turns
don't try them all. -/
def run : Nat → Nat → Nat → Slots → Option (List Slots)
  | 0, _, _, _ => none
  | n + 1, pc, i, s => match P[pc]? with
    | some .done => some [s]
    | some (.cls rs) => if hit points rs i then run n (pc + 1) (i + 1) s else some []
    | some (.jump to) => run n to i s
    | some (.split a b) => match run n a i s, run n b i s with
      | some x, some y => some (x ++ y)
      | _, _ => none
    | some (.save k) => run n (pc + 1) i (s.set k (some i))
    | some (.assert w) => if holds w points i then run n (pc + 1) i s else some []
    | none => some []

theorem run_succ {n pc i : Nat} {s : Slots} {x : List Slots} (h : run P points n pc i s = some x) :
    run P points (n + 1) pc i s = some x := by
  induction n generalizing pc i s x with
  | zero => cases h
  | succ n ih =>
    unfold run at h ⊢
    cases hop : P[pc]? with
    | none => rw [hop] at h; exact h
    | some op =>
      rw [hop] at h
      cases op with
      | done => exact h
      | cls rs =>
        dsimp only at h ⊢
        split at h
        · rename_i hc
          rw [ite_eq_left hc]; exact ih h
        · rename_i hc
          rw [ite_eq_right hc]; exact h
      | jump to => exact ih h
      | split a b =>
        dsimp only at h ⊢
        split at h
        · rename_i h1 h2
          rw [ih h1, ih h2]; exact h
        · cases h
      | save k => exact ih h
      | assert w =>
        dsimp only at h ⊢
        split at h
        · rename_i hc
          rw [ite_eq_left hc]; exact ih h
        · rename_i hc
          rw [ite_eq_right hc]; exact h

theorem run_le {n m pc i : Nat} {s : Slots} {x : List Slots} (hn : n ≤ m)
    (h : run P points n pc i s = some x) : run P points m pc i s = some x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact run_succ P points ih

theorem isEmpty_append (a b : List Slots) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> rfl

/-- Whether trying every way ends, and whether there is any, don't depend on the slots. -/
theorem run_shape (n pc i : Nat) (s s' : Slots) :
    (run P points n pc i s).map List.isEmpty = (run P points n pc i s').map List.isEmpty := by
  induction n generalizing pc i s s' with
  | zero => rfl
  | succ n ih =>
    unfold run
    split
    · rfl
    · split
      · exact ih ..
      · rfl
    · exact ih ..
    · rename_i a b _
      have h1 := ih a i s s'
      have h2 := ih b i s s'
      cases ha : run P points n a i s <;> cases ha' : run P points n a i s' <;>
        cases hb : run P points n b i s <;> cases hb' : run P points n b i s' <;>
        simp_all [isEmpty_append]
    · exact ih ..
    · split
      · exact ih ..
      · rfl
    · rfl

/-- Trying every way from the instruction and the position ends. -/
def Halts (pc i : Nat) : Prop := ∃ n x, run P points n pc i [] = some x

variable {P points}

theorem Halts.of {n pc i : Nat} {s : Slots} {x : List Slots} (h : run P points n pc i s = some x) :
    Halts P points pc i := by
  have := run_shape P points n pc i s []
  rw [h] at this
  cases h' : run P points n pc i [] with
  | none => rw [h'] at this; cases this
  | some y => exact ⟨n, y, h'⟩

theorem Halts.run {pc i : Nat} (h : Halts P points pc i) (s : Slots) :
    ∃ n x, Regex.run P points n pc i s = some x := by
  obtain ⟨n, x, h⟩ := h
  have := run_shape P points n pc i [] s
  rw [h] at this
  cases h' : Regex.run P points n pc i s with
  | none => rw [h'] at this; cases this
  | some y => exact ⟨n, y, h'⟩

open Classical in
variable (P points) in
/-- Every way from the instruction and the position, in order. -/
noncomputable def ways (pc i : Nat) (s : Slots) : List Slots :=
  if h : ∃ n x, run P points n pc i s = some x then h.choose_spec.choose else []

theorem ways_eq {n pc i : Nat} {s : Slots} {x : List Slots} (h : run P points n pc i s = some x) :
    ways P points pc i s = x := by
  have h' : ∃ n x, run P points n pc i s = some x := ⟨n, x, h⟩
  unfold ways
  rw [dite_eq_left h']
  have h1 := run_le P points (Nat.le_max_left h'.choose n) h'.choose_spec.choose_spec
  have h2 := run_le P points (Nat.le_max_right h'.choose n) h
  exact Option.some.inj (h1.symm.trans h2)

theorem ways_nil {pc i : Nat} (h : Halts P points pc i) (s s' : Slots) :
    ways P points pc i s = [] → ways P points pc i s' = [] := by
  obtain ⟨n, x, h1⟩ := h.run s
  have := run_shape P points n pc i s s'
  rw [h1] at this
  cases h2 : run P points n pc i s' with
  | none => rw [h2] at this; cases this
  | some y =>
    rw [h2] at this
    rw [ways_eq h1, ways_eq h2]
    rintro rfl
    simpa using this

/-! ## The equations of `ways` -/

theorem ways_done {pc i : Nat} {s : Slots} (h : P[pc]? = some .done) :
    ways P points pc i s = [s] ∧ Halts P points pc i := by
  have : ∀ s, run P points 1 pc i s = some [s] := fun s => by unfold run; rw [h]
  exact ⟨ways_eq (this s), .of (this s)⟩

theorem ways_out {pc i : Nat} {s : Slots} (h : P[pc]? = none) :
    ways P points pc i s = [] ∧ Halts P points pc i := by
  have : ∀ s, run P points 1 pc i s = some [] := fun s => by unfold run; rw [h]
  exact ⟨ways_eq (this s), .of (this s)⟩

theorem ways_jump {pc i to : Nat} (h : P[pc]? = some (.jump to)) (hh : Halts P points to i) :
    Halts P points pc i ∧ ∀ s, ways P points pc i s = ways P points to i s := by
  have key : ∀ s, ∃ n x, run P points n pc i s = some x ∧ ways P points to i s = x := fun s => by
    obtain ⟨n, x, h1⟩ := hh.run s
    exact ⟨n + 1, x, by unfold run; rw [h]; exact h1, ways_eq h1⟩
  exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
    obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2]⟩

theorem ways_split {pc i a b : Nat} (h : P[pc]? = some (.split a b)) (ha : Halts P points a i)
    (hb : Halts P points b i) : Halts P points pc i ∧
      ∀ s, ways P points pc i s = ways P points a i s ++ ways P points b i s := by
  have key : ∀ s, ∃ n x, run P points n pc i s = some x ∧
      ways P points a i s ++ ways P points b i s = x := fun s => by
    obtain ⟨n, x, h1⟩ := ha.run s
    obtain ⟨m, y, h2⟩ := hb.run s
    refine ⟨max n m + 1, x ++ y, ?_, by rw [ways_eq h1, ways_eq h2]⟩
    unfold run
    rw [h]
    dsimp only
    rw [run_le P points (Nat.le_max_left n m) h1, run_le P points (Nat.le_max_right n m) h2]
  exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
    obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2]⟩

theorem ways_save {pc i k : Nat} (h : P[pc]? = some (.save k)) (hh : Halts P points (pc + 1) i) :
    Halts P points pc i ∧
      ∀ s, ways P points pc i s = ways P points (pc + 1) i (s.set k (some i)) := by
  have key : ∀ s, ∃ n x, run P points n pc i s = some x ∧
      ways P points (pc + 1) i (s.set k (some i)) = x := fun s => by
    obtain ⟨n, x, h1⟩ := hh.run (s.set k (some i))
    exact ⟨n + 1, x, by unfold run; rw [h]; exact h1, ways_eq h1⟩
  exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
    obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2]⟩

theorem ways_assert {pc i w : Nat} (h : P[pc]? = some (.assert w))
    (hh : holds w points i = true → Halts P points (pc + 1) i) : Halts P points pc i ∧
      ∀ s, ways P points pc i s = if holds w points i then ways P points (pc + 1) i s else [] := by
  by_cases hw : holds w points i = true
  · have key : ∀ s, ∃ n x, run P points n pc i s = some x ∧
        ways P points (pc + 1) i s = x := fun s => by
      obtain ⟨n, x, h1⟩ := (hh hw).run s
      exact ⟨n + 1, x, by unfold run; rw [h]; dsimp only; rw [ite_eq_left hw]; exact h1, ways_eq h1⟩
    exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
      obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2, ite_eq_left hw]⟩
  · have : ∀ s, run P points 1 pc i s = some [] := fun s => by
      unfold run; rw [h]; dsimp only; rw [ite_eq_right hw]
    exact ⟨.of (this []), fun s => by rw [ways_eq (this s), ite_eq_right hw]⟩

theorem ways_cls {pc i : Nat} {rs : List (Nat × Nat)} (h : P[pc]? = some (.cls rs))
    (hh : hit points rs i = true → Halts P points (pc + 1) (i + 1)) : Halts P points pc i ∧
      ∀ s, ways P points pc i s =
        if hit points rs i then ways P points (pc + 1) (i + 1) s else [] := by
  by_cases hw : hit points rs i = true
  · have key : ∀ s, ∃ n x, run P points n pc i s = some x ∧
        ways P points (pc + 1) (i + 1) s = x := fun s => by
      obtain ⟨n, x, h1⟩ := (hh hw).run s
      exact ⟨n + 1, x, by unfold run; rw [h]; dsimp only; rw [ite_eq_left hw]; exact h1, ways_eq h1⟩
    exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
      obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2, ite_eq_left hw]⟩
  · have : ∀ s, run P points 1 pc i s = some [] := fun s => by
      unfold run; rw [h]; dsimp only; rw [ite_eq_right hw]
    exact ⟨.of (this []), fun s => by rw [ways_eq (this s), ite_eq_right hw]⟩

end

end Stilt.Library.Regex
