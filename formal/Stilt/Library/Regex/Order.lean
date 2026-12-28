import Stilt.Library.Regex.Machine

/-!
# The match that the machine finds

`run` gives every way through a program from an instruction and a position, in the order in
which its forks prefer them, by trying each to its end. Where that ends, `search` finds the
first of them, from the leftmost position that has any (`search_eq`).

The proof gives each thread the matches that it leads to. Dropping a thread whose instruction
the list already has, with as many repetitions that have matched nothing yet, drops no first
match. The thread before it leads to a match whenever the dropped one does.

A way holds that number too, since it decides where the end of a repetition goes. It stays below
`L`, the marks that the machine keeps for each instruction: a way that passes it is no way that
`run` tries to its end.
-/

namespace Stilt.Library.Regex

section
variable (P : List Op) (L : Nat) (points : List Nat)

/-- The slots of each way through the program to its end, in order, or `none` when `n` turns
don't try them all. -/
def run : Nat → Nat → Nat → Nat → Slots → Option (List Slots)
  | 0, _, _, _, _ => none
  | n + 1, pc, d, i, s => if L ≤ d then none else match P[pc]? with
    | some .done => some [s]
    | some (.cls rs) => if hit points rs i then run n (pc + 1) 0 (i + 1) s else some []
    | some (.jump to) => run n to d i s
    | some (.split a b) => match run n a d i s, run n b d i s with
      | some x, some y => some (x ++ y)
      | _, _ => none
    | some (.save k) => run n (pc + 1) d i (s.set k (some i))
    | some (.assert w) => if holds w points i then run n (pc + 1) d i s else some []
    | some .enter => run n (pc + 1) (d + 1) i s
    | some (.leave e) => run n (if 0 < d then e else pc + 1) (d - 1) i s
    | none => some []

theorem run_lt {n pc d i : Nat} {s : Slots} {x : List Slots}
    (h : run P L points n pc d i s = some x) : d < L := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold run at h
    split at h
    · cases h
    · omega

theorem run_succ {n pc d i : Nat} {s : Slots} {x : List Slots}
    (h : run P L points n pc d i s = some x) : run P L points (n + 1) pc d i s = some x := by
  induction n generalizing pc d i s x with
  | zero => cases h
  | succ n ih =>
    have hd := run_lt P L points h
    unfold run at h ⊢
    rw [ite_eq_right (by omega)] at h ⊢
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
      | enter => exact ih h
      | leave e => exact ih h

/-- At an instruction where a thread waits, the repetitions that have matched nothing yet don't
matter, since each has matched something once the thread goes on. -/
theorem run_waits {pc d d' : Nat} {op : Op} (hop : P[pc]? = some op) (hw : op.waits = true)
    (hd : d < L) (hd' : d' < L) (n i : Nat) (s : Slots) :
    run P L points n pc d i s = run P L points n pc d' i s := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold run
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hop]
    cases op with
    | cls rs => rfl
    | done => rfl
    | jump _ | split _ _ | save _ | assert _ | enter | leave _ => cases hw

theorem run_le {n m pc d i : Nat} {s : Slots} {x : List Slots} (hn : n ≤ m)
    (h : run P L points n pc d i s = some x) : run P L points m pc d i s = some x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact run_succ P L points ih

theorem isEmpty_append (a b : List Slots) : (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
  cases a <;> rfl

/-- Whether trying every way ends, and whether there is any, don't depend on the slots. -/
theorem run_shape (n pc d i : Nat) (s s' : Slots) :
    (run P L points n pc d i s).map List.isEmpty = (run P L points n pc d i s').map List.isEmpty := by
  induction n generalizing pc d i s s' with
  | zero => rfl
  | succ n ih =>
    unfold run
    split
    · rfl
    split
    · rfl
    · split
      · exact ih ..
      · rfl
    · exact ih ..
    · rename_i a b _
      have h1 := ih a d i s s'
      have h2 := ih b d i s s'
      cases ha : run P L points n a d i s <;> cases ha' : run P L points n a d i s' <;>
        cases hb : run P L points n b d i s <;> cases hb' : run P L points n b d i s' <;>
        simp_all [isEmpty_append]
    · exact ih ..
    · split
      · exact ih ..
      · rfl
    · exact ih ..
    · exact ih ..
    · rfl

/-- Trying every way from the instruction and the position ends. -/
def Halts (pc d i : Nat) : Prop := ∃ n x, run P L points n pc d i [] = some x

variable {P L points}

theorem Halts.lt {pc d i : Nat} (h : Halts P L points pc d i) : d < L := by
  obtain ⟨n, x, h⟩ := h; exact run_lt P L points h

theorem Halts.of {n pc d i : Nat} {s : Slots} {x : List Slots} (h : run P L points n pc d i s = some x) :
    Halts P L points pc d i := by
  have := run_shape P L points n pc d i s []
  rw [h] at this
  cases h' : run P L points n pc d i [] with
  | none => rw [h'] at this; cases this
  | some y => exact ⟨n, y, h'⟩

theorem Halts.run {pc d i : Nat} (h : Halts P L points pc d i) (s : Slots) :
    ∃ n x, Regex.run P L points n pc d i s = some x := by
  obtain ⟨n, x, h⟩ := h
  have := run_shape P L points n pc d i [] s
  rw [h] at this
  cases h' : Regex.run P L points n pc d i s with
  | none => rw [h'] at this; cases this
  | some y => exact ⟨n, y, h'⟩

open Classical in
variable (P L points) in
/-- Every way from the instruction and the position, in order. -/
noncomputable def ways (pc d i : Nat) (s : Slots) : List Slots :=
  if h : ∃ n x, run P L points n pc d i s = some x then h.choose_spec.choose else []

theorem ways_eq {n pc d i : Nat} {s : Slots} {x : List Slots} (h : run P L points n pc d i s = some x) :
    ways P L points pc d i s = x := by
  have h' : ∃ n x, run P L points n pc d i s = some x := ⟨n, x, h⟩
  unfold ways
  rw [dite_eq_left h']
  have h1 := run_le P L points (Nat.le_max_left h'.choose n) h'.choose_spec.choose_spec
  have h2 := run_le P L points (Nat.le_max_right h'.choose n) h
  exact Option.some.inj (h1.symm.trans h2)

theorem ways_nil {pc d i : Nat} (h : Halts P L points pc d i) (s s' : Slots) :
    ways P L points pc d i s = [] → ways P L points pc d i s' = [] := by
  obtain ⟨n, x, h1⟩ := h.run s
  have := run_shape P L points n pc d i s s'
  rw [h1] at this
  cases h2 : run P L points n pc d i s' with
  | none => rw [h2] at this; cases this
  | some y =>
    rw [h2] at this
    rw [ways_eq h1, ways_eq h2]
    rintro rfl
    simpa using this

theorem ways_same {pc d pc' d' i : Nat} {s : Slots}
    (h : ∀ n i s, run P L points n pc d i s = run P L points n pc' d' i s) :
    ways P L points pc d i s = ways P L points pc' d' i s ∧
      (Halts P L points pc d i → Halts P L points pc' d' i) := by
  constructor
  · by_cases hx : ∃ n x, run P L points n pc d i s = some x
    · obtain ⟨n, x, hx⟩ := hx
      rw [ways_eq hx, ways_eq ((h n i s).symm.trans hx)]
    · unfold ways
      rw [dite_eq_right hx, dite_eq_right]
      rintro ⟨n, x, hx'⟩
      exact hx ⟨n, x, (h n i s).trans hx'⟩
  · rintro ⟨n, x, hx⟩; exact ⟨n, x, by rw [← h]; exact hx⟩

/-! ## The equations of `ways` -/

theorem ways_done {pc d i : Nat} {s : Slots} (hd : d < L) (h : P[pc]? = some .done) :
    ways P L points pc d i s = [s] ∧ Halts P L points pc d i := by
  have : ∀ s, run P L points 1 pc d i s = some [s] := fun s => by
    unfold run; rw [ite_eq_right (by omega), h]
  exact ⟨ways_eq (this s), .of (this s)⟩

theorem ways_out {pc d i : Nat} {s : Slots} (h : P[pc]? = none) :
    ways P L points pc d i s = [] := by
  by_cases hd : d < L
  · exact ways_eq (n := 1) (by unfold run; rw [ite_eq_right (by omega), h])
  · unfold ways
    rw [dite_eq_right]
    rintro ⟨n, x, hx⟩
    exact hd (run_lt P L points hx)

/-- An instruction that leads to one other, with what it does to the slots. -/
theorem ways_step {pc d i pc' d' i' : Nat} {f : Slots → Slots} (hd : d < L)
    (h : ∀ n s, run P L points (n + 1) pc d i s =
      if L ≤ d then none else run P L points n pc' d' i' (f s))
    (hh : Halts P L points pc' d' i') : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s = ways P L points pc' d' i' (f s) := by
  have key : ∀ s, ∃ n x, run P L points n pc d i s = some x ∧
      ways P L points pc' d' i' (f s) = x := fun s => by
    obtain ⟨n, x, h1⟩ := hh.run (f s)
    exact ⟨n + 1, x, by rw [h, ite_eq_right (by omega)]; exact h1, ways_eq h1⟩
  exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
    obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2]⟩

theorem ways_none {pc d i : Nat} (hd : d < L)
    (h : ∀ s, run P L points 1 pc d i s = if L ≤ d then none else some []) :
    Halts P L points pc d i ∧ ∀ s, ways P L points pc d i s = [] := by
  have : ∀ s, run P L points 1 pc d i s = some [] := fun s => by rw [h, ite_eq_right (by omega)]
  exact ⟨.of (this []), fun s => ways_eq (this s)⟩

theorem ways_jump {pc d i to : Nat} (h : P[pc]? = some (.jump to)) (hh : Halts P L points to d i) :
    Halts P L points pc d i ∧ ∀ s, ways P L points pc d i s = ways P L points to d i s :=
  ways_step (f := id) hh.lt (fun n s => by rw [run, h]; rfl) hh

theorem ways_save {pc d i k : Nat} (h : P[pc]? = some (.save k))
    (hh : Halts P L points (pc + 1) d i) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s = ways P L points (pc + 1) d i (s.set k (some i)) :=
  ways_step (f := fun s => s.set k (some i)) hh.lt (fun n s => by rw [run, h]) hh

theorem ways_enter {pc d i : Nat} (h : P[pc]? = some .enter)
    (hh : Halts P L points (pc + 1) (d + 1) i) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s = ways P L points (pc + 1) (d + 1) i s :=
  ways_step (f := id) (by have := hh.lt; omega) (fun n s => by rw [run, h]; rfl) hh

theorem ways_leave {pc d i e : Nat} (h : P[pc]? = some (.leave e)) (hd : d < L)
    (hh : Halts P L points (if 0 < d then e else pc + 1) (d - 1) i) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s = ways P L points (if 0 < d then e else pc + 1) (d - 1) i s :=
  ways_step (f := id) hd (fun n s => by rw [run, h]; rfl) hh

theorem ways_split {pc d i a b : Nat} (h : P[pc]? = some (.split a b)) (ha : Halts P L points a d i)
    (hb : Halts P L points b d i) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s = ways P L points a d i s ++ ways P L points b d i s := by
  have key : ∀ s, ∃ n x, run P L points n pc d i s = some x ∧
      ways P L points a d i s ++ ways P L points b d i s = x := fun s => by
    obtain ⟨n, x, h1⟩ := ha.run s
    obtain ⟨m, y, h2⟩ := hb.run s
    refine ⟨max n m + 1, x ++ y, ?_, by rw [ways_eq h1, ways_eq h2]⟩
    have := ha.lt
    unfold run
    rw [ite_eq_right (by omega), h]
    dsimp only
    rw [run_le P L points (Nat.le_max_left n m) h1, run_le P L points (Nat.le_max_right n m) h2]
  exact ⟨(key []).elim fun _ ⟨_, h, _⟩ => .of h, fun s => by
    obtain ⟨n, x, h1, h2⟩ := key s; rw [ways_eq h1, h2]⟩

theorem ways_assert {pc d i w : Nat} (h : P[pc]? = some (.assert w)) (hd : d < L)
    (hh : holds w points i = true → Halts P L points (pc + 1) d i) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s =
        if holds w points i then ways P L points (pc + 1) d i s else [] := by
  by_cases hw : holds w points i = true
  · have := ways_step (pc := pc) (f := id) hd
      (fun n s => by rw [run, h]; dsimp only; rw [ite_eq_left hw]; rfl) (hh hw)
    exact ⟨this.1, fun s => by rw [ite_eq_left hw]; exact this.2 s⟩
  · have := ways_none (pc := pc) (i := i) hd
      fun s => by rw [run, h]; dsimp only; rw [ite_eq_right hw]
    exact ⟨this.1, fun s => by rw [ite_eq_right hw]; exact this.2 s⟩

theorem ways_cls {pc d i : Nat} {rs : List (Nat × Nat)} (h : P[pc]? = some (.cls rs)) (hd : d < L)
    (hh : hit points rs i = true → Halts P L points (pc + 1) 0 (i + 1)) : Halts P L points pc d i ∧
      ∀ s, ways P L points pc d i s =
        if hit points rs i then ways P L points (pc + 1) 0 (i + 1) s else [] := by
  by_cases hw : hit points rs i = true
  · have := ways_step (pc := pc) (f := id) hd
      (fun n s => by rw [run, h]; dsimp only; rw [ite_eq_left hw]; rfl) (hh hw)
    exact ⟨this.1, fun s => by rw [ite_eq_left hw]; exact this.2 s⟩
  · have := ways_none (pc := pc) (i := i) hd
      fun s => by rw [run, h]; dsimp only; rw [ite_eq_right hw]
    exact ⟨this.1, fun s => by rw [ite_eq_right hw]; exact this.2 s⟩

end

end Stilt.Library.Regex
