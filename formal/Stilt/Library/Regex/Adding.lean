import Stilt.Library.Regex.Order

/-!
# What adding a thread to a list leads to

`add_spec`: the first match that a list of threads leads to, after `add`, is the first of those
of the list and of the thread. The marks of the list tell where a thread before leads to a match
whenever the one that `add` drops does.
-/

namespace Stilt.Library.Regex

variable {P : List Op} {L : Nat} {points : List Nat}

variable (P L points) in
/-- The matches that the threads of a list lead to, in order. Each waits at its instruction, where
the repetitions that have matched nothing yet don't matter. -/
noncomputable def values (i : Nat) (ts : List Thread) : List Slots :=
  ts.flatMap fun t => ways P L points t.pc 0 i t.slots

/-- An instruction at which a thread waits. -/
def Waits (P : List Op) (pc : Nat) : Prop := ∃ op, P[pc]? = some op ∧ op.waits = true

variable (P L) in
/-- The mark of an instruction, for a number of repetitions that have matched nothing yet. -/
def markAt (pc d : Nat) : Nat := match P[pc]? with
  | some op => markOf L op pc d
  | none => pc * L + d

/-- States with the same mark have the same ways. -/
theorem markAt_inj {pc pc' d d' : Nat} (hd : d < L) (hd' : d' < L)
    (h : markAt P L pc d = markAt P L pc' d') :
    pc = pc' ∧ ∀ n i s, run P L points n pc d i s = run P L points n pc' d' i s := by
  have key : ∀ pc d, d < L → ∃ x, markAt P L pc d = pc * L + x ∧ x < L ∧ (x = d ∨ Waits P pc) := by
    intro pc d hd
    unfold markAt
    split
    · rename_i op hop
      unfold markOf
      split
      · rename_i hw; exact ⟨0, rfl, by omega, .inr ⟨op, hop, hw⟩⟩
      · exact ⟨d, rfl, hd, .inl rfl⟩
    · exact ⟨d, rfl, hd, .inl rfl⟩
  obtain ⟨x, h1, h2, h3⟩ := key pc d hd
  obtain ⟨x', h1', h2', h3'⟩ := key pc' d' hd'
  rw [h1, h1'] at h
  have hq : ∀ q r : Nat, r < L → (q * L + r) / L = q := fun q r hr => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hp : pc = pc' := by rw [← hq pc x h2, h, hq pc' x' h2']
  subst hp
  refine ⟨rfl, fun n i s => ?_⟩
  rcases h3 with rfl | ⟨op, hop, hw⟩
  · rcases h3' with rfl | ⟨op, hop, hw⟩
    · rw [show x = x' by omega]
    · exact run_waits P L points hop hw hd hd' n i s
  · exact run_waits P L points hop hw hd hd' n i s

theorem head_eq_nil {a b : List Slots} (h : a.head? = b.head?) (hb : b ≠ []) : a ≠ [] := by
  rintro rfl
  exact hb (List.head?_eq_none_iff.1 h.symm)

theorem head_append {a a' : List Slots} (h : a.head? = a'.head?) (b : List Slots) :
    (a ++ b).head? = (a' ++ b).head? := by
  rw [List.head?_append, List.head?_append, h]

/-- What adding the thread `t`, with `d` repetitions that have matched nothing yet, makes of a
list and its marks. -/
structure Added (P : List Op) (L : Nat) (points : List Nat) (i : Nat) (t : Thread) (d : Nat)
    (ts : List Thread) (M : Marks) (ts' : List Thread) (M' : Marks) : Prop where
  first : (values P L points i ts').head? =
    (values P L points i ts ++ ways P L points t.pc d i t.slots).head?
  marked : ∀ v e, e < L → M'[markAt P L v e]? = some (some i) →
    M[markAt P L v e]? = some (some i) ∨
      (Halts P L points v e i ∧ (ways P L points v e i [] ≠ [] → values P L points i ts' ≠ []))
  old : ∀ m j : Nat, M'[m]? = some (some j) → j = i ∨ M[m]? = some (some j)
  length : M'.length = M.length
  left : unmarked i M' ≤ unmarked i M
  threads : ∀ u ∈ ts', u ∈ ts ∨ Halts P L points u.pc 0 i ∧ Waits P u.pc

theorem Added.nonempty {i d : Nat} {t : Thread} {ts ts' : List Thread} {M M' : Marks}
    (h : Added P L points i t d ts M ts' M') (hL : values P L points i ts ≠ []) :
    values P L points i ts' ≠ [] :=
  head_eq_nil h.first (by simp [hL])

theorem getElem_set {M : Marks} {m v i j : Nat} (h : (M.set m (some i))[v]? = some (some j)) :
    m = v ∧ j = i ∨ M[v]? = some (some j) := by
  rw [List.getElem?_set] at h
  split at h
  · split at h
    · cases h; exact .inl ⟨by omega, rfl⟩
    · cases h
  · exact .inr h

/-- The mark that `add` sets is that of its state alone. -/
theorem marked_set {i : Nat} {pc d v e : Nat} {M : Marks} (hd : d < L) (he : e < L)
    (h : (M.set (markAt P L pc d) (some i))[markAt P L v e]? = some (some i)) :
    (∀ s, ways P L points pc d i s = ways P L points v e i s) ∧
        (Halts P L points pc d i → Halts P L points v e i) ∧
        (∀ n s, run P L points n pc d i s = run P L points n v e i s) ∨
      M[markAt P L v e]? = some (some i) := by
  rcases getElem_set h with ⟨h, -⟩ | h
  · have := (markAt_inj (P := P) (points := points) hd he h).2
    exact .inl ⟨fun s => (ways_same this).1, (ways_same (s := []) this).2, fun n s => this n i s⟩
  · exact .inr h

section
variable {i d : Nat} {t : Thread} {ts ts' : List Thread} {M M' : Marks}

/-- An instruction that leads to one other: what adding the other does. -/
theorem Added.one {pc' d' : Nat} {s' : Slots}
    (h : Added P L points i ⟨pc', s'⟩ d' ts (M.set (markAt P L t.pc d) (some i)) ts' M')
    (hd : d < L) (hpc : markAt P L t.pc d < M.length)
    (hm : M[markAt P L t.pc d]? ≠ some (some i)) (hh : Halts P L points t.pc d i)
    (hw : ways P L points t.pc d i t.slots = ways P L points pc' d' i s') :
    Added P L points i t d ts M ts' M' where
  first := by rw [h.first, hw]
  marked v e he hv := by
    rcases h.marked v e he hv with hv | hv
    · rcases marked_set (points := points) hd he hv with ⟨h1, h2, -⟩ | hv
      · refine .inr ⟨h2 hh, fun hne => head_eq_nil h.first ?_⟩
        have : ways P L points pc' d' i s' ≠ [] := fun he =>
          hne (by rw [← h1]; exact ways_nil hh _ _ (hw.trans he))
        simp [this]
      · exact .inl hv
    · exact .inr hv
  old v j hv := by
    rcases h.old v j hv with hv | hv
    · exact .inl hv
    · rcases getElem_set hv with ⟨-, h⟩ | hv
      · exact .inl h
      · exact .inr hv
  length := by rw [h.length, List.length_set]
  left := by have := h.left; have := unmarked_set hpc hm; omega
  threads := h.threads

theorem Added.none (hd : d < L) (hpc : markAt P L t.pc d < M.length)
    (hm : M[markAt P L t.pc d]? ≠ some (some i)) (hh : Halts P L points t.pc d i)
    (hw : ways P L points t.pc d i t.slots = []) :
    Added P L points i t d ts M ts (M.set (markAt P L t.pc d) (some i)) where
  first := by rw [hw, List.append_nil]
  marked v e he hv := by
    rcases marked_set (points := points) hd he hv with ⟨h1, h2, -⟩ | hv
    · exact .inr ⟨h2 hh, fun hne => absurd (by rw [← h1]; exact ways_nil hh _ _ hw) hne⟩
    · exact .inl hv
  old v j hv := by
    rcases getElem_set hv with ⟨-, h⟩ | hv
    · exact .inl h
    · exact .inr hv
  length := List.length_set
  left := by have := unmarked_set hpc hm; omega
  threads _ h := .inl h

theorem Added.push (hd : d < L) (hpc : markAt P L t.pc d < M.length)
    (hm : M[markAt P L t.pc d]? ≠ some (some i)) (hh : Halts P L points t.pc d i)
    (hw : Waits P t.pc) :
    Added P L points i t d ts M (ts ++ [t]) (M.set (markAt P L t.pc d) (some i)) := by
  obtain ⟨op, hop, hwt⟩ := hw
  have same := fun n i s => run_waits P L points hop hwt hd (by omega : 0 < L) n i s
  have hv : values P L points i (ts ++ [t]) =
      values P L points i ts ++ ways P L points t.pc d i t.slots := by
    rw [(ways_same same).1]; simp [values]
  refine ⟨by rw [hv], fun v e he hv' => ?_, fun v j hv => ?_, List.length_set, ?_, fun u h => ?_⟩
  · rcases marked_set (points := points) hd he hv' with ⟨h1, h2, -⟩ | hv'
    · refine .inr ⟨h2 hh, fun hne => ?_⟩
      have : ways P L points t.pc d i t.slots ≠ [] := fun he =>
        hne (by rw [← h1]; exact ways_nil hh _ _ he)
      rw [hv]; simp [this]
    · exact .inl hv'
  · rcases getElem_set hv with ⟨-, h⟩ | hv
    · exact .inl h
    · exact .inr hv
  · have := unmarked_set hpc hm; omega
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · cases List.mem_singleton.1 h
      exact .inr ⟨(ways_same (s := []) same).2 hh, op, hop, hwt⟩

end

/-- `add` leads to what the list and the thread lead to. The list already leads to a match when
an instruction with a mark does, but for those that take more than `n` turns to try, which are
the ones that `add` is in the middle of. -/
theorem add_spec (i : Nat) : ∀ (n m : Nat) (t : Thread) (d : Nat) (ts : List Thread) (M : Marks)
    (x : List Slots), run P L points n t.pc d i t.slots = some x → unmarked i M < m →
    M.length = P.length * L →
    (∀ v e y, e < L → M[markAt P L v e]? = some (some i) → run P L points n v e i [] = some y →
      ways P L points v e i [] ≠ [] → values P L points i ts ≠ []) →
    Added P L points i t d ts M (add P L points i m t d (ts, M)).1
      (add P L points i m t d (ts, M)).2 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro m t d ts M x hx hu hl pre
    by_cases hs : ∃ y, run P L points n t.pc d i t.slots = some y
    · obtain ⟨y, hy⟩ := hs
      exact ih m t d ts M y hy hu hl fun v e y he hv h => pre v e y he hv (run_succ P L points h)
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hd := run_lt P L points hx
    have hh : Halts P L points t.pc d i := .of hx
    have same : (ways P L points t.pc d i t.slots = [] ∨ values P L points i ts ≠ []) →
        Added P L points i t d ts M ts M := fun h => by
      refine ⟨?_, fun v e _ hv => .inl hv, fun v j hv => .inr hv, rfl, Nat.le_refl _,
        fun u h => .inl h⟩
      rcases h with h | h
      · rw [h, List.append_nil]
      · cases hv : values P L points i ts with
        | nil => exact absurd hv h
        | cons a l => rfl
    unfold add
    cases hop : P[t.pc]? with
    | none => exact same (.inl (ways_out hop))
    | some op =>
    have hk : markOf L op t.pc d = markAt P L t.pc d := by unfold markAt; rw [hop]
    dsimp only
    rw [hk]
    have hpl : markAt P L t.pc d < M.length := by
      rw [hl, ← hk]
      have h1 : t.pc < P.length := (List.getElem?_eq_some_iff.1 hop).1
      have h2 : (t.pc + 1) * L ≤ P.length * L := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at h2
      unfold markOf; split <;> omega
    by_cases hc : M.length ≤ markAt P L t.pc d ∨ M[markAt P L t.pc d]? = some (some i)
    · rw [ite_eq_left hc]
      refine same ?_
      by_cases hw : ways P L points t.pc d i t.slots = []
      · exact .inl hw
      · rcases hc with hc | hc
        · omega
        · refine .inr ?_
          have h0 := run_shape P L points (n + 1) t.pc d i t.slots []
          rw [hx] at h0
          cases hy : run P L points (n + 1) t.pc d i [] with
          | none => rw [hy] at h0; cases h0
          | some y => exact pre _ _ _ hd hc hy fun he => hw (ways_nil hh _ _ he)
    rw [ite_eq_right hc]
    obtain ⟨-, hm⟩ := not_or.1 hc
    have hu' := unmarked_set hpl hm
    have hl' : (M.set (markAt P L t.pc d) (some i)).length = P.length * L := by
      rw [List.length_set, hl]
    have pre' : ∀ v e y, e < L → (M.set (markAt P L t.pc d) (some i))[markAt P L v e]? = some (some i) →
        run P L points n v e i [] = some y → ways P L points v e i [] ≠ [] →
          values P L points i ts ≠ [] := by
      intro v e y he hv hy hne
      rcases marked_set (points := points) hd he hv with ⟨-, -, h3⟩ | hv
      · have h0 := run_shape P L points n t.pc d i [] t.slots
        rw [h3, hy] at h0
        cases h : run P L points n t.pc d i t.slots with
        | none => rw [h] at h0; cases h0
        | some z => exact absurd ⟨z, h⟩ hs
      · exact pre v e y he hv (run_succ P L points hy) hne
    unfold run at hx
    rw [ite_eq_right (by omega), hop] at hx
    cases op with
    | jump to =>
      have := ih m ⟨to, t.slots⟩ d ts _ x hx (by omega) hl' pre'
      exact this.one hd hpl hm hh ((ways_jump hop (.of hx)).2 _)
    | split a b =>
      dsimp only at hx ⊢
      split at hx
      · rename_i xa xb ha hb
        have h1 := ih m ⟨a, t.slots⟩ d ts _ xa ha (by omega) hl' pre'
        generalize add P L points i m ⟨a, t.slots⟩ d (ts, M.set (markAt P L t.pc d) (some i)) = st at h1 ⊢
        obtain ⟨L1, M1⟩ := st
        dsimp only at h1
        have h2 := ih m ⟨b, t.slots⟩ d L1 M1 xb hb (by have := h1.left; omega) (by rw [h1.length, hl'])
          (fun v e y he hv hy hne => by
            rcases h1.marked v e he hv with hv | hv
            · exact h1.nonempty (pre' v e y he hv hy hne)
            · exact hv.2 hne)
        have hw := (ways_split hop (.of ha) (.of hb)).2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2.first, hw, ← List.append_assoc]; exact head_append h1.first _
        · intro v e he hv
          rcases h2.marked v e he hv with hv | hv
          · rcases h1.marked v e he hv with hv | hv
            · rcases marked_set (points := points) hd he hv with ⟨h3, h4, -⟩ | hv
              · refine .inr ⟨h4 hh, fun hne => head_eq_nil h2.first fun he => ?_⟩
                obtain ⟨he1, he2⟩ := List.append_eq_nil_iff.1 he
                have he3 := List.head?_eq_none_iff.1 ((congrArg List.head? he1).symm.trans h1.first).symm
                have he4 := (List.append_eq_nil_iff.1 he3).2
                exact hne ((h3 []).symm.trans (ways_nil hh t.slots []
                  ((hw _).trans (List.append_eq_nil_iff.2 ⟨he4, he2⟩))))
              · exact .inl hv
            · exact .inr ⟨hv.1, fun hne => h2.nonempty (hv.2 hne)⟩
          · exact .inr hv
        · intro v j hv
          rcases h2.old v j hv with hv | hv
          · exact .inl hv
          · rcases h1.old v j hv with hv | hv
            · exact .inl hv
            · rcases getElem_set hv with ⟨-, h⟩ | hv
              · exact .inl h
              · exact .inr hv
        · rw [h2.length, h1.length, List.length_set]
        · have := h2.left; have := h1.left; omega
        · intro u hu
          rcases h2.threads u hu with hu | hu
          · exact h1.threads u hu
          · exact .inr hu
      · cases hx
    | save k =>
      have := ih m ⟨t.pc + 1, t.slots.set k (some i)⟩ d ts _ x hx (by omega) hl' pre'
      exact this.one hd hpl hm hh ((ways_save hop (.of hx)).2 _)
    | enter =>
      have := ih m ⟨t.pc + 1, t.slots⟩ (d + 1) ts _ x hx (by omega) hl' pre'
      exact this.one hd hpl hm hh ((ways_enter hop (.of hx)).2 _)
    | leave e =>
      have := ih m ⟨if 0 < d then e else t.pc + 1, t.slots⟩ (d - 1) ts _ x hx (by omega) hl' pre'
      exact this.one hd hpl hm hh ((ways_leave hop hd (.of hx)).2 _)
    | assert w =>
      dsimp only at hx ⊢
      split at hx
      · rename_i hw
        rw [ite_eq_left hw]
        have := ih m ⟨t.pc + 1, t.slots⟩ d ts _ x hx (by omega) hl' pre'
        refine this.one hd hpl hm hh ?_
        rw [(ways_assert hop hd fun _ => .of hx).2, ite_eq_left hw]
      · rename_i hw
        rw [ite_eq_right hw]
        exact .none hd hpl hm hh (by
          rw [(ways_assert hop hd fun h => absurd h hw).2, ite_eq_right hw])
    | cls rs => exact .push hd hpl hm hh ⟨_, hop, rfl⟩
    | done => exact .push hd hpl hm hh ⟨_, hop, rfl⟩

end Stilt.Library.Regex
