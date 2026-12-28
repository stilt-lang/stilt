import Stilt.Builds.Around

/-!
# Runs that end alike

What a run of code gives its parts, and what fused loops do in the code around them, from states
that may differ at variables that they don't read.
-/

namespace Stilt

namespace Builds

variable {prog : Prog}

/-- A run of `c` with `n` turns for each loop. -/
abbrev runV (prog : Prog) (n : Nat) (c : Code) (v : VState) : Out VState :=
  ByValue.machine.run prog n c v

theorem runV_seq (n : Nat) (a b : Code) (v : VState) :
    runV prog n (a ;; b) v = (runV prog n a v).andThen (runV prog n b) := by
  unfold runV; rw [run_exec]; rfl

theorem runV_block (n : Nat) (k : Label) (c : Code) (v : VState) :
    runV prog n (.block k c) v = (runV prog n c v).leaving k := by
  unfold runV; rw [run_exec]; rfl

theorem runV_loop (n : Nat) (c : Code) (v : VState) :
    runV prog n (.loop c) v = iter (runV prog n c) n v := by
  unfold runV; rw [run_exec]; rfl

theorem runV_ite (n : Nat) (c : Atom) (a b : Code) (v : VState) : runV prog n (.ite c a b) v =
    if ByValue.test c v then runV prog n a v else runV prog n b v := by
  unfold runV; rw [run_exec]; rfl

theorem runV_stmt (n : Nat) (st : Stmt) (v : VState) :
    runV prog n (.stmt st) v = settle v (ByValue.step st v) := by
  unfold runV; rw [run_exec]; rfl

theorem runV_more {n m : Nat} (hm : n ≤ m) (c : Code) : Longer (runV prog n c) (runV prog m c) :=
  run_longer ByValue.machine prog hm c

/-! ## What a run that meets no fault gives its parts -/

theorem Sound.left {a b : Code} {v : VState} (h : Sound prog (a ;; b) v) : Sound prog a v :=
  fun n hn => h n (by
    change (runV prog n (a ;; b) v).how = _
    have hn : (runV prog n a v).how = .fault := hn
    rw [runV_seq, Out.andThen_stop (by rw [hn]; simp), hn])

theorem Sound.right {a b : Code} {v : VState} (h : Sound prog (a ;; b) v) {n : Nat}
    (hn : (runV prog n a v).how = .next) : Sound prog b (runV prog n a v).state := by
  intro m hm
  refine h (max n m) ?_
  change (runV prog (max n m) (a ;; b) v).how = _
  have hm : (runV prog m b (runV prog n a v).state).how = .fault := hm
  have h₁ := runV_more (prog := prog) (Nat.le_max_left n m) a v (by rw [hn]; simp)
  have h₂ := runV_more (prog := prog) (Nat.le_max_right n m) b _ (by rw [hm]; simp)
  rw [runV_seq, h₁, Out.andThen_next hn, h₂, hm]

theorem Sound.block {k : Label} {c : Code} {v : VState} (h : Sound prog (.block k c) v) :
    Sound prog c v := fun n hn => h n (by
  change (runV prog n (.block k c) v).how = _
  have hn : (runV prog n c v).how = .fault := hn
  rw [runV_block]; unfold Out.leaving; rw [hn]; exact hn)

theorem Sound.ite {c : Atom} {a b : Code} {v : VState} (h : Sound prog (.ite c a b) v) :
    if ByValue.test c v then Sound prog a v else Sound prog b v := by
  split <;> intro n hn <;> refine h n ?_ <;> change (runV prog n (.ite c a b) v).how = _ <;>
    rw [runV_ite] <;> simp_all [runV]

theorem Sound.turn {c : Code} {v : VState} (h : Sound prog (.loop c) v) : Sound prog c v := by
  intro n hn
  have hn : (runV prog n c v).how = .fault := hn
  refine h (n + 1) ?_
  change (runV prog (n + 1) (.loop c) v).how = _
  have := runV_more (prog := prog) (Nat.le_succ n) c v (by rw [hn]; simp)
  rw [runV_loop, iter, this, Out.andThen_stop (by rw [hn]; simp), hn]

/-- A loop whose first turn reached its end runs on from there. -/
theorem runV_loop_next {c : Code} {v : VState} {n m : Nat} (hn : (runV prog n c v).how = .next)
    (hm : (runV prog m (.loop c) (runV prog n c v).state).how ≠ .more) :
    runV prog (max n m + 1) (.loop c) v = runV prog m (.loop c) (runV prog n c v).state := by
  have h₁ := runV_more (prog := prog) (show n ≤ max n m + 1 by omega) c v (by rw [hn]; simp)
  rw [runV_loop, iter, h₁, Out.andThen_next hn]
  rw [runV_loop] at hm ⊢
  exact (runV_more (prog := prog) (show m ≤ max n m + 1 by omega) c).iter
    (Nat.le_max_right n m) _ hm

theorem Sound.again {c : Code} {v : VState} (h : Sound prog (.loop c) v) {n : Nat}
    (hn : (runV prog n c v).how = .next) : Sound prog (.loop c) (runV prog n c v).state := by
  intro m hm
  have hm : (runV prog m (.loop c) (runV prog n c v).state).how = .fault := hm
  refine h (max n m + 1) ?_
  change (runV prog _ (.loop c) v).how = _
  rw [runV_loop_next hn (by rw [hm]; simp), hm]

/-! ## Runs that end alike -/

theorem EndsAlike.leaving {D' : List Var} {L : Label → List Var} {O F : Out VState} {k : Label}
    (h : EndsAlike D' (fun j => if j = k then D' else L j) O F) :
    EndsAlike D' L (O.leaving k) (F.leaving k) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨leaving_how k h₁, by rw [leaving_state, leaving_state]; exact h₂, ?_⟩
  obtain ⟨how, st⟩ := O
  simp only at h₁ h₃ ⊢
  unfold Out.leaving
  rw [h₁]
  cases how with
  | leave j =>
    by_cases hj : j = k
    · simp only [hj, ite_true] at h₃ ⊢; exact h₃
    · simp only [hj, ite_false] at h₃ ⊢; exact h₃
  | next => exact h₃
  | _ => trivial

theorem EndsAlike.andThen {D₁ D' : List Var} {L : Label → List Var} {O F : Out VState}
    {f g : VState → Out VState} (h : EndsAlike D₁ L O F)
    (hg : O.how = .next → Same D₁ O.state F.state → EndsAlike D' L (f O.state) (g F.state)) :
    EndsAlike D' L (O.andThen f) (F.andThen g) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases hn : O.how = .next
  · rw [Out.andThen_next hn, Out.andThen_next (h₁.trans hn)]
    rw [hn] at h₃
    exact hg hn h₃
  · rw [Out.andThen_stop hn, Out.andThen_stop (by rw [h₁]; exact hn)]
    refine ⟨h₁, h₂, ?_⟩
    cases ho : O.how with
    | next => exact absurd ho hn
    | leave k => rw [ho] at h₃; exact h₃
    | _ => trivial

/-- The one loop does the same from states that agree at what it reads. -/
theorem Loops.Legal.after_same {p : Loops} (h : p.Legal) {D : List Var} (hD : ∀ x ∈ p.reads, x ∉ D)
    {v u : VState} (hs : Same D v u) (n : Nat) :
    (p.runAfter n v).how = (p.runAfter n u).how ∧
      Same D (p.runAfter n v).state (p.runAfter n u).state := by
  have huses : ∀ (A : Code), A.Flat → (∀ x ∈ A.reads p.l, x ∉ D) →
      ∀ x ∈ (A.fused p.l fun a => .stmt (.set p.y a) ;; p.turn).uses, x ∉ D := by
    have ht : ∀ x ∈ p.turn.uses, x ∉ D := fun x hx => hD x (by simp [Loops.reads, hx])
    intro A
    induction A with
    | stmt st =>
      intro _ hA x hx
      simp only [Code.fused, Code.reads] at hA hx
      cases hp : st.pushed p.l with
      | none => rw [hp] at hA hx; exact hA x hx
      | some a =>
        rw [hp] at hA hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hA x hx
        · exact ht x hx
    | seq a b iha ihb =>
      intro hf hA x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact iha hf.1 (fun x hx => hA x (List.mem_append_left _ hx)) x hx
      · exact ihb hf.2 (fun x hx => hA x (List.mem_append_right _ hx)) x hx
    | ite c a b iha ihb =>
      intro hf hA x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hA x (List.mem_append_left _ hx)
      rcases List.mem_append.1 hx with hx | hx
      · exact iha hf.1 (fun x hx => hA x (List.mem_append_right _ (List.mem_append_left _ hx))) x hx
      · refine ihb hf.2 (fun x hx => hA x ?_) x hx
        exact List.mem_append_right _ (List.mem_append_right _ hx)
    | block k c ih => exact ih
    | loop c | call => intro hf; exact hf.elim
    | skip | br => intro _ _ x hx; cases hx
  have hiter : ∀ (c : Code), c.Flat → (∀ x ∈ c.uses, x ∉ D) → ∀ (n : Nat) (v u : VState),
      Same D v u → (iter (flat c) n v).how = (iter (flat c) n u).how ∧
        Same D (iter (flat c) n v).state (iter (flat c) n u).state := by
    intro c hc hu n
    induction n with
    | zero => exact fun v u hs => ⟨rfl, hs⟩
    | succ n ih =>
      intro v u hs
      obtain ⟨h₁, h₂⟩ := flat_same hc hu hs
      simp only [iter]
      by_cases hn : (flat c u).how = .next
      · rw [Out.andThen_next hn, Out.andThen_next (h₁.trans hn)]; exact ih _ _ h₂
      · rw [Out.andThen_stop hn, Out.andThen_stop (by rw [h₁]; exact hn)]; exact ⟨h₁, h₂⟩
  obtain ⟨h₁, h₂⟩ := flat_same h.plain.2.1 (fun x hx => hD x (by simp [Loops.reads, hx])) hs
  unfold Loops.runAfter
  by_cases hn : (flat p.setup u).how = .next
  · rw [Out.andThen_next hn, Out.andThen_next (h₁.trans hn)]
    obtain ⟨h₃, h₄⟩ := hiter _ (fused_flat (l := p.l) (y := p.y) h.plain.1 h.turnFlat)
      (huses _ h.plain.1 fun x hx => hD x (by simp [Loops.reads, hx])) n _ _ h₂
    exact ⟨leaving_how _ (leaving_how _ h₃), by simpa only [leaving_state] using h₄⟩
  · rw [Out.andThen_stop hn, Out.andThen_stop (by rw [h₁]; exact hn)]
    exact ⟨h₁, h₂⟩

/-- The two loops and the one end alike from states that agree at what they read. -/
theorem Loops.Legal.alike_from {p : Loops} (h : p.Legal) {D : List Var} {L : Label → List Var}
    (hD : ∀ x ∈ p.reads, x ∉ D) (hL : ∀ k ∈ p.turn.jumps, ∀ x ∈ D ++ p.lost, x ∈ L k)
    {v u : VState} (hs : Same D v u) {n : Nat} (hf : Sound prog p.before v)
    (hm : (runV prog n p.before v).how ≠ .more) (prog' : Prog) :
    EndsAlike (D ++ p.lost) L (runV prog n p.before v) (runV prog' n p.after u) := by
  have ha := (fusion_sound h prog v hf).1 n hm
  obtain ⟨h₁, h₂⟩ := h.after_same hD hs n
  unfold runV at *
  rw [h.run_after] at ha
  rw [h.run_after prog']
  obtain ⟨ha₁, ha₂, ha₃⟩ := ha
  have hst : (ByValue.machine.run prog n p.before v).how = .next ∨
      (∃ k, (ByValue.machine.run prog n p.before v).how = .leave k) →
      Same (D ++ p.lost) (ByValue.machine.run prog n p.before v).state (p.runAfter n u).state :=
    fun ho => ⟨ha₂.symm.trans h₂.1, fun x hx => by
      rw [List.mem_append, not_or] at hx
      rw [← ha₃ ho x fun hl => hx.2 ((p.lost_iff x).2 hl)]
      exact h₂.2 x hx.1⟩
  refine ⟨h₁.symm.trans ha₁, h₂.1.symm.trans ha₂, ?_⟩
  cases ho : (ByValue.machine.run prog n p.before v).how with
  | next => exact hst (.inl ho)
  | leave k =>
    refine (hst (.inr ⟨k, ho⟩)).mono (hL k ?_)
    exact h.leaves n v (by rw [← h.run_before prog]; exact ho)
  | _ => trivial

end Builds

end Stilt
