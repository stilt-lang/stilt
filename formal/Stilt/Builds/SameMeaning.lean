import Stilt.Builds.Programs

/-!
# A release build means what the program does

`release_alike`: a program whose loops a build runs as one, and whose uniqueness tests it then
hoists, shows over the heap what it means over values (builds.same-meaning, for these two
optimizations): the same end, the same panic and the same output, for every input. It ends only if
the program does (`program_halts`).
-/

namespace Stilt

namespace Builds

variable {N : Nat → Nat} {prog prog' : Prog}

/-- What a call must have in common, the other way round. -/
def CallsHalt (N : Nat → Nat) (prog prog' : Prog) (n : Nat) : Prop :=
  ∀ (D : List Var) f refs args v u, (∀ x ∈ refs, x ∉ D) →
    (∀ a ∈ args, ∀ x ∈ a.touched, x ∉ D) → refs.length ≤ N f → Same D v u →
    Sound prog (.call f refs args) v → (runV prog' n (.call f refs args) u).how ≠ .more →
    ∃ m, (runV prog m (.call f refs args) v).how ≠ .more

/-- **Code whose loops a build runs as one ends only if it did.** -/
theorem code_halts (hp : FusesProg N prog prog') {n : Nat} (hcall : CallsHalt N prog prog' n)
    {D : List Var} {L : Label → List Var} {c c' : Code} {D' : List Var}
    (h : Fuses N D L c c' D') : ∀ v u, Same D v u → Sound prog c v →
      (runV prog' n c' u).how ≠ .more → ∃ m, (runV prog m c v).how ≠ .more := by
  -- A part that ends in both programs ends alike, however many turns each took.
  have alike : ∀ {D L c c' D'}, Fuses N D L c c' D' → ∀ v u, Same D v u → Sound prog c v →
      (runV prog' n c' u).how ≠ .more → ∀ m, (runV prog m c v).how ≠ .more →
      EndsAlike D' L (runV prog m c v) (runV prog' n c' u) := by
    intro D L c c' D' h v u hs hf hn m hm
    have := code_alike (calls_alike hp m) h v u hs hf hm
    rwa [show runV prog' m c' u = runV prog' n c' u from
      run_unique _ _ _ _ (by change (runV prog' m c' u).how ≠ _; rw [this.1]; exact hm) hn] at this
  induction h with
  | @loops D L p h hD hL =>
    intro v u hs hf hn
    refine (fusion_sound h prog v hf).2 n ?_
    have := (h.after_same hD hs n).1
    unfold runV at hn
    rw [h.run_after] at hn ⊢
    rw [this]; exact hn
  | skip => exact fun v u _ _ _ => ⟨0, by unfold runV; rw [run_exec]; simp [Machine.exec]⟩
  | br => exact fun v u _ _ _ => ⟨0, by unfold runV; rw [run_exec]; simp [Machine.exec]⟩
  | @stmt D L D' st =>
    intro v u _ _ _
    refine ⟨0, ?_⟩
    rw [runV_stmt]
    cases ByValue.step st v with
    | ok => simp [settle]
    | error e => cases e <;> simp [settle, Stop.toEnd]
  | @seq D L D₁ D' a a' b b' ha hb iha ihb =>
    intro v u hs hf hn
    rw [runV_seq] at hn
    have hna : (runV prog' n a' u).how ≠ .more := fun h => hn (by
      rw [Out.andThen_stop (by rw [h]; simp)]; exact h)
    obtain ⟨m, hm⟩ := iha v u hs hf.left hna
    have hal := alike ha v u hs hf.left hna m hm
    by_cases hx : (runV prog m a v).how = .next
    · obtain ⟨h₁, _, h₃⟩ := hal
      rw [hx] at h₃
      rw [Out.andThen_next (h₁.trans hx)] at hn
      obtain ⟨m', hm'⟩ := ihb _ _ h₃ (hf.right hx) hn
      refine ⟨max m m', ?_⟩
      rw [runV_seq, runV_more (Nat.le_max_left m m') a v hm, Out.andThen_next hx,
        runV_more (Nat.le_max_right m m') b _ hm']
      exact hm'
    · exact ⟨m, by rw [runV_seq, Out.andThen_stop hx]; exact hm⟩
  | @ite D L D' c a a' b b' hc _ _ iha ihb =>
    intro v u hs hf hn
    have ht : ByValue.test c v = ByValue.test c u := by
      unfold ByValue.test; rw [hs.eval hc]
    have hf := hf.ite
    rw [runV_ite, ← ht] at hn
    cases h : ByValue.test c v with
    | true =>
      simp only [h, ite_true] at hf hn
      obtain ⟨m, hm⟩ := iha v u hs hf hn
      exact ⟨m, by rw [runV_ite, h]; exact hm⟩
    | false =>
      simp only [h] at hf hn
      obtain ⟨m, hm⟩ := ihb v u hs hf hn
      exact ⟨m, by rw [runV_ite, h]; exact hm⟩
  | block _ ih =>
    intro v u hs hf hn
    rw [runV_block] at hn
    obtain ⟨m, hm⟩ := ih v u hs hf.block fun h => hn (leaving_more.2 h)
    exact ⟨m, by rw [runV_block]; exact fun h => hm (leaving_more.1 h)⟩
  | @loop D L D' c c' hc ih =>
    intro v u hs hf hn
    rw [runV_loop] at hn
    have : ∀ k v u, Same D v u → Sound prog (.loop c) v →
        (iter (runV prog' n c') k u).how ≠ .more → ∃ m, (runV prog m (.loop c) v).how ≠ .more := by
      intro k
      induction k with
      | zero => exact fun v u _ _ hn => absurd rfl hn
      | succ k ihk =>
        intro v u hs hf hn
        simp only [iter] at hn
        have hna : (runV prog' n c' u).how ≠ .more := fun h => hn (by
          rw [Out.andThen_stop (by rw [h]; simp)]; exact h)
        obtain ⟨m, hm⟩ := ih v u hs hf.turn hna
        have hal := alike hc v u hs hf.turn hna m hm
        by_cases hx : (runV prog m c v).how = .next
        · obtain ⟨h₁, _, h₃⟩ := hal
          rw [hx] at h₃
          rw [Out.andThen_next (h₁.trans hx)] at hn
          obtain ⟨m', hm'⟩ := ihk _ _ h₃ (hf.again hx) hn
          exact ⟨_, by rw [runV_loop_next hx hm']; exact hm'⟩
        · refine ⟨m + 1, ?_⟩
          rw [runV_loop, iter, runV_more (Nat.le_succ m) c v hm, Out.andThen_stop hx]
          exact hm
    exact this n v u hs hf hn
  | call hr ha hl => exact fun v u hs hf hn => hcall _ _ _ _ v u hr ha hl hs hf hn
  | weaken hD _ _ ih => exact fun v u hs hf hn => ih v u (hs.mono hD) hf hn

theorem calls_halt (hp : FusesProg N prog prog') : ∀ n, CallsHalt N prog prog' n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ hn => absurd rfl hn
  | succ n ih =>
    intro D f refs args v u hr ha _ hs hf hn
    rw [runV_call] at hn
    unfold Machine.callWith at hn
    cases hg : prog[f]? with
    | none =>
      refine ⟨1, ?_⟩
      rw [runV_call]
      simp only [Machine.callWith, hg]
      simp
    | some g =>
      have hlt : f < prog'.length := by
        have := (List.getElem?_eq_some_iff.1 hg).1
        have := hp.size
        omega
      obtain ⟨g', hg'⟩ : ∃ g', prog'[f]? = some g' := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨hlists, Db, hbody, _⟩ := hp.fns f g g' hg hg'
      have he := enter_same hs hlists hr ha
      simp only [hg'] at hn
      cases hent : ByValue.enter g refs args v with
      | error e =>
        have h₁ : ByValue.machine.enter g refs args v = .error e := hent
        refine ⟨1, ?_⟩
        rw [runV_call]
        simp only [Machine.callWith, hg, h₁]
        cases e <;> simp [Stop.toEnd]
      | ok ce =>
        obtain ⟨c, e⟩ := ce
        rw [hent] at he
        obtain ⟨c', he', _⟩ := he
        have h₁ : ByValue.machine.enter g refs args v = .ok (c, e) := hent
        have h₂ : ByValue.machine.enter g' refs args u = .ok (c', e) := he'
        simp only [h₂] at hn
        obtain ⟨m, hm⟩ := code_halts hp ih hbody e e (.refl _ e) (hf.body hg hent) fun h => by
          simp only [h] at hn; exact hn rfl
        refine ⟨m + 1, ?_⟩
        rw [runV_call]
        simp only [Machine.callWith, hg, h₁]
        split
        · simp [settle, ByValue.machine, ByValue.leave]
        · simp [settle, ByValue.machine, ByValue.leave]
        · exact hm

/-! ## Whole programs -/

/-- **A program with fused loops ends where it did, having shown the same** (builds.fusion). -/
theorem program_alike (hp : FusesProg N prog prog') {main main' : Code} {D' : List Var}
    (h : Fuses N [] (fun _ => D') main main' D') (input : List Int64)
    (hf : Sound prog main (.start input)) (n : Nat)
    (hm : (ByValue.machine.run prog n main (.start input)).how ≠ .more) :
    VState.trace (ByValue.machine.run prog' n main' (.start input)) =
      VState.trace (ByValue.machine.run prog n main (.start input)) := by
  obtain ⟨h₁, h₂, _⟩ := code_alike (calls_alike hp n) h _ _ (.refl _ _) hf hm
  exact Prod.ext h₁ h₂

/-- **It ends only if the program did.** -/
theorem program_halts (hp : FusesProg N prog prog') {main main' : Code} {D' : List Var}
    (h : Fuses N [] (fun _ => D') main main' D') (input : List Int64)
    (hf : Sound prog main (.start input)) (n : Nat)
    (hn : (ByValue.machine.run prog' n main' (.start input)).how ≠ .more) :
    ∃ m, (ByValue.machine.run prog m main (.start input)).how ≠ .more :=
  code_halts hp (calls_halt hp n) h _ _ (.refl _ _) hf hn

/-- **Loops run as one, then uniqueness tests hoisted**: over the heap, the build ends as the
program does over values, having shown the same (builds.same-meaning).

Missing from builds.same-meaning: every other optimization, threads, what a program that never ends
prints, and calls in tail position. -/
theorem release_alike {prog'' : Prog} (hp : FusesProg N prog prog') (hq : OnceProg prog' prog'')
    {main main' main'' : Code} {D' : List Var} {G : List Fact}
    (h : Fuses N [] (fun _ => D') main main' D') (ho : Once [] (fun _ => []) main' main'' G)
    (input : List Int64) (hf : Sound prog main (.start input)) (n : Nat)
    (hm : (ByValue.machine.run prog n main (.start input)).how ≠ .more) :
    HState.trace (Counted.machine.run prog'' n main'' (.start input)) =
      VState.trace (ByValue.machine.run prog n main (.start input)) :=
  (once_sound hq ho n input).trans (program_alike hp h input hf n hm)

end Builds

end Stilt
