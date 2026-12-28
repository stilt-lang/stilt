import Stilt.Builds.Machine

/-!
# More turns change nothing

A run that ends with some number of turns gives the same with more, so how a program ends doesn't
depend on the number that the model takes.
-/

namespace Stilt

namespace Builds

variable {σ : Type}

theorem Out.andThen_next {o : Out σ} (h : o.how = .next) (f : σ → Out σ) :
    o.andThen f = f o.state := by simp only [Out.andThen, h]

theorem Out.andThen_stop {o : Out σ} (h : o.how ≠ .next) (f : σ → Out σ) :
    o.andThen f = o := by
  unfold Out.andThen
  split
  · exact absurd (by assumption) h
  · rfl

/-- `g` gives what `f` gives wherever `f` ends. -/
def Longer (f g : σ → Out σ) : Prop := ∀ s, (f s).how ≠ .more → g s = f s

theorem Longer.refl (f : σ → Out σ) : Longer f f := fun _ _ => rfl

theorem Longer.andThen {o o' : Out σ} {f g : σ → Out σ} (ho : o.how ≠ .more → o' = o)
    (hf : Longer f g) (h : (o.andThen f).how ≠ .more) : o'.andThen g = o.andThen f := by
  by_cases hn : o.how = .next
  · have : o' = o := ho (by rw [hn]; simp)
    subst this
    rw [Out.andThen_next hn] at h ⊢
    rw [Out.andThen_next hn]
    exact hf _ h
  · rw [Out.andThen_stop hn] at h ⊢
    rw [ho h, Out.andThen_stop hn]

theorem Longer.iter {f g : σ → Out σ} (h : Longer f g) {n m : Nat} (hm : n ≤ m) :
    Longer (iter f n) (iter g m) := by
  induction n generalizing m with
  | zero => exact fun s hs => absurd rfl hs
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    intro s hs
    exact Longer.andThen (fun ho => h s ho) (ih (by omega)) hs

theorem leaving_more {o : Out σ} {k : Label} : (o.leaving k).how = .more ↔ o.how = .more := by
  unfold Out.leaving
  split
  · rename_i j hj
    split <;> simp [hj]
  · rfl

theorem exec_longer (M : Machine σ) {call call' : Nat → List Var → List Opd → σ → Out σ}
    (hc : ∀ f refs args, Longer (call f refs args) (call' f refs args)) {n m : Nat} (hm : n ≤ m)
    (c : Code) : Longer (M.exec call n c) (M.exec call' m c) := by
  induction c with
  | skip | stmt | br => exact fun _ _ => rfl
  | seq a b iha ihb => exact fun s hs => Longer.andThen (iha s) ihb hs
  | ite c a b iha ihb =>
    intro s hs
    simp only [Machine.exec] at hs ⊢
    cases ht : M.test c s with
    | true => rw [ht] at hs; exact iha s hs
    | false => rw [ht] at hs; exact ihb s hs
  | block k c ih =>
    intro s hs
    simp only [Machine.exec] at hs ⊢
    rw [ih s fun h => hs (leaving_more.2 h)]
  | loop c ih => exact ih.iter hm
  | call f refs args => exact hc f refs args

/-- **A run that ends gives the same with more turns.** -/
theorem run_longer (M : Machine σ) (p : Prog) {n m : Nat} (hm : n ≤ m) (c : Code) :
    Longer (M.run p n c) (M.run p m c) := by
  induction n generalizing m c with
  | zero =>
    cases m with
    | zero => exact .refl _
    | succ m => exact exec_longer M (fun _ _ _ _ h => absurd rfl h) hm c
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine exec_longer M (fun f refs args s hs => ?_) hm c
    simp only [Machine.callWith] at hs ⊢
    split
    · rfl
    · rename_i g hg
      simp only [hg] at hs
      split
      · rfl
      · rename_i caller callee he
        simp only [he] at hs
        have : M.run p m g.body callee = M.run p n g.body callee := by
          refine ih (by omega) g.body callee fun h => ?_
          simp only [h] at hs
          exact hs rfl
        rw [this]

/-- A run ends one way only. -/
theorem run_unique (M : Machine σ) (p : Prog) {n m : Nat} (c : Code) (s : σ)
    (hn : (M.run p n c s).how ≠ .more) (hm : (M.run p m c s).how ≠ .more) :
    M.run p n c s = M.run p m c s :=
  (run_longer M p (Nat.le_max_left n m) c s hn).symm.trans
    (run_longer M p (Nat.le_max_right n m) c s hm)

end Builds

end Stilt
