import Stilt.Builds.Alike
import Stilt.Builds.OncePrograms

/-!
# Programs with fused loops

`program_alike` and `program_halts`: a program whose loops a build runs as one, anywhere in its
functions, ends where it did, with the same panic and output, and ends only if it did
(builds.fusion, builds.same-meaning).
-/

namespace Stilt

namespace Builds

variable {N : Nat → Nat} {prog prog' : Prog}

/-! ## Calls -/

theorem operands_same {D : List Var} {v u : VState} (h : Same D v u) {as : List Opd}
    (ha : ∀ a ∈ as, ∀ x ∈ a.touched, x ∉ D) :
    (ByValue.operands v as).1 = (ByValue.operands u as).1 ∧
      Same D (ByValue.operands v as).2 (ByValue.operands u as).2 := by
  induction as generalizing v u with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih =>
    obtain ⟨h₁, h₂⟩ := h.operand (ha a (by simp))
    obtain ⟨h₃, h₄⟩ := ih h₂ fun b hb => ha b (List.mem_cons_of_mem _ hb)
    exact ⟨by simp only [ByValue.operands, h₁, h₃], h₄⟩

/-- A call starts its callee alike. -/
theorem enter_same {D : List Var} {v u : VState} (h : Same D v u) {g g' : Fn}
    (hg : g'.lists = g.lists) {refs : List Var} {args : List Opd} (hr : ∀ x ∈ refs, x ∉ D)
    (ha : ∀ a ∈ args, ∀ x ∈ a.touched, x ∉ D) :
    match ByValue.enter g refs args v with
    | .ok (c, e) => ∃ c', ByValue.enter g' refs args u = .ok (c', e) ∧ Same D c c'
    | .error e => ByValue.enter g' refs args u = .error e := by
  obtain ⟨h₁, h₂⟩ := operands_same h ha
  obtain ⟨h₃, h₄⟩ := operands_same h₂ (as := refs.map .take) fun a hm x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain rfl := List.mem_singleton.1 hx
    exact hr _ hy
  simp only [ByValue.enter, h₁, h₃, hg, h.1]
  split
  · split at * <;> simp_all
  · split at * <;> simp_all

theorem putAll_same {D : List Var} (xs : List Var) (vs : List Val) {v u : VState}
    (h : Same D v u) : Same D (ByValue.putAll v xs vs) (ByValue.putAll u xs vs) := by
  induction xs generalizing v u vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => exact h
    | cons a vs => exact ih vs (h.set x a)

/-- What a call of the original program and of the one with fused loops must have in common. -/
def CallsAlike (N : Nat → Nat) (prog prog' : Prog) (n : Nat) : Prop :=
  ∀ (D : List Var) (L : Label → List Var) f refs args v u, (∀ x ∈ refs, x ∉ D) →
    (∀ a ∈ args, ∀ x ∈ a.touched, x ∉ D) → refs.length ≤ N f → Same D v u →
    Sound prog (.call f refs args) v → (runV prog n (.call f refs args) v).how ≠ .more →
    EndsAlike D L (runV prog n (.call f refs args) v) (runV prog' n (.call f refs args) u)

/-- **Code whose loops a build runs as one ends alike.** -/
theorem code_alike {n : Nat} (hcall : CallsAlike N prog prog' n) {D : List Var}
    {L : Label → List Var} {c c' : Code} {D' : List Var} (h : Fuses N D L c c' D') :
    ∀ v u, Same D v u → Sound prog c v → (runV prog n c v).how ≠ .more →
      EndsAlike D' L (runV prog n c v) (runV prog' n c' u) := by
  induction h with
  | loops h hD hL => exact fun v u hs hf hm => h.alike_from hD hL hs hf hm prog'
  | skip =>
    intro v u hs _ _
    unfold runV
    rw [run_exec, run_exec]
    exact ⟨rfl, hs.1.symm, hs⟩
  | br hk =>
    intro v u hs _ _
    unfold runV
    rw [run_exec, run_exec]
    exact ⟨rfl, hs.1.symm, hs.mono hk⟩
  | @stmt D L D' st hu hd =>
    intro v u hs _ _
    have := step_same_defs hs st hu hd
    rw [runV_stmt, runV_stmt]
    revert this
    cases ByValue.step st v <;> cases ByValue.step st u <;> intro this
    · cases this
      refine ⟨rfl, hs.1.symm, ?_⟩
      rename_i e
      cases e <;> trivial
    · exact this.elim
    · exact this.elim
    · exact ⟨rfl, this.1.symm, this⟩
  | @seq D L D₁ D' a a' b b' _ _ iha ihb =>
    intro v u hs hf hm
    rw [runV_seq] at hm
    rw [runV_seq, runV_seq]
    refine (iha v u hs hf.left fun h => hm (by
      rw [Out.andThen_stop (by rw [h]; simp)]; exact h)).andThen fun hn hs' => ?_
    rw [Out.andThen_next hn] at hm
    exact ihb _ _ hs' (hf.right hn) hm
  | @ite D L D' c a a' b b' hc _ _ iha ihb =>
    intro v u hs hf hm
    have ht : ByValue.test c v = ByValue.test c u := by
      unfold ByValue.test; rw [hs.eval hc]
    have hf := hf.ite
    rw [runV_ite] at hm
    rw [runV_ite, runV_ite, ← ht]
    cases h : ByValue.test c v with
    | true => simp only [h, ite_true] at hf hm ⊢; exact iha v u hs hf hm
    | false => simp only [h] at hf hm ⊢; exact ihb v u hs hf hm
  | block _ ih =>
    intro v u hs hf hm
    rw [runV_block] at hm
    rw [runV_block, runV_block]
    exact (ih v u hs hf.block fun h => hm (leaving_more.2 h)).leaving
  | @loop D L D' c c' _ ih =>
    intro v u hs hf hm
    rw [runV_loop] at hm
    rw [runV_loop, runV_loop]
    revert hm
    generalize hk : n = k
    have : ∀ k v u, Same D v u → Sound prog (.loop c) v →
        (iter (runV prog n c) k v).how ≠ .more →
        EndsAlike D' L (iter (runV prog n c) k v) (iter (runV prog' n c') k u) := by
      intro k
      induction k with
      | zero => exact fun v u _ _ hm => absurd rfl hm
      | succ k ihk =>
        intro v u hs hf hm
        simp only [iter] at hm ⊢
        refine (ih v u hs hf.turn fun h => hm (by
          rw [Out.andThen_stop (by rw [h]; simp)]; exact h)).andThen fun hn hs' => ?_
        rw [Out.andThen_next hn] at hm
        exact ihk _ _ hs' (hf.again hn) hm
    subst hk
    exact this n v u hs hf
  | call hr ha hn => exact fun v u hs hf hm => hcall _ _ _ _ _ v u hr ha hn hs hf hm
  | weaken hD hD' _ ih =>
    intro v u hs hf hm
    obtain ⟨h₁, h₂, h₃⟩ := ih v u (hs.mono hD) hf hm
    refine ⟨h₁, h₂, ?_⟩
    generalize (runV prog n _ v).how = how at h₃ ⊢
    cases how with
    | next => exact h₃.mono hD'
    | _ => exact h₃

theorem runV_call (n f : Nat) (refs : List Var) (args : List Opd) (v : VState) :
    runV prog (n + 1) (.call f refs args) v =
      ByValue.machine.callWith prog (runV prog n) f refs args v := rfl

/-- The body of a callee, which a call runs from the frame that it makes. -/
theorem Sound.body {f : Nat} {refs : List Var} {args : List Opd} {v c e : VState} {g : Fn}
    (h : Sound prog (.call f refs args) v) (hg : prog[f]? = some g)
    (he : ByValue.enter g refs args v = .ok (c, e)) : Sound prog g.body e := by
  intro n hn
  refine h (n + 1) ?_
  change (runV prog (n + 1) _ v).how = _
  have hn : (runV prog n g.body e).how = .fault := hn
  have he : ByValue.machine.enter g refs args v = .ok (c, e) := he
  rw [runV_call]
  simp only [Machine.callWith, hg, he, hn]

theorem calls_alike (hp : FusesProg N prog prog') : ∀ n, CallsAlike N prog prog' n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ hm => absurd rfl hm
  | succ n ih =>
    intro D L f refs args v u hr ha hn hs hf hm
    rw [runV_call] at hm
    rw [runV_call, runV_call]
    unfold Machine.callWith at hm ⊢
    cases hg : prog[f]? with
    | none =>
      have : prog'[f]? = none := by
        have := hp.size
        rw [List.getElem?_eq_none_iff] at hg ⊢; omega
      simp only [this]
      exact ⟨rfl, hs.1.symm, trivial⟩
    | some g =>
      have hlt : f < prog'.length := by
        have := (List.getElem?_eq_some_iff.1 hg).1
        have := hp.size
        omega
      obtain ⟨g', hg'⟩ : ∃ g', prog'[f]? = some g' := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨hlists, Db, hbody, hDb⟩ := hp.fns f g g' hg hg'
      have he := enter_same hs hlists hr ha
      simp only [hg] at hm
      simp only [hg']
      cases hent : ByValue.enter g refs args v with
      | error e =>
        rw [hent] at he
        have h₁ : ByValue.machine.enter g refs args v = .error e := hent
        have h₂ : ByValue.machine.enter g' refs args u = .error e := he
        simp only [h₁, h₂]
        refine ⟨rfl, hs.1.symm, ?_⟩
        cases e <;> trivial
      | ok ce =>
        obtain ⟨c, e⟩ := ce
        rw [hent] at he
        obtain ⟨c', he', hc⟩ := he
        have h₁ : ByValue.machine.enter g refs args v = .ok (c, e) := hent
        have h₂ : ByValue.machine.enter g' refs args u = .ok (c', e) := he'
        simp only [h₁] at hm
        simp only [h₁, h₂]
        have hb := code_alike ih hbody e e (.refl _ e) (hf.body hg hent) fun h => by
          simp only [h] at hm; exact hm rfl
        obtain ⟨hh, hw, hst⟩ := hb
        generalize runV prog n g.body e = O at *
        generalize runV prog' n g'.body e = F at *
        have done : Same Db O.state F.state →
            EndsAlike D L (settle O.state (ByValue.machine.leave g refs c O.state))
              (settle F.state (ByValue.machine.leave g' refs c' F.state)) := fun h => by
          have hfirst : firsts O.state.vars refs.length = firsts F.state.vars refs.length :=
            List.map_congr_left fun x hx => h.2 x fun hm => by
              have := List.mem_range.1 hx
              have := hDb x hm
              omega
          have hcs : Same D { c with world := O.state.world } { c' with world := F.state.world } :=
            ⟨h.1, hc.2⟩
          have := putAll_same refs (firsts O.state.vars refs.length) hcs
          refine ⟨rfl, ?_, ?_⟩
          · change (ByValue.putAll { c' with world := F.state.world } refs
              (firsts F.state.vars refs.length)).world = _
            rw [← hfirst]; exact this.1.symm
          · change Same D _ (ByValue.putAll { c' with world := F.state.world } refs
              (firsts F.state.vars refs.length))
            rw [← hfirst]; exact this
        rw [hh]
        cases ho : O.how with
        | next => rw [ho] at hst; exact done hst
        | leave k => rw [ho] at hst; exact done hst
        | panic => exact ⟨hh, hw, by rw [ho]; trivial⟩
        | fault => exact ⟨hh, hw, by rw [ho]; trivial⟩
        | more => exact ⟨hh, hw, by rw [ho]; trivial⟩

end Builds

end Stilt
