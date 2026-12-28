import Stilt.Builds.Once

/-!
# Programs with one test for each loop

`once_sound` proves that a program so changed shows what it means, stops where it did, and never
leaves out a test that would have found a list shared. `counted_means` is the case of a program
that leaves none out.
-/

namespace Stilt

namespace Builds

theorem calls_agree {p p' : Prog} (h : OnceProg p p')
    {run' : Code → HState → Out HState} {run : Code → VState → Out VState}
    (hrun : ∀ {F L c c' G}, Once F L c c' G → ∀ s v ex, Rel [] s v ex → (∀ f ∈ F, f.Holds s v) →
      Agree L G ex s (run' c' s) (run c v)) :
    CallsAgree (Counted.machine.callWith p' run') (ByValue.machine.callWith p run) := by
  intro L F G f refs args s v ex r hF hG
  have hfn := h.fns f
  have hsize := h.size
  simp only [Machine.callWith]
  cases hp : p[f]? with
  | none =>
    have : p'[f]? = none := by
      rw [List.getElem?_eq_none_iff] at hp ⊢; omega
    rw [this]
    exact ⟨rfl, r.world, trivial⟩
  | some g =>
    have hlt : f < p'.length := by
      have := (List.getElem?_eq_some_iff.1 hp).1; omega
    obtain ⟨g', hp'⟩ : ∃ g', p'[f]? = some g' := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨hlists, G', hbody⟩ := hfn g g' hp hp'
    have he := enter_agrees r g' refs args
    have hv : ByValue.enter g' refs args v = ByValue.enter g refs args v := by
      simp only [ByValue.enter, hlists]
    rw [hv] at he
    simp only [hp', Counted.machine, ByValue.machine]
    cases hent : ByValue.enter g refs args v with
    | error e =>
      rw [hent] at he
      rw [he]
      refine ⟨rfl, r.world, ?_⟩
      cases e <;> exact trivial
    | ok cs =>
      obtain ⟨vc, ve⟩ := cs
      rw [hent] at he
      obtain ⟨sc, se, he', hsz, re, o, hheap, hls⟩ := he
      simp only [he']
      have ho := hrun hbody se ve _ re fun f hf => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
        exact hls x (hlists ▸ hx)
      obtain ⟨hh, hw, hm⟩ := ho
      generalize hoh : run' g'.body se = o' at *
      generalize hov : run g.body ve = ov at *
      have done : ∀ G, After G (frame sc.vars vc.vars ++ ex) se o'.state ov.state →
          Agree L _ ex s (settle o'.state (Counted.leave g' refs sc o'.state))
            (settle ov.state (ByValue.leave g refs vc ov.state)) := fun G ⟨r₁, hk₁, _⟩ => by
        obtain ⟨s₂, v₂, hs₂, hv₂, r₂, o₂⟩ := leave_agrees g' refs hsz r₁ (hheap ▸ hk₁)
        have hv₂ : ByValue.leave g refs vc ov.state = .ok v₂ := hv₂
        rw [hs₂, hv₂]
        have ot := o.trans o₂
        refine ⟨rfl, r₂.world, r₂, ot.keeps, fun f hf => ?_⟩
        obtain ⟨hf, hkeep⟩ := hG f hf
        simp only [callKeeps, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hkeep
        obtain ⟨⟨hpv, hx⟩, hc⟩ := hkeep
        have hrefs : ∀ y, y ∉ callDefs refs args → y ∉ refs := fun y h h' =>
          h (List.mem_append_right _ h')
        refine ot.fact (fun y hy => ?_) ?_ (fun hcl => ?_) (hF f hf)
        · simp only [List.mem_append, not_or]; exact ⟨hpv y hy, hrefs y (hpv y hy)⟩
        · simp only [List.mem_append, not_or]; exact ⟨hx, hrefs _ hx⟩
        · have := hc.resolve_left (by rw [hcl]; simp)
          simp only [List.mem_append, not_or]
          exact ⟨⟨hx, this, hrefs _ hx⟩, hrefs _ hx⟩
      rw [hh]
      cases hhow : ov.how with
      | next => rw [hhow] at hm; exact done _ hm
      | leave k => rw [hhow] at hm; exact done _ hm
      | panic => exact ⟨hh, hw, by rw [hhow]; trivial⟩
      | fault => exact ⟨hh, hw, by rw [hhow]; trivial⟩
      | more => exact ⟨hh, hw, by rw [hhow]; trivial⟩

/-- Runs agree for every number of turns. -/
theorem run_agrees {p p' : Prog} (h : OnceProg p p') (n : Nat) : ∀ {F L c c' G},
    Once F L c c' G → ∀ s v ex, Rel [] s v ex → (∀ f ∈ F, f.Holds s v) →
      Agree L G ex s (Counted.machine.run p' n c' s) (ByValue.machine.run p n c v) := by
  induction n with
  | zero =>
    intro F L c c' G hc
    exact exec_agrees (fun _ _ _ _ _ _ s v ex r _ _ => ⟨rfl, r.world, trivial⟩) 0 hc
  | succ n ih =>
    intro F L c c' G hc
    exact exec_agrees (calls_agree h ih) (n + 1) hc

/-- The start of a program over the heap. -/
def HState.start (input : List Int64) : HState := ⟨[], [], ⟨[], input⟩⟩

/-- The start of a program over values. -/
def VState.start (input : List Int64) : VState := ⟨[], ⟨[], input⟩⟩

/-- What a run shows: how it ended, and what it wrote and read. -/
def HState.trace (o : Out HState) : End × World := (o.how, o.state.world)

@[inherit_doc HState.trace]
def VState.trace (o : Out VState) : End × World := (o.how, o.state.world)

/-- **A program with its tests hoisted shows over the heap what it means over values**, for every
input and however long it runs. -/
theorem once_sound {p p' : Prog} {c c' : Code} {G : List Fact} (h : OnceProg p p')
    (hc : Once [] (fun _ => []) c c' G) (n : Nat) (input : List Int64) :
    HState.trace (Counted.machine.run p' n c' (.start input)) =
      VState.trace (ByValue.machine.run p n c (.start input)) := by
  have r : Rel [] (.start input) (.start input) [] :=
    ⟨rfl, ⟨by simp [HState.start, VState.start], by simp [HState.start, Heap.cell?],
      by simp [HState.start, Heap.cell?]⟩, rfl⟩
  obtain ⟨h₁, h₂, _⟩ := run_agrees h n hc _ _ [] r (by simp)
  exact Prod.ext h₁ h₂

/-! ## Code with every test in -/

/-- Whether code leaves no test out. -/
def Code.Tested : Code → Prop
  | .stmt st => st.tested = st
  | .seq a b | .ite _ a b => a.Tested ∧ b.Tested
  | .block _ c | .loop c => c.Tested
  | _ => True

theorem allowed_tested (F : List Fact) {st : Stmt} (h : st.tested = st) :
    st.allowed F = true := by
  rw [← h]; cases st <;> simp [Stmt.tested, Stmt.allowed]

theorem Once.refl {c : Code} (h : c.Tested) : Once [] (fun _ => []) c c [] := by
  induction c with
  | skip => exact .skip
  | stmt st => exact .stmt rfl (allowed_tested [] h) (by simp)
  | seq a b iha ihb => exact .seq (iha h.1) (ihb h.2)
  | ite c a b iha ihb => exact .ite (iha h.1) (ihb h.2)
  | block k c ih =>
    refine .block (cast ?_ (ih h))
    congr 1
    funext j
    split <;> rfl
  | loop c ih => exact .loop (ih h)
  | br k => exact .br (by simp)
  | call f refs args => exact .call (by simp)

theorem OnceProg.refl {p : Prog} (h : ∀ g ∈ p, g.body.Tested) : OnceProg p p where
  size := rfl
  fns i g g' hg hg' := by
    rw [hg] at hg'; cases hg'
    exact ⟨rfl, [], .weaken (by simp) (fun f hf => .inl hf)
      (.refl (h g (List.mem_of_getElem? hg)))⟩

/-- **Each variable holds a value of its own** (values.independent-copies): with a count for each
list and a test before each write, a program over the heap shows what it means over values. -/
theorem counted_means {p : Prog} {c : Code} (hp : ∀ g ∈ p, g.body.Tested) (hc : c.Tested) (n : Nat)
    (input : List Int64) : HState.trace (Counted.machine.run p n c (.start input)) =
      VState.trace (ByValue.machine.run p n c (.start input)) :=
  once_sound (.refl hp) (.refl hc) n input

/-- **One test before a loop may replace those inside it**: what the program shows is the same. -/
theorem once_keeps {p p' : Prog} {c c' : Code} {G : List Fact} (hp : ∀ g ∈ p, g.body.Tested)
    (ht : c.Tested) (h : OnceProg p p') (hc : Once [] (fun _ => []) c c' G) (n : Nat)
    (input : List Int64) : HState.trace (Counted.machine.run p' n c' (.start input)) =
      HState.trace (Counted.machine.run p n c (.start input)) :=
  (once_sound h hc n input).trans (counted_means hp ht n input).symm

end Builds

end Stilt
