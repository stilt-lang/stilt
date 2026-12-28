import Stilt.Recovery.Infinite

/-!
# The growth test is exact

A declaration **grows** when one of its parameters is on a cycle with a growing edge, in the graph
of tests.growth-test. `finite_iff_none_grows` proves the test: a type holds finitely many types
exactly when it holds none of a declaration that grows. One half is `finite_of_no_growing_cycle`,
on the declarations with those that grow left without fields (`still`), and the other is
`infinite_of_growth`, since what a field holds as it is written it holds at every argument
(`holds_of_within`).

An argument that a declaration takes for a parameter it holds nothing of gives no edge out of what
stands in it. So `phantom_accepted`: with `type Ph<T> = | U` and
`type D<T> = | S | M(Ph<D<List<T>>>)`, `D<i64>` holds two types, itself and `Ph<D<List<i64>>>`,
and `D` doesn't grow.
-/

namespace Stilt.Recovery.Growth

/-! ## What a field holds as it is written, it holds at every argument -/

theorem holds_of_within {H : Heads} {σ τ : GTy} (h : Within H σ τ) :
    ∀ args, Holds H (τ.subst args) (σ.subst args) := by
  induction h with
  | self => exact fun _ => .self
  | arg hn ha _ ih => exact fun args => .trans (.part .self (.arg hn (substAll_mem ha))) (ih args)
  | @given σ h fs f j as a hfs hf _ ha _ ihj ih =>
    intro args
    have hp : Holds H ((GTy.app h as).subst args) (f.subst (substAll args as)) :=
      .part .self (.field hfs hf)
    have hj := ihj (substAll args as)
    rw [show (GTy.param j).subst (substAll args as) = a.subst args by
      simp [GTy.subst, substAll_getElem?, ha]] at hj
    exact (hp.trans hj).trans (ih args)

theorem heldEdge_of_edge {H : Heads} (hH : H.Fine) {g : Bool} {u v : Node} (h : Edge H g u v) :
    HeldEdge H g u v := by
  have key : ∀ {d e i j : Nat} {fs as : List GTy} {f a : GTy}, d < H.count → H.fields d = some fs →
      f ∈ fs → Within H (.app e as) f → as[j]? = some a → Occurs (.param i) a →
      i < H.arity d ∧ as.length = H.arity e ∧
        ∀ args, Holds H (.app d args) (.app e (substAll args as)) := by
    intro d e i j fs as f a hd hfs hf hw ha ho
    have hfine := fine_occurs hw.occurs (hH d hd fs hfs f hf)
    refine ⟨?_, by cases hfine with | app _ hl _ => exact hl, fun args => ?_⟩
    · have := fine_occurs ho (fine_occurs (.arg (List.mem_of_getElem? ha) .self) hfine)
      cases this with | param hi => exact hi
    · exact .trans (.part .self (.field hfs hf)) (holds_of_within hw args)
  cases h with
  | same hd hfs hf hw ha =>
    obtain ⟨h1, h2, h3⟩ := key hd hfs hf hw ha .self
    exact ⟨h1, _, _, h2, ha, .self, by simp, fun args _ => h3 args⟩
  | grows hd hfs hf hw ha ho =>
    obtain ⟨h1, h2, h3⟩ := key hd hfs hf hw ha ho
    exact ⟨h1, _, _, h2, ha, ho, by simp, fun args _ => h3 args⟩

theorem heldPath_of_path {H : Heads} (hH : H.Fine) {g : Bool} {u v : Node} (h : Path H g u v) :
    HeldPath H g u v := by
  induction h with
  | edge e => exact .edge (heldEdge_of_edge hH e)
  | step _ e ih => exact .step ih (heldEdge_of_edge hH e)

/-! ## Declarations that grow -/

/-- Whether a head grows: one of its parameters is on a cycle with a growing edge
(tests.growth-test). -/
def Grows (H : Heads) (h : Nat) : Prop := ∃ i, Path H true (h, i) (h, i)

/-- The declarations, those that grow left without fields. -/
noncomputable def still (H : Heads) : Heads where
  count := H.count
  arity := H.arity
  fields h := open Classical in if Grows H h then some [] else H.fields h

theorem still_fields {H : Heads} {h : Nat} {fs : List GTy} {f : GTy} (hfs : (still H).fields h = some fs)
    (hf : f ∈ fs) : ¬Grows H h ∧ H.fields h = some fs := by
  simp only [still] at hfs
  split at hfs
  · cases hfs; cases hf
  · exact ⟨by assumption, hfs⟩

theorem still_none {H : Heads} {h : Nat} (hn : (still H).fields h = none) : H.fields h = none := by
  simp only [still] at hn
  split at hn
  · cases hn
  · exact hn

theorem fine_still {H : Heads} {n : Nat} {τ : GTy} (h : Fine H n τ) : Fine (still H) n τ := by
  induction h with
  | scalar => exact .scalar
  | param hi => exact .param hi
  | app hc hl _ ih => exact .app hc hl ih

theorem still_fine {H : Heads} (hH : H.Fine) : (still H).Fine := fun h hh fs hfs f hf =>
  fine_still (hH h hh fs (still_fields hfs hf).2 f hf)

theorem still_within {H : Heads} {σ τ : GTy} (h : Within (still H) σ τ) : Within H σ τ := by
  induction h with
  | self => exact .self
  | arg hn ha _ ih => exact .arg (still_none hn) ha ih
  | given hfs hf _ ha _ ihj ih => exact .given (still_fields hfs hf).2 hf ihj ha ih

theorem still_edge {H : Heads} {g : Bool} {u v : Node} (h : Edge (still H) g u v) :
    ¬Grows H u.1 ∧ Edge H g u v := by
  cases h with
  | same hd hfs hf ho ha =>
    obtain ⟨hg, hfs⟩ := still_fields hfs hf
    exact ⟨hg, .same hd hfs hf (still_within ho) ha⟩
  | grows hd hfs hf ho ha hp =>
    obtain ⟨hg, hfs⟩ := still_fields hfs hf
    exact ⟨hg, .grows hd hfs hf (still_within ho) ha hp⟩

theorem still_path {H : Heads} {g : Bool} {u v : Node} (h : Path (still H) g u v) :
    ¬Grows H u.1 ∧ Path H g u v := by
  induction h with
  | edge e => exact ⟨(still_edge e).1, .edge (still_edge e).2⟩
  | step _ e ih => exact ⟨ih.1, .step ih.2 (still_edge e).2⟩

/-- Once those that grow have no fields, no cycle grows. -/
theorem still_no_growing_cycle (H : Heads) : ¬GrowingCycle (still H) := fun ⟨u, h⟩ =>
  (still_path h).1 ⟨u.2, (still_path h).2⟩

/-! ## The theorem -/

theorem Holds.fine {H : Heads} (hH : H.Fine) {τ σ : GTy} (hτ : Fine H 0 τ) (h : Holds H τ σ) :
    Fine H 0 σ := by
  induction h with
  | self => exact hτ
  | part _ hp ih =>
    cases hp with
    | arg _ ha => cases ih with | app _ _ h => exact h _ ha
    | field hfs hf => cases ih with | app hc hl has => exact fine_subst hl has (hH _ hc _ hfs _ hf)

theorem HeldPath.source {H : Heads} {g : Bool} {u v : Node} (h : HeldPath H g u v) :
    u.2 < H.arity u.1 := by
  induction h with
  | edge e => exact e.source
  | step _ _ ih => exact ih

/-- **The growth test is exact** (tests.growth-test): a type holds finitely many types exactly when
it holds none of a declaration that grows. -/
theorem finite_iff_none_grows {H : Heads} (hH : H.Fine) {τ : GTy} (hτ : Fine H 0 τ) :
    (∃ l : List GTy, ∀ σ, Holds H τ σ → σ ∈ l) ↔ ∀ h as, Holds H τ (.app h as) → ¬Grows H h := by
  constructor
  · intro hl h as hh ⟨i, hp⟩
    have hu := heldPath_of_path hH hp
    cases hh.fine hH hτ with
    | app _ hlen _ => exact infinite_of_growth hu hlen hu.source hh hl
  · intro hn
    obtain ⟨l, hl⟩ := finite_of_no_growing_cycle (still_fine hH) (still_no_growing_cycle H) (fine_still hτ)
    refine ⟨l, fun σ hσ => hl σ ?_⟩
    induction hσ with
    | self => exact .self
    | @part σ ρ hσ hp ih =>
      refine .part ih ?_
      have same : ∀ {h as}, σ = .app h as → (still H).fields h = H.fields h := fun h =>
        ite_eq_right (hn _ _ (h ▸ hσ))
      cases hp with
      | arg hf ha => exact .arg ((same rfl).trans hf) ha
      | field hf hm => exact .field ((same rfl).trans hf) hm

/-! ## An argument that nothing holds -/

/-- `type Ph<T> = | U` and `type D<T> = | S | M(Ph<D<List<T>>>)`, with `Ph` as the head 0, `D` as 1
and `List` as 2. -/
def phantom : Heads where
  count := 3
  arity _ := 1
  fields h :=
    if h = 0 then some [] else if h = 1 then some [.app 0 [.app 1 [.app 2 [.param 0]]]] else none

theorem phantom_fine : phantom.Fine := by
  intro h hh fs hfs f hf
  simp only [phantom] at hfs hh
  split at hfs
  · cases hfs; cases hf
  · split at hfs
    · cases hfs
      rw [List.mem_singleton.1 hf]
      have one : ∀ {h a}, h < 3 → Fine phantom 1 a → Fine phantom 1 (.app h [a]) := fun hh ha =>
        .app hh rfl fun b hb => List.mem_singleton.1 hb ▸ ha
      exact one (by decide) (one (by decide) (one (by decide) (.param (by decide))))
    · cases hfs

/-- **A type that holds two types is accepted**, though a type written in an argument of its field
grows: `Ph` holds nothing of its argument. -/
theorem phantom_accepted : ¬Grows phantom 1 := by
  refine (finite_iff_none_grows phantom_fine (τ := .app 1 [.scalar]) ?_).1
    ⟨[.app 1 [.scalar], .app 0 [.app 1 [.app 2 [.scalar]]]], fun σ h => ?_⟩ 1 [.scalar] .self
  · exact .app (by decide) rfl fun a ha => List.mem_singleton.1 ha ▸ .scalar
  · suffices h : σ = .app 1 [.scalar] ∨ σ = .app 0 [.app 1 [.app 2 [.scalar]]] by simpa using h
    induction h with
    | self => exact .inl rfl
    | part _ hp ih =>
      rcases ih with rfl | rfl
      · cases hp with
        | arg h _ => simp [phantom] at h
        | field h hf =>
          simp only [phantom] at h
          cases h
          rw [List.mem_singleton.1 hf]
          exact .inr rfl
      · cases hp with
        | arg h _ => simp [phantom] at h
        | field h hf => simp only [phantom] at h; cases h; cases hf

end Stilt.Recovery.Growth
