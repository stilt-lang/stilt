import Stilt.Staging.HeldInstances

/-!
# Every instance of a checked program reads types with a shape

`ShapesSeen` looks at each use where it is written, once, whatever its caller gives the parameters. `seen`:
that is enough. **In a well typed program that passes it, each function that a run can call, at the
arguments that it is called with, reads only types with a shape or an impl of a guard.** So a type
without a shape is found where it is first written, and no error waits for an instance.

The proof follows the instances from `main` (`Program.Reaches`). What a body gives in an instance is
what it gives as written, instantiated (`Stilt.Staging.HeldInstances`), or comes from an argument of
the instance, which its caller had checked.
-/

namespace Stilt.Staging

variable {p : Program} {S : Reads}

/-! ## From one instance to the next -/

/-- What an instance that a program reaches has: arguments that fit its parameters, and nothing that
fails in what it reads of them, itself or through the impls by which they meet its bounds. -/
structure Instance (p : Program) (S : Reads) (d : FnDecl) (τs : List Ty) : Prop where
  mem : d ∈ p.decls.fns
  fits : (d.typeArgs τs).Fits p.decls d.scope d.scope.instantiated
  reads : ∀ q k, Reflects p.decls S d q k → ∀ σ, (d.typeArgs τs).lookup q = some σ → AllPass p.decls [] k σ
  bounds : ∀ q ∈ d.typeParams, ∀ B ∈ q.bounds, PreludeTrait.ofName? B = none →
    ∀ τ, (d.typeArgs τs).lookup q.name = some τ → ∀ σ k, Meets p.decls S B τ σ k → AllPass p.decls [] k σ

/-- What code without parameters has: uses that fit, and nothing that fails in what it gives. -/
structure Code (p : Program) (S : Reads) (ws : List Written) : Prop where
  fits : ∃ s : RowScope, s.types = [] ∧ ∀ w ∈ ws, w.Fits p.decls s
  gives : ∀ σ k, Needs p.decls S ws σ k → AllPass p.decls [] k σ

section

variable (hv : p.ValueParams) (hD : p.decls.WellFormed)

include hD in
/-- The function of an impl that a method finds, at a type to which the impl applies. -/
theorem impl_fits {s : RowScope} (hs : s.types = []) {t m : Name} {tr : TraitDecl} {υ τ : Ty} {h : Head}
    {i : TraitImpl} {d : FnDecl} (ht : p.decls.trait? t = some tr) (hm : tr.methods.lookup m = some υ)
    (hi : p.decls.traitImpl? t h = some i) (hf : p.decls.fn? (implName t h m) = some d)
    (hc : τ.Closed) (hw : τ.WellFormed s) (ha : ImplApplies p.decls s i τ) :
    d.typeParams = i.typeParams ∧ (d.typeArgs τ.args).Fits p.decls d.scope d.scope.instantiated := by
  obtain ⟨d', hmem, hf', htp, -, -⟩ := hD.implFn ht hm hi
  cases hf.symm.trans hf'
  obtain ⟨-, -, -, -, hpargs⟩ := hD.implOf hi
  have hg : τ.Ground := Ty.ground_of_wellFormed hc hw hs
  have hnd : (i.typeParams.map TypeParam.name).Nodup := htp ▸ hD.typeParams d hmem
  have he : d.typeArgs τ.args = (i.typeParams.map TypeParam.name).zip τ.args := by rw [FnDecl.typeArgs, htp]
  have hp' : ∀ q ∈ d.scope.types, q ∈ i.typeParams := fun q hq => by simpa [FnDecl.scope, htp] using hq
  refine ⟨htp, fun q hq => hg.args _ (List.of_mem_zip hq).2, fun q hq => ha.2.1 _ (List.of_mem_zip hq).2,
    fun q hq => ?_, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun q hq _ _ fT hfT => ?_, fun q hq σ hl => ?_⟩
  · obtain ⟨σ', hl', hm'⟩ := lookup_zip_mem hnd ha.1 (hp' q hq)
    refine ⟨σ', he ▸ hl', fun B hB => ⟨?_, fun as has => ?_⟩⟩
    · exact (ha.2.2.1 _ hm' B hB).of_types fun q hq => by rw [hs] at hq; cases hq
    · simp [TypeParam.argsOf, hpargs q (hp' q hq)] at has
  · rw [hD.implFields i (List.mem_of_find?_eq_some hi) q (hp' q hq)] at hfT; cases hfT
  · obtain ⟨σ', hl', hm'⟩ := lookup_zip_mem hnd ha.1 (hp' q hq)
    rw [he, hl'] at hl
    cases hl
    have := ha.2.2.2 _ hm'
    rwa [hs] at this

include hD in
/-- The functions that such code names are instances that read nothing that fails. -/
theorem Code.names {ws : List Written} (h : Code p S ws) {d : FnDecl} {τs : List Ty} {ρs : List Row}
    (hn : p.decls.Names ws d τs ρs) : Instance p S d τs := by
  obtain ⟨⟨s, hs, hfit⟩, hg⟩ := h
  cases hn with
  | uses hu hf =>
    obtain ⟨d', hf', ht⟩ := hfit _ hu
    cases hf.symm.trans hf'
    have hmem := Decls.mem_of_fn? hf
    exact ⟨hmem, ht.fits hD hmem hs, fun q k hr σ hl => hg σ k (.uses hu hf hr hl),
      fun q hq B hB hn τ hl σ k hm => hg σ k (.bound hu hf hq hB hn hl hm)⟩
  | @method t m τ h i _ hu hh hi hd hf =>
    obtain ⟨⟨tr, υ, ht, hm⟩, hc, hw, args, hM⟩ := hfit _ hu
    obtain ⟨h', i', hh', hi', ha⟩ : ∃ h i, τ.head? = some h ∧ p.decls.traitImpl? t h = some i ∧
        ImplApplies p.decls s i τ := by
      rcases has_of_method hM with ⟨q, hq, _⟩ | h
      · rw [hs] at hq; cases hq
      · exact h
    cases hh.symm.trans hh'
    cases hi.symm.trans hi'
    obtain ⟨htp, hfits⟩ := impl_fits hD hs ht hm hi hf hc hw ha
    have he : d.typeArgs τ.args = i.typeArgs τ.args := by rw [FnDecl.typeArgs, htp, TraitImpl.typeArgs]
    exact ⟨Decls.mem_of_fn? hf, hfits,
      fun q k hr σ hl => hg σ k (.method hu (.member hh hi hd hr (he ▸ hl))),
      fun q hq B hB hn τ' hl σ k hm => hg σ k (.method hu (.bound hh hi (htp ▸ hq) hB hn (he ▸ hl) hm))⟩

theorem args_sized {D : Decls} {ps : List TypeParam} : ∀ {qs : List TypeParam} {as : List Ty},
    argsKinded D ps qs as = true → ∀ a ∈ as, Sized D ps a
  | [], [], _, _, h => nomatch h
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [argsKinded] at h
  | q :: qs, a :: as, h, b, hb => by
    rw [argsKinded_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact sized_of_takes h.1
    · exact args_sized h.2 b hb

theorem head_arg_sized {D : Decls} {ps : List TypeParam} {τ τ' : Ty} {i : TraitImpl} {h : Head} {r : Name}
    (hh : τ.head? = some h) (hτ : Sized D ps τ) (hl : (i.typeArgs τ.args).lookup r = some τ') :
    Sized D ps τ' := by
  obtain ⟨q, hq⟩ := lookup_param hl
  have hq := (List.of_mem_zip hq).2
  rcases hτ with hk | ⟨_, rfl⟩ | ⟨_, -, rfl⟩
  · cases τ with
    | record R as | variant R as =>
      simp only [Ty.kinded] at hk
      split at hk
      · exact args_sized hk _ hq
      · cases hk
    | _ => cases hq
  all_goals cases hh

/-- What an impl's functions are given of a type of a body is a type of the body. -/
theorem meets_sized {D : Decls} {ps : List TypeParam} : ∀ {B : Name} {τ σ : Ty} {k : Reflection},
    Meets D S B τ σ k → Sized D ps τ → Sized D ps σ
  | _, _, _, _, .member hh _ _ _ hl, hτ => head_arg_sized hh hτ hl
  | _, _, _, _, .bound hh _ _ _ _ hl hm, hτ => meets_sized hm (head_arg_sized hh hτ hl)

/-- The rows that an instance gives change nothing of what its body gives: its types are closed. -/
theorem fits_rows {D : Decls} {s : RowScope} (θ : RowSubst) {w : Written} (h : w.Fits D s) :
    (w.substRows θ).Fits D s ∧ ((∃ f τs ρs ρs', w = .uses f τs ρs ∧ w.substRows θ = .uses f τs ρs') ∨
      (∃ t m τ, w = .method t m τ ∧ w.substRows θ = w) ∨ (∃ τ, w = .type τ) ∨ ∃ τ, w = .cell τ) := by
  cases w with
  | type τ => exact ⟨trivial, .inr (.inr (.inl ⟨τ, rfl⟩))⟩
  | cell τ => exact ⟨trivial, .inr (.inr (.inr ⟨τ, rfl⟩))⟩
  | uses f τs ρs =>
    obtain ⟨d, hf, ht⟩ := h
    have he : (Written.uses f τs ρs).substRows θ = .uses f τs (ρs.map (Row.substRows θ)) := by
      rw [Written.substRows, ht.substRows θ]
    exact ⟨he ▸ ⟨d, hf, ht⟩, .inl ⟨f, τs, ρs, _, rfl, he⟩⟩
  | method t m τ =>
    have he : (Written.method t m τ).substRows θ = .method t m τ := by
      rw [Written.substRows, Ty.substRows_of_closed θ _ h.2.1]
    exact ⟨by rw [he]; exact h, .inr (.inl ⟨t, m, τ, rfl, he⟩)⟩

theorem needs_rows {D : Decls} {s : RowScope} (θ : RowSubst) {ws : List Written} (h : ∀ w ∈ ws, w.Fits D s)
    {σ : Ty} {k : Reflection} (hn : Needs D S (ws.map (Written.substRows θ)) σ k) : Needs D S ws σ k := by
  have uses : ∀ {f τs ρs}, Written.uses f τs ρs ∈ ws.map (Written.substRows θ) → ∃ ρs', .uses f τs ρs' ∈ ws := by
    intro f τs ρs hu
    obtain ⟨w, hw, he⟩ := List.mem_map.1 hu
    rcases (fits_rows θ (h w hw)).2 with ⟨_, _, _, _, rfl, he'⟩ | ⟨_, _, _, rfl, he'⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [he'] at he; cases he; exact ⟨_, hw⟩
    · rw [he'] at he; cases he
    all_goals cases he
  cases hn with
  | uses hu hf hr hl => obtain ⟨_, hu⟩ := uses hu; exact .uses hu hf hr hl
  | bound hu hf hq hB hn hl hm => obtain ⟨_, hu⟩ := uses hu; exact .bound hu hf hq hB hn hl hm
  | method hu hm =>
    obtain ⟨w, hw, he⟩ := List.mem_map.1 hu
    rcases (fits_rows θ (h w hw)).2 with ⟨_, _, _, _, rfl, he'⟩ | ⟨_, _, _, rfl, he'⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [he'] at he; cases he
    · rw [he'] at he; cases he; exact .method hw hm
    all_goals cases he

include hv hD in
/-- **An instance that reads nothing that fails gives nothing that fails**: what its body gives was
looked at where it is written. -/
theorem Instance.code (hA : p.decls.Arrays) (hS : ShapesSeen S p) {d : FnDecl} {τs : List Ty}
    (h : Instance p S d τs) (ht : d.WellTyped p.decls d.scope) (ρs : List Row) :
    Code p S (d.instance τs ρs).written := by
  obtain ⟨_, hb, -⟩ := FnDecl.WellTyped.instance hD h.mem ht h.fits
  obtain ⟨_, hb₀, -⟩ := ht
  have hfit := HasType.uses hb
  have hfit₀ := HasType.uses hb₀
  have hkind : ∀ w ∈ d.body.written, w.kinded p.decls d.typeParams = true := fun w hw =>
    hv.fn h.mem (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
  rw [FnDecl.instance, Expr.written_substRows]
  refine ⟨⟨d.scope.instantiated, rfl, fun w hw => ?_⟩, fun σ k hn => ?_⟩
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact (fits_rows _ (hfit w' hw')).1
  -- A type that the body gives, looked at where it is written.
  have given : ∀ {σ₀ : Ty} {k : Reflection}, Needs p.decls S d.body.written σ₀ k → Sized p.decls d.typeParams σ₀ →
      AllPass p.decls [] k (σ₀.substTys (d.typeArgs τs)) := by
    intro σ₀ k hn hσ ρ hρ
    have arg : ∀ x, Held p.decls d.typeParams k σ₀ (.param x) →
        AllPass p.decls [] k ((Ty.param x).substTys (d.typeArgs τs)) := by
      intro x hx
      obtain ⟨q, hq, he⟩ : ∃ q ∈ d.typeParams, x = q.name := by
        rcases held_sized hv hD hA hx hσ with h | ⟨_, h⟩ | ⟨q, hq, h⟩
        · simp only [Ty.kinded, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨q, hq, he, -⟩ := h
          exact ⟨q, hq, he.symm⟩
        · cases h
        · cases h; exact ⟨q, hq, rfl⟩
      subst he
      obtain ⟨a, hl, -⟩ := h.fits.covers q hq
      rw [Ty.substTys, hl, Option.getD_some]
      exact h.reads _ k (.gives hn hx) a hl
    rcases held_subst hv hD hA h.fits hρ hσ with ⟨ρ₀, h₀, rfl⟩ | ⟨x, hx, hρ⟩
    · rcases hS.fns d h.mem σ₀ k hn ρ₀ h₀ with hp | ⟨x, rfl⟩
      · exact passes_subst hD h.fits hp
      · exact arg x h₀ _ (held_refl _)
    · exact arg x hx ρ hρ
  -- What an impl's functions are given.
  have met : ∀ {B : Name} {τ₀ σ : Ty} {k : Reflection}, Meets p.decls S B (τ₀.substTys (d.typeArgs τs)) σ k →
      Has p.decls d.scope τ₀ B → Sized p.decls d.typeParams τ₀ →
      (∀ {σ₀}, Meets p.decls S B τ₀ σ₀ k → Needs p.decls S d.body.written σ₀ k) → AllPass p.decls [] k σ := by
    intro B τ₀ σ k hm hb hs hn
    rcases meets_subst hv hm rfl hb with ⟨σ₀, hm₀, rfl⟩ | ⟨q, hq, B', hB', hn', hm⟩
    · exact given (hn hm₀) (meets_sized hm₀ hs)
    · obtain ⟨a, hl, -⟩ := h.fits.covers q hq
      rw [Ty.substTys, hl, Option.getD_some] at hm
      exact h.bounds q hq B' hB' hn' a hl σ k hm
  have uses : ∀ {f σs ρs}, Written.uses f σs ρs ∈ (d.body.substTys (d.typeArgs τs)).written →
      ∃ σs₀, .uses f σs₀ ρs ∈ d.body.written ∧ σs = σs₀.map (Ty.substTys (d.typeArgs τs)) := by
    intro f σs ρs hu
    rw [Expr.written_substTys] at hu
    obtain ⟨w, hw, he⟩ := List.mem_map.1 hu
    cases w <;> simp only [Written.substTys, reduceCtorEq, Written.uses.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨_, hw, substTyList_eq_map _ _⟩
  cases needs_rows _ hfit hn with
  | uses hu hf hr hl =>
    obtain ⟨σs₀, hu₀, rfl⟩ := uses hu
    obtain ⟨σ₀, hl₀, rfl⟩ := lookup_args hl
    have hk := hkind _ hu₀
    simp only [Written.kinded, hf, Bool.and_eq_true] at hk
    exact given (.uses hu₀ hf hr hl₀) (sized_arg hk.1 hl₀)
  | bound hu hf hq hB hn' hl hm =>
    obtain ⟨σs₀, hu₀, rfl⟩ := uses hu
    obtain ⟨τ₀, hl₀, rfl⟩ := lookup_args hl
    have hk := hkind _ hu₀
    simp only [Written.kinded, hf, Bool.and_eq_true] at hk
    obtain ⟨_, hf', hfit⟩ := hfit₀ _ hu₀
    cases hf.symm.trans hf'
    obtain ⟨_, hl', -, -, hb, -⟩ := Forall₂.lookup_zip hfit (hD.typeParams _ (Decls.mem_of_fn? hf)) hq
    cases hl₀.symm.trans hl'
    exact met hm (has_of_satisfies (hb _ hB).1 hn') (sized_arg hk.1 hl₀) fun h => .bound hu₀ hf hq hB hn' hl₀ h
  | method hu hm =>
    rw [Expr.written_substTys] at hu
    obtain ⟨w, hw, he⟩ := List.mem_map.1 hu
    cases w <;> simp only [Written.substTys, reduceCtorEq, Written.method.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨-, -, -, _, hM⟩ := hfit₀ _ hw
    exact met hm (has_of_method hM) (.inl (hkind _ hw)) fun h => .method hw h

end

/-- Each instance that a run can call has arguments of which it reads nothing that fails. -/
theorem instances_read (h : p.WellTyped) (hv : p.ValueParams) (hA : p.decls.Arrays) (hS : ShapesSeen S p)
    {d : FnDecl} {τs : List Ty} {ρs : List Row} (hr : p.Reaches d τs ρs) : Instance p S d τs := by
  induction hr with
  | main hn =>
    obtain ⟨_, hm, -⟩ := h.main
    exact Code.names h.decls ⟨⟨.closed, rfl, HasType.uses hm⟩, hS.main⟩ hn
  | @body d _ _ _ ρs _ _ hn ih => exact Code.names h.decls (ih.code hv h.decls hA hS (h.typedIn.fns d ih.mem) ρs) hn

/-- **No instance is unseen** (meta.unseen-instantiations, meta.types-without-shape): in a well typed
program whose uses all pass where they are written, a function that reflects on its parameter `q`
is given for it, in every instance that a run can call, a type of which all that it reads has a
shape or an impl of a guard.

Missing from meta.unseen-instantiations: a function given for a polymorphic function type, a trait's
function with type parameters of its own, and a trait's default method on `Self`, which the calculus
hasn't; that each of these three is E0350, and where. -/
theorem seen (h : p.WellTyped) (hv : p.ValueParams) (hA : p.decls.Arrays) (hS : ShapesSeen S p)
    {d : FnDecl} {τs : List Ty} {ρs : List Row} (hr : p.Reaches d τs ρs) {q : Name} {k : Reflection}
    (hq : Reflects p.decls S d q k) {σ : Ty} (hσ : (d.typeArgs τs).lookup q = some σ) :
    ∀ ρ, Held p.decls [] k σ ρ → ReadPasses p.decls [] k ρ :=
  (instances_read h hv hA hS hr).reads q k hq σ hσ

end Stilt.Staging
