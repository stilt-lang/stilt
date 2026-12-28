import Stilt.Staging.Reflects

/-!
# What an instance of a body reads and gives

An instance of a body reads of a type what the body reads of it, instantiated, or what it reads of an
argument, at a parameter that the body reads (`held_subst`). It gives the functions of impls what the
body gives them, instantiated, or what an argument gives, by which it meets a bound of its parameter
(`meets_subst`). So what is looked at in a body, and in each argument, is all that an instance does.
-/

namespace Stilt.Staging

variable {p : Program} {S : Reads}

/-! ## Lists of arguments -/

theorem lookup_args {names : List Name} {as : List Ty} {s : TySubst} {r : Name} {σ : Ty}
    (h : (names.zip (as.map (Ty.substTys s))).lookup r = some σ) :
    ∃ σ₀, (names.zip as).lookup r = some σ₀ ∧ σ = σ₀.substTys s := by
  rw [List.zip_map_right, lookup_map_snd, Option.map_eq_some_iff] at h
  obtain ⟨σ₀, h, rfl⟩ := h
  exact ⟨σ₀, h, rfl⟩

theorem lookup_param : ∀ {qs : List TypeParam} {as : List Ty} {r : Name} {σ : Ty},
    ((qs.map TypeParam.name).zip as).lookup r = some σ → ∃ q, (q, σ) ∈ qs.zip as
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | q :: qs, a :: as, r, σ, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact ⟨q, by simp⟩
    · obtain ⟨q', h⟩ := lookup_param h
      exact ⟨q', List.mem_cons_of_mem _ h⟩

theorem sized_arg {D : Decls} {ps qs : List TypeParam} {as : List Ty} (h : argsKinded D ps qs as = true)
    {r : Name} {σ : Ty} (hl : ((qs.map TypeParam.name).zip as).lookup r = some σ) : Sized D ps σ :=
  let ⟨_, hq⟩ := lookup_param hl
  sized_of_takes ((argsKinded_iff.1 h).2 _ hq)

/-! ## What an instance of a body reads -/

theorem held_refl {D : Decls} {ps : List TypeParam} {k : Reflection} (σ : Ty) : Held D ps k σ σ := by
  unfold Held
  split
  · exact .refl
  · rfl

theorem shape_subst {D : Decls} {ρ : Ty} (h : (ρ.shape D).isSome = true) (s : TySubst) :
    ((ρ.substTys s).shape D).isSome = true := by
  have hn : ∀ x, ρ ≠ .param x := fun x e => by subst e; cases h
  rw [Option.isSome_iff_ne_none] at h ⊢
  rwa [ne_eq, ← bareSym_iff, (sym_subst s hn).1, bareSym_iff]

section

variable {d : FnDecl} {δ : TySubst} (hv : p.ValueParams) (hD : p.decls.WellFormed) (hA : p.decls.Arrays)
  (hδ : δ.Fits p.decls d.scope d.scope.instantiated)

include hD hδ in
/-- A type with an impl of a guard in a body has one in each instance. -/
theorem guarded_subst {k : Reflection} {τ : Ty} (h : k.Guarded p.decls d.typeParams τ) :
    k.Guarded p.decls [] (τ.substTys δ) := by
  obtain ⟨G, hG, h⟩ := h
  have hd : ∀ q ∈ (scopeOf d.typeParams).types, q ∈ d.scope.types := fun _ h => h
  have hi : ∀ q ∈ d.scope.instantiated.types, q ∈ (scopeOf []).types := fun _ h => h
  exact ⟨G, hG, (hδ.satisfies hD (h.of_types hd)).of_types hi⟩

include hD hδ in
theorem passes_subst {k : Reflection} {ρ : Ty} (h : ReadPasses p.decls d.typeParams k ρ) :
    ReadPasses p.decls [] k (ρ.substTys δ) :=
  h.imp (guarded_subst hD hδ) (shape_subst · δ)

include hv hD hA in
theorem held_sized {ps : List TypeParam} {k : Reflection} {σ ρ : Ty} (h : Held p.decls ps k σ ρ)
    (hσ : Sized p.decls ps σ) : Sized p.decls ps ρ := by
  unfold Held at h
  split at h
  · induction h with
    | refl => exact hσ
    | step _ hp hm _ ih => exact ih (sized_parts hv hD hA hσ hp _ hm)
  · exact h ▸ hσ

open Classical in
include hv hD hA hδ in
/-- **What an instance reads is what the body reads, instantiated, or what it reads of an argument**
that stands for a parameter that the body reads. -/
theorem held_subst {k : Reflection} {σ ρ : Ty} (h : Held p.decls [] k (σ.substTys δ) ρ)
    (hσ : Sized p.decls d.typeParams σ) :
    (∃ ρ₀, Held p.decls d.typeParams k σ ρ₀ ∧ ρ = ρ₀.substTys δ) ∨
      ∃ q, Held p.decls d.typeParams k σ (.param q) ∧ Held p.decls [] k ((Ty.param q).substTys δ) ρ := by
  unfold Held at h ⊢
  split at h
  · rename_i hk
    simp only [hk, ite_true]
    generalize he : σ.substTys δ = τ at h
    induction h generalizing σ with
    | refl => exact .inl ⟨σ, .refl, he.symm⟩
    | @step τ τ' ρ ps hg hp hm hr ih =>
      subst he
      by_cases hn : ∃ x, σ = .param x
      · obtain ⟨x, rfl⟩ := hn
        exact .inr ⟨x, .refl, .step hg hp hm hr⟩
      · have hn : ∀ x, σ ≠ .param x := fun x h => hn ⟨x, h⟩
        rw [parts_subst hv hD hA hσ hn δ, Option.map_eq_some_iff] at hp
        obtain ⟨ps₀, hp₀, rfl⟩ := hp
        obtain ⟨τ₀, hm₀, rfl⟩ := List.mem_map.1 hm
        have hg₀ : ¬k.Guarded p.decls d.typeParams σ := fun h =>
          of_decide_eq_false hg (guarded_subst hD hδ h)
        have go : ∀ {ρ₀}, Reaches p.decls.shapeParts (fun τ => decide (k.Guarded p.decls d.typeParams τ)) τ₀ ρ₀ →
            Reaches p.decls.shapeParts (fun τ => decide (k.Guarded p.decls d.typeParams τ)) σ ρ₀ :=
          .step (decide_eq_false hg₀) hp₀ hm₀
        rcases ih (sized_parts hv hD hA hσ hp₀ _ hm₀) rfl with ⟨ρ₀, h, he⟩ | ⟨q, h, he⟩
        · exact .inl ⟨ρ₀, go h, he⟩
        · exact .inr ⟨q, go h, he⟩
  · rename_i hk
    simp only [hk, Bool.false_eq_true, ite_false]
    exact .inl ⟨σ, rfl, h⟩

/-! ## What an instance of a body gives -/

/-- A type has a trait that isn't the prelude's, or a trait's method, as far as a scope tells: by a
bound, or by an impl that applies to it. -/
def Has (D : Decls) (s : RowScope) (τ : Ty) (B : Name) : Prop :=
  (∃ q ∈ s.types, τ = .param q.name ∧ B ∈ q.bounds ∧ PreludeTrait.ofName? B = none) ∨
    ∃ h i, τ.head? = some h ∧ D.traitImpl? B h = some i ∧ ImplApplies D s i τ

theorem has_of_satisfies {D : Decls} {s : RowScope} {τ : Ty} {B : Name} (h : Satisfies D s τ B)
    (hn : PreludeTrait.ofName? B = none) : Has D s τ B := by
  cases h with
  | param hq hB => exact .inl ⟨_, hq, rfl, hB, hn⟩
  | impl _ hh hi hl hv ht hb => exact .inr ⟨_, _, hh, hi, hl, hv, hb, ht⟩
  | prelude ht => rw [hn] at ht; cases ht

theorem has_of_method {D : Decls} {s : RowScope} {τ : Ty} {t : Name} {args : List Ty}
    (h : MethodAt D s τ t args) : Has D s τ t :=
  h.imp (fun ⟨hn, q, hq, he, hB, _⟩ => ⟨q, hq, he, hB, hn⟩) fun ⟨h, i, hh, hi, ha, _⟩ => ⟨h, i, hh, hi, ha⟩

include hv in
/-- The argument that an impl's parameter takes, where the impl applies, has the parameter's bounds. -/
theorem has_arg {s : RowScope} {B B' : Name} {h : Head} {i : TraitImpl} {τ τ' : Ty} {q : TypeParam}
    (hi : p.decls.traitImpl? B h = some i) (ha : ImplApplies p.decls s i τ) (hq : q ∈ i.typeParams)
    (hB : B' ∈ q.bounds) (hn : PreludeTrait.ofName? B' = none)
    (hl : (i.typeArgs τ.args).lookup q.name = some τ') : Has p.decls s τ' B' := by
  have hnd := hv.distinct i.typeParams (by
    simp only [Decls.generics, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨i, List.mem_of_find?_eq_some hi, rfl⟩))
  obtain ⟨σ', hl', hm⟩ := lookup_zip_mem hnd ha.1 hq
  rw [TraitImpl.typeArgs, hl'] at hl
  cases hl
  exact has_of_satisfies (ha.2.2.1 _ hm B' hB) hn

include hv in
/-- **What an instance gives an impl's functions is what the body gives them, instantiated, or what an
argument gives** by which it meets a bound of the parameter that it stands for. -/
theorem meets_subst : ∀ {B : Name} {τ σ : Ty} {k : Reflection}, Meets p.decls S B τ σ k →
    ∀ {τ₀ : Ty}, τ = τ₀.substTys δ → Has p.decls d.scope τ₀ B →
      (∃ σ₀, Meets p.decls S B τ₀ σ₀ k ∧ σ = σ₀.substTys δ) ∨
        ∃ q ∈ d.typeParams, ∃ B' ∈ q.bounds, PreludeTrait.ofName? B' = none ∧
          Meets p.decls S B' ((Ty.param q.name).substTys δ) σ k
  | B, _, σ, k, .member hh hi he hr hl, τ₀, hτ, hb => by
    subst hτ
    rcases hb with ⟨q, hq, rfl, hB, hn⟩ | ⟨h₀, i₀, hh₀, hi₀, _⟩
    · exact .inr ⟨q, hq, B, hB, hn, .member hh hi he hr hl⟩
    · cases hh.symm.trans (Ty.head?_substTys hh₀ δ)
      cases hi.symm.trans hi₀
      rw [Ty.args_substTys hh₀] at hl
      obtain ⟨σ₀, hl₀, he₀⟩ := lookup_args hl
      exact .inl ⟨σ₀, .member hh₀ hi he hr hl₀, he₀⟩
  | B, _, σ, k, .bound hh hi hq' hB' hn' hl hm, τ₀, hτ, hb => by
    subst hτ
    rcases hb with ⟨q, hq, rfl, hB, hn⟩ | ⟨h₀, i₀, hh₀, hi₀, ha⟩
    · exact .inr ⟨q, hq, B, hB, hn, .bound hh hi hq' hB' hn' hl hm⟩
    · cases hh.symm.trans (Ty.head?_substTys hh₀ δ)
      cases hi.symm.trans hi₀
      rw [Ty.args_substTys hh₀] at hl
      obtain ⟨τ', hl₀, he₀⟩ := lookup_args hl
      rcases meets_subst hm he₀ (has_arg hv hi ha hq' hB' hn' hl₀) with ⟨σ₀, h, he⟩ | h
      · exact .inl ⟨σ₀, .bound hh₀ hi hq' hB' hn' hl₀ h, he⟩
      · exact .inr h

end

end Stilt.Staging
