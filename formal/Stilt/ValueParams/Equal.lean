import Stilt.Typing.ValueArgs

/-!
# Equal types, and the arguments that types determine

A body is checked once, with its value parameters rigid: one is equal to itself alone
(generics.equal-types). That is no approximation of what its instances do: two types that every
choice of values makes equal are the same type (`Ty.eq_of_values`), so where the checker tells two
types apart, some call does too. And two instantiations that give a type the same instance give
each parameter that the type names, outside its rows, the same argument
(`Ty.args_of_substTys_eq`), so the types of a call determine the value arguments that it doesn't
write (generics.value-parameters-determined and generics.value-parameter-inference).
-/

namespace Stilt

/-! ## Arguments that types determine -/

mutual

/-- Two instantiations that give a type the same instance give each parameter that it names
outside its rows the same argument. -/
theorem Ty.args_of_substTys_eq {s s' : TySubst} :
    ∀ τ : Ty, τ.substTys s = τ.substTys s' → ∀ P ∈ τ.params,
      (Ty.param P).substTys s = (Ty.param P).substTys s'
  | .int _, _, _, h | .float _, _, _, h | .bool, _, _, h | .str, _, _, h | .unit, _, _, h
  | .never, _, _, h | .value _, _, _, h => nomatch h
  | .param _, he, P, h => by
    rw [List.mem_singleton.1 h]
    exact he
  | .list τ, he, P, h | .set τ, he, P, h | .view τ, he, P, h | .shared τ, he, P, h => by
    simp only [Ty.substTys, Ty.list.injEq, Ty.set.injEq, Ty.view.injEq, Ty.shared.injEq] at he
    exact Ty.args_of_substTys_eq τ he P h
  | .tuple τs, he, P, h => by
    simp only [Ty.substTys, Ty.tuple.injEq] at he
    exact tysArgs_of_substTys_eq τs he P h
  | .record _ τs, he, P, h | .variant _ τs, he, P, h => by
    simp only [Ty.substTys, Ty.record.injEq, Ty.variant.injEq, true_and] at he
    exact tysArgs_of_substTys_eq τs he P h
  | .map κ τ, he, P, h => by
    simp only [Ty.substTys, Ty.map.injEq] at he
    simp only [Ty.params, List.mem_append] at h
    exact h.elim (Ty.args_of_substTys_eq κ he.1 P) (Ty.args_of_substTys_eq τ he.2 P)
  | .fn ps r _, he, P, h => by
    simp only [Ty.substTys, Ty.fn.injEq, and_true] at he
    simp only [Ty.params, List.mem_append] at h
    exact h.elim (paramTysArgs_of_substTys_eq ps he.1 P) (Ty.args_of_substTys_eq r he.2 P)

theorem tysArgs_of_substTys_eq {s s' : TySubst} :
    ∀ τs : List Ty, substTyList s τs = substTyList s' τs → ∀ P ∈ tysParams τs,
      (Ty.param P).substTys s = (Ty.param P).substTys s'
  | [], _, _, h => nomatch h
  | τ :: τs, he, P, h => by
    simp only [substTyList, List.cons.injEq] at he
    simp only [tysParams, List.mem_append] at h
    exact h.elim (Ty.args_of_substTys_eq τ he.1 P) (tysArgs_of_substTys_eq τs he.2 P)

theorem paramTysArgs_of_substTys_eq {s s' : TySubst} :
    ∀ ps : List (Mode × Ty), substParamTys s ps = substParamTys s' ps → ∀ P ∈ paramTysParams ps,
      (Ty.param P).substTys s = (Ty.param P).substTys s'
  | [], _, _, h => nomatch h
  | (_, τ) :: ps, he, P, h => by
    simp only [substParamTys, List.cons.injEq, Prod.mk.injEq, true_and] at he
    simp only [paramTysParams, List.mem_append] at h
    exact h.elim (Ty.args_of_substTys_eq τ he.1 P) (paramTysArgs_of_substTys_eq ps he.2 P)

end

/-! ## Choices of values -/

/-- A choice of a value for each value parameter of `ps`, which leaves every type parameter as it
is. -/
def TySubst.choice (ps : List TypeParam) (f : TypeParam → ValueArg) : TySubst :=
  ps.filterMap fun p => p.value.map fun _ => (p.name, .value (f p))

/-- A choice gives each value parameter a value of its type (generics.value-arguments). -/
def Chooses (ps : List TypeParam) (f : TypeParam → ValueArg) : Prop :=
  ∀ p ∈ ps, ∀ υ, p.value = some υ → (f p).type = υ ∧ (f p).fits = true

theorem TySubst.lookup_choice_of_mem {f : TypeParam → ValueArg} {υ : Ty} :
    ∀ {ps : List TypeParam}, (ps.map TypeParam.name).Nodup → ∀ {p : TypeParam}, p ∈ ps →
      p.value = some υ → (TySubst.choice ps f).lookup p.name = some (.value (f p))
  | [], _, _, h, _ => nomatch h
  | q :: ps, hnd, p, hp, hv => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [choice, hv]
    · have ih := lookup_choice_of_mem (f := f) hnd.2 hp hv
      cases hq : q.value with
      | none => simpa [choice, hq] using ih
      | some _ =>
        have hne : (p.name == q.name) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro heq
          exact hnd.1 (heq ▸ List.mem_map_of_mem hp)
        simp only [choice, List.filterMap_cons, hq, Option.map_some, List.lookup_cons, hne]
        exact ih

theorem TySubst.lookup_choice_none {f : TypeParam → ValueArg} {P : Name} {ps : List TypeParam}
    (h : ∀ p ∈ ps, p.name = P → p.value = none) : (TySubst.choice ps f).lookup P = none := by
  cases hl : (TySubst.choice ps f).lookup P with
  | none => rfl
  | some a =>
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.1 (mem_of_lookup hl)
    cases hv : p.value with
    | none => simp [hv] at he
    | some υ =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      rw [h p hp he.1] at hv
      cases hv

/-- Two values of each value type, both of which fit it: `0` and `1`, or `false` and `true`. -/
def ValueArg.sample (second : Bool) (p : TypeParam) : ValueArg :=
  match p.value with
  | some (.int k) => .int k (if second then 1 else 0)
  | _ => .bool second

theorem ValueArg.sample_fits {b : Bool} {p : TypeParam} {υ : Ty} (hv : p.value = some υ)
    (h : υ.isValueType = true) : (ValueArg.sample b p).type = υ ∧ (ValueArg.sample b p).fits = true := by
  cases υ <;> simp only [Ty.isValueType, Bool.false_eq_true] at h
  · rename_i k
    refine ⟨by simp [sample, hv, type], ?_⟩
    simp only [sample, hv, fits]
    cases k <;> cases b <;> decide
  · exact ⟨by simp [sample, hv, type], by simp [sample, hv, fits]⟩

theorem ValueArg.sample_ne (p : TypeParam) : ValueArg.sample true p ≠ ValueArg.sample false p := by
  unfold sample
  split <;> simp

/-! ## Rigid equality -/

section

variable {ps : List TypeParam} (hnd : (ps.map TypeParam.name).Nodup)
  (hty : ∀ p ∈ ps, ∀ υ, p.value = some υ → υ.isValueType = true)

include hty in
theorem chooses_sample (g : TypeParam → Bool) : Chooses ps fun p => .sample (g p) p :=
  fun p hp _ hv => ValueArg.sample_fits hv (hty p hp _ hv)

include hnd hty

/-- A parameter that every choice of values makes equal to a type is that type: a value parameter
is equal to itself alone, neither to another nor to a constant (generics.equal-types). -/
theorem Ty.param_eq_of_values {P : Name} {σ : Ty}
    (h : ∀ f, Chooses ps f → (Ty.param P).substTys (.choice ps f) = σ.substTys (.choice ps f)) :
    Ty.param P = σ := by
  by_cases hP : ∃ p ∈ ps, p.name = P ∧ p.value ≠ none
  · obtain ⟨p, hp, rfl, hv⟩ := hP
    obtain ⟨υ, hv⟩ := Option.ne_none_iff_exists'.1 hv
    have hl : ∀ f, (Ty.param p.name).substTys (.choice ps f) = .value (f p) := fun f => by
      rw [Ty.substTys, TySubst.lookup_choice_of_mem hnd hp hv, Option.getD_some]
    have h₀ := h _ (chooses_sample hty fun _ => false)
    rw [hl] at h₀
    cases σ <;> simp only [Ty.substTys, reduceCtorEq] at h₀
    · rename_i Q
      by_cases hQ : p.name = Q
      · rw [hQ]
      -- One of them is given the second value of its type, and every other the first.
      have h₁ := h _ (chooses_sample hty fun q => q.name == p.name)
      rw [hl, beq_self_eq_true] at h₁
      exfalso
      by_cases hq : ∃ q ∈ ps, q.name = Q ∧ q.value ≠ none
      · obtain ⟨q, hq, rfl, hw⟩ := hq
        obtain ⟨_, hw⟩ := Option.ne_none_iff_exists'.1 hw
        rw [TySubst.lookup_choice_of_mem hnd hq hw] at h₀
        rw [Ty.substTys, TySubst.lookup_choice_of_mem hnd hq hw, beq_false_of_ne (Ne.symm hQ)] at h₁
        simp only [Option.getD_some, Ty.value.injEq] at h₀ h₁
        exact ValueArg.sample_ne p (h₁.trans h₀.symm)
      · rw [Ty.substTys, TySubst.lookup_choice_none fun q hq' hn =>
          Classical.byContradiction fun hv' => hq ⟨q, hq', hn, hv'⟩] at h₁
        cases h₁
    · have h₁ := h _ (chooses_sample hty fun _ => true)
      rw [hl] at h₁
      simp only [Ty.substTys, Ty.value.injEq] at h₀ h₁
      exact absurd (h₁.trans h₀.symm) (ValueArg.sample_ne p)
  · have hn : ∀ p ∈ ps, p.name = P → p.value = none := fun p hp hn =>
      Classical.byContradiction fun hv => hP ⟨p, hp, hn, hv⟩
    have h₀ := h _ (chooses_sample hty fun _ => false)
    rw [Ty.substTys, TySubst.lookup_choice_none hn, Option.getD_none] at h₀
    cases σ <;> simp only [Ty.substTys, reduceCtorEq] at h₀
    rename_i Q
    by_cases hq : ∃ q ∈ ps, q.name = Q ∧ q.value ≠ none
    · obtain ⟨q, hq, rfl, hw⟩ := hq
      obtain ⟨_, hw⟩ := Option.ne_none_iff_exists'.1 hw
      rw [TySubst.lookup_choice_of_mem hnd hq hw] at h₀
      cases h₀
    · rwa [TySubst.lookup_choice_none fun q hq' hn =>
        Classical.byContradiction fun hv' => hq ⟨q, hq', hn, hv'⟩, Option.getD_none] at h₀

-- The theorems on lists use `hnd` through `Ty.eq_of_values` alone.
set_option linter.unusedSectionVars false in
mutual

/-- Two types that every choice of values for the value parameters in scope makes equal are the
same type (generics.equal-types): their constructors are equal and their arguments are pairwise
equal, a value parameter only to itself. So two types that the checker tells apart, some call
makes different. -/
theorem Ty.eq_of_values : ∀ τ σ : Ty,
    (∀ f, Chooses ps f → τ.substTys (.choice ps f) = σ.substTys (.choice ps f)) → τ = σ
  | .param P, σ, h => Ty.param_eq_of_values hnd hty h
  | .int _, σ, h | .float _, σ, h | .bool, σ, h | .str, σ, h | .unit, σ, h | .never, σ, h
  | .value _, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | _ => simp_all [Ty.substTys]
  | .list τ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | list σ => rw [Ty.eq_of_values τ σ fun f hf => by simpa [Ty.substTys] using h f hf]
    | _ => simp [Ty.substTys] at h₀
  | .set τ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | set σ => rw [Ty.eq_of_values τ σ fun f hf => by simpa [Ty.substTys] using h f hf]
    | _ => simp [Ty.substTys] at h₀
  | .view τ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | view σ => rw [Ty.eq_of_values τ σ fun f hf => by simpa [Ty.substTys] using h f hf]
    | _ => simp [Ty.substTys] at h₀
  | .shared τ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | shared σ => rw [Ty.eq_of_values τ σ fun f hf => by simpa [Ty.substTys] using h f hf]
    | _ => simp [Ty.substTys] at h₀
  | .tuple τs, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | tuple σs => rw [tys_eq_of_values τs σs fun f hf => by simpa [Ty.substTys] using h f hf]
    | _ => simp [Ty.substTys] at h₀
  | .record R τs, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | record S σs =>
      simp only [Ty.substTys, Ty.record.injEq] at h h₀
      rw [h₀.1, tys_eq_of_values τs σs fun f hf => (h f hf).2]
    | _ => simp [Ty.substTys] at h₀
  | .variant R τs, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | variant S σs =>
      simp only [Ty.substTys, Ty.variant.injEq] at h h₀
      rw [h₀.1, tys_eq_of_values τs σs fun f hf => (h f hf).2]
    | _ => simp [Ty.substTys] at h₀
  | .map κ τ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | map κ' τ' =>
      simp only [Ty.substTys, Ty.map.injEq] at h
      rw [Ty.eq_of_values κ κ' fun f hf => (h f hf).1, Ty.eq_of_values τ τ' fun f hf => (h f hf).2]
    | _ => simp [Ty.substTys] at h₀
  | .fn qs r ρ, σ, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    cases σ with
    | param P => exact (Ty.param_eq_of_values hnd hty fun f hf => (h f hf).symm).symm
    | fn qs' r' ρ' =>
      simp only [Ty.substTys, Ty.fn.injEq] at h h₀
      rw [paramTys_eq_of_values qs qs' fun f hf => (h f hf).1,
        Ty.eq_of_values r r' fun f hf => (h f hf).2.1, h₀.2.2]
    | _ => simp [Ty.substTys] at h₀

theorem tys_eq_of_values : ∀ τs σs : List Ty,
    (∀ f, Chooses ps f → substTyList (.choice ps f) τs = substTyList (.choice ps f) σs) → τs = σs
  | [], [], _ => rfl
  | [], _ :: _, h => by simpa [substTyList] using h _ (chooses_sample hty fun _ => false)
  | _ :: _, [], h => by simpa [substTyList] using h _ (chooses_sample hty fun _ => false)
  | τ :: τs, σ :: σs, h => by
    simp only [substTyList, List.cons.injEq] at h
    rw [Ty.eq_of_values τ σ fun f hf => (h f hf).1, tys_eq_of_values τs σs fun f hf => (h f hf).2]

theorem paramTys_eq_of_values : ∀ qs rs : List (Mode × Ty),
    (∀ f, Chooses ps f → substParamTys (.choice ps f) qs = substParamTys (.choice ps f) rs) → qs = rs
  | [], [], _ => rfl
  | [], _ :: _, h => by simpa [substParamTys] using h _ (chooses_sample hty fun _ => false)
  | _ :: _, [], h => by simpa [substParamTys] using h _ (chooses_sample hty fun _ => false)
  | (m, τ) :: qs, (m', σ) :: rs, h => by
    have h₀ := h _ (chooses_sample hty fun _ => false)
    simp only [substParamTys, List.cons.injEq, Prod.mk.injEq] at h h₀
    rw [h₀.1.1, Ty.eq_of_values τ σ fun f hf => (h f hf).1.2,
      paramTys_eq_of_values qs rs fun f hf => (h f hf).2]

end

end

end Stilt
