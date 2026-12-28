import Stilt.Staging.TypeWalk
import Stilt.ValueParams.Theorem

/-!
# The parts of an instance

An instance of a type has the parts of the type, instantiated the same way (`parts_subst`): so what
a check reads of a generic body's types, it reads of each instance of the body. It holds of a type
with as many arguments as its declaration has parameters (`Sized`), as each type of a checked
program and each part of one is (`sized_parts`).
-/

namespace Stilt.Staging

variable {p : Program} {ps : List TypeParam}

/-- A type of a body, or what else stands for an argument: a constant, or a value parameter in scope. -/
def Sized (D : Decls) (ps : List TypeParam) (τ : Ty) : Prop :=
  τ.kinded D ps = true ∨ (∃ v, τ = .value v) ∨ ∃ q ∈ ps, τ = .param q.name

theorem sized_of_takes {D : Decls} {q : TypeParam} {a : Ty} (h : q.takesKinded D ps a = true) :
    Sized D ps a := by
  unfold TypeParam.takesKinded at h
  split at h
  · exact .inl h
  · cases a with
    | value v => exact .inr (.inl ⟨v, rfl⟩)
    | param x =>
      simp only [Ty.valueOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, rfl, -⟩ := h
      exact .inr (.inr ⟨q, hq, rfl⟩)
    | _ => simp [Ty.valueOf] at h

theorem tysKinded_mem {D : Decls} : ∀ {τs : List Ty}, tysKinded D ps τs = true → ∀ τ ∈ τs, τ.kinded D ps = true
  | [], _, _, h => nomatch h
  | _ :: _, h, σ, hσ => by
    simp only [tysKinded, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact h.1
    · exact tysKinded_mem h.2 σ hσ

/-- What a declaration writes the parts of its types as: types over its parameters, which are as
many as the arguments. -/
structure Declared (D : Decls) (ps : List TypeParam) (as : List Ty) (d : List Name × List Ty) : Prop where
  length : as.length = d.1.length
  params : ∀ σ ∈ d.2, ∀ T ∈ σ.params, T ∈ d.1
  sized : ∀ σ ∈ d.2, Sized D ps (σ.substTys (d.1.zip as))

theorem sized_instance {D : Decls} {qs : List TypeParam} {as : List Ty} (hn : (qs.map TypeParam.name).Nodup)
    (ha : argsKinded D ps qs as = true) {σ : Ty} (hσ : σ.kinded D qs = true) :
    Sized D ps (σ.substTys ((qs.map TypeParam.name).zip as)) :=
  .inl (Ty.kinded_substTys (TySubst.kinded_zip hn ha) σ hσ)

theorem declared (hv : p.ValueParams) (hD : p.decls.WellFormed) (hA : p.decls.Arrays) {τ : Ty}
    (hτ : Sized p.decls ps τ) {d : List Name × List Ty} (hd : declParts p.decls τ.sym = some d) :
    Declared p.decls ps τ.inner d := by
  have hk : τ.kinded p.decls ps = true := by
    rcases hτ with h | ⟨_, rfl⟩ | ⟨_, -, rfl⟩
    · exact h
    all_goals simp [Ty.sym, declParts] at hd
  cases τ with
  | record R as =>
    simp only [Ty.sym, declParts, Option.bind_eq_some_iff] at hd
    obtain ⟨r, hr, hd⟩ := hd
    simp only [Ty.kinded, hr] at hk
    have hm := List.mem_of_find?_eq_some hr
    have hnames : r.params.map TypeParam.name = r.typeParams := by
      simp [RecordDecl.params, Function.comp_def]
    have hl : as.length = r.typeParams.length := by
      rw [← hnames, List.length_map]; exact (argsKinded_iff.1 hk).1.symm
    have hf : ∀ f ∈ r.fields, f.2.kinded p.decls r.params = true := fun f hf =>
      hv.kinded (r.params, .type f.2) (by
        simp only [Decls.written, List.mem_append, List.mem_flatMap, List.mem_map]
        exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨r, hm, f, hf, rfl⟩)))))))
    split at hd
    · rename_i ha
      obtain ⟨hp, -, -⟩ := hA.records r hm ha
      split at hd
      · rename_i x e _ hfs _
        cases hd
        have he := hf (x, .list e) (by rw [hfs]; simp)
        have hc := hD.paramsDeclared.fields r hm (x, .list e) (by rw [hfs]; simp)
        rw [hp] at hl hc
        refine ⟨hl, fun σ hσ => ?_, fun σ hσ => ?_⟩
        · cases List.mem_singleton.1 hσ; exact hc
        · cases List.mem_singleton.1 hσ
          have : r.params = [] := by simp [RecordDecl.params, hp]
          rw [this] at he
          exact sized_instance (qs := []) (as := []) (by simp) (by simp [argsKinded]) (by simpa [Ty.kinded] using he)
      · cases hd
    · cases hd
      refine ⟨hl, fun σ hσ => ?_, fun σ hσ => ?_⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
        exact hD.paramsDeclared.fields r hm f hf
      · obtain ⟨f, hm', rfl⟩ := List.mem_map.1 hσ
        have := sized_instance (hv.distinct r.params (by simp [Decls.generics]; exact .inl ⟨r, hm, rfl⟩)) hk (hf f hm')
        rwa [hnames] at this
  | variant T as =>
    simp only [Ty.sym, declParts, Option.map_eq_some_iff] at hd
    obtain ⟨t, ht, hd⟩ := hd
    simp only [Ty.kinded, ht] at hk
    have hm := List.mem_of_find?_eq_some ht
    have hnames : t.params.map TypeParam.name = t.typeParams := by
      simp [VariantDecl.params, Function.comp_def]
    have hl : as.length = t.typeParams.length := by
      rw [← hnames, List.length_map]; exact (argsKinded_iff.1 hk).1.symm
    split at hd
    · rename_i ho
      cases hd
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 ho.1
      refine ⟨rfl, fun σ hσ => ?_, fun σ hσ => ?_⟩ <;> cases List.mem_singleton.1 hσ
      · simp [Ty.params]
      · obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 (argsKinded_iff.1 hk).1
        rw [hq, argsKinded_cons, Bool.and_eq_true] at hk
        simpa [Ty.substTys, Ty.inner] using sized_of_takes hk.1
    · cases hd
      have hc : ∀ σ ∈ t.ctors.flatMap Prod.snd, σ.kinded p.decls t.params = true ∧ ∀ T ∈ σ.params, T ∈ t.typeParams := by
        intro σ hσ
        obtain ⟨c, hc, hσ⟩ := List.mem_flatMap.1 hσ
        refine ⟨hv.kinded (t.params, .type σ) ?_, hD.paramsDeclared.payloads t hm c hc σ hσ⟩
        simp only [Decls.written, List.mem_append, List.mem_flatMap, List.mem_map]
        exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨t, hm, c, hc, σ, hσ, rfl⟩))))))
      refine ⟨hl, fun σ hσ => (hc σ hσ).2, fun σ hσ => ?_⟩
      have := sized_instance (hv.distinct t.params (by simp [Decls.generics]; exact .inr (.inl ⟨t, hm, rfl⟩))) hk (hc σ hσ).1
      rwa [hnames] at this
  | _ => simp [Ty.sym, declParts] at hd

/-- The parts of a type of a body are types of the body, or constants or parameters. -/
theorem sized_parts (hv : p.ValueParams) (hD : p.decls.WellFormed) (hA : p.decls.Arrays) {τ : Ty}
    (hτ : Sized p.decls ps τ) {parts : List Ty} (hp : p.decls.shapeParts τ = some parts) :
    ∀ ρ ∈ parts, Sized p.decls ps ρ := by
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hp
  intro ρ hρ
  rcases parts_eq hS with ⟨hh, he⟩ | ⟨-, he⟩
  · rw [he] at hρ
    have hk : τ.kinded p.decls ps = true := by
      rcases hτ with h | ⟨_, rfl⟩ | ⟨_, -, rfl⟩
      · exact h
      all_goals cases hS
    left
    cases τ <;> simp only [Ty.sym, Sym.holds, Bool.false_eq_true] at hh
    case list τ | set τ =>
      cases List.mem_singleton.1 hρ
      simpa only [Ty.kinded] using hk
    case map κ υ =>
      simp only [Ty.kinded, Bool.and_eq_true] at hk
      simp only [Ty.inner, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact hk.1
      · exact hk.2
    case tuple τs => exact tysKinded_mem (τs := τs) (by simpa only [Ty.kinded] using hk) ρ hρ
  · rw [he] at hρ
    cases hd : declParts p.decls τ.sym with
    | none => rw [hd] at hρ; cases hρ
    | some d =>
      rw [hd] at hρ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hρ
      exact (declared hv hD hA hτ hd).sized σ hσ

/-- **An instance has the parts of its type, instantiated** (meta.shapes). -/
theorem parts_subst (hv : p.ValueParams) (hD : p.decls.WellFormed) (hA : p.decls.Arrays) {τ : Ty}
    (hτ : Sized p.decls ps τ) (hn : ∀ x, τ ≠ .param x) (s : TySubst) :
    p.decls.shapeParts (τ.substTys s) = (p.decls.shapeParts τ).map (List.map (Ty.substTys s)) := by
  obtain ⟨hsym, hinner⟩ := sym_subst s hn
  cases hS : τ.shape p.decls with
  | none =>
    have : (τ.substTys s).shape p.decls = none :=
      (bareSym_iff _).1 (hsym ▸ (bareSym_iff τ).2 hS)
    simp [Decls.shapeParts, hS, this]
  | some S =>
    obtain ⟨S', hS'⟩ : ∃ S', (τ.substTys s).shape p.decls = some S' := by
      cases h : (τ.substTys s).shape p.decls with
      | some S' => exact ⟨S', rfl⟩
      | none => rw [(bareSym_iff τ).1 (hsym ▸ (bareSym_iff _).2 h)] at hS; cases hS
    rw [shapeParts_of hS, shapeParts_of hS', Option.map_some, Option.some.injEq]
    rcases parts_eq hS with ⟨hh, he⟩ | ⟨hh, he⟩ <;> rcases parts_eq hS' with ⟨hh', he'⟩ | ⟨hh', he'⟩
    · rw [he, he', hinner]
    · rw [hsym, hh] at hh'; cases hh'
    · rw [hsym, hh] at hh'; cases hh'
    · rw [he, he', hsym, hinner]
      cases hd : declParts p.decls τ.sym with
      | none => rfl
      | some d =>
        have h := declared hv hD hA hτ hd
        simp only [Option.map_some, Option.getD_some, List.map_map]
        exact List.map_congr_left fun σ hσ => (Ty.substTys_zip_substTys (h.params σ hσ) h.length s).symm

end Stilt.Staging
