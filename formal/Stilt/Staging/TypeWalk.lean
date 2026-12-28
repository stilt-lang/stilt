import Stilt.Staging.TypeHeads
import Stilt.Staging.WalkEnds

/-!
# The walk of a reflected type, over the types of the calculus
-/

namespace Stilt.Staging

open Recovery.Growth

variable {C : Type} [DecidableEq C] {K : Classing C} {D : Decls}

/-! ## The parts of a type are what its head holds -/

/-- A shape's parts are the arguments of a type that holds them, and the types of the declaration
at the arguments for one that a declaration gives (meta.shapes). -/
theorem parts_eq {τ : Ty} {S : Shape} (h : τ.shape D = some S) :
    (τ.sym.holds = true ∧ S.parts = τ.inner) ∨ (τ.sym.holds = false ∧
      S.parts = ((declParts D τ.sym).map fun d => d.2.map (Ty.substTys (d.1.zip τ.inner))).getD []) := by
  cases τ with
  | record R as =>
    refine .inr ⟨rfl, ?_⟩
    simp only [Ty.shape] at h
    cases hr : D.record? R with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      simp only [Option.bind_some, recordShape] at h
      simp only [Ty.sym, declParts, hr, Option.bind_some, Ty.inner]
      split at h
      · rename_i ha
        split at h
        · rename_i e n hf hn
          cases h
          simp only [ha, ite_true, hf, hn, Option.map_some, Option.getD_some, List.map_cons, List.map_nil,
            Shape.parts, List.zip_nil_left]
          rw [Ty.substTys_eq_self [] e fun _ _ => rfl]
        · cases h
      · rename_i ha
        cases h
        simp only [ha, Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some, Shape.parts,
          RecordDecl.fieldsAt, RecordDecl.typeArgs, List.map_map]
        rfl
  | variant T as =>
    refine .inr ⟨rfl, ?_⟩
    simp only [Ty.shape] at h
    cases ht : D.variant? T with
    | none => rw [ht] at h; cases h
    | some t =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [Ty.sym, declParts, ht, Option.map_some, Option.getD_some, Ty.inner]
      have plain : (Shape.variants t.name (t.ctorsAt as)).parts =
          (t.ctors.flatMap Prod.snd).map (Ty.substTys (t.typeParams.zip as)) := by
        simp only [Shape.parts, VariantDecl.ctorsAt, VariantDecl.typeArgs, List.flatMap_map,
          List.map_flatMap]
        rfl
      unfold variantShape
      split
      · rename_i e
        split
        · rename_i hn
          simp [hn, Shape.parts, Ty.substTys]
        · rename_i hn
          simp only [List.length_cons, List.length_nil, hn, and_false, ite_false]
          exact plain
      · rename_i hne
        have : ¬as.length = 1 := fun hl => by
          obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hl
          exact hne e rfl
        simp only [this, false_and, ite_false]
        exact plain
  | list | set | map | tuple => cases h; exact .inl ⟨rfl, rfl⟩
  | int | float | bool | str | unit => cases h; exact .inr ⟨rfl, rfl⟩
  | _ => cases h

/-- The symbols that the declarations write their types with. -/
def _root_.Stilt.Decls.syms (D : Decls) : List Sym :=
  (D.records.flatMap fun r => r.fields.flatMap fun f => f.2.syms ++ f.2.inner.flatMap Ty.syms) ++
    (D.variants.flatMap fun t => t.ctors.flatMap fun c => c.2.flatMap Ty.syms) ++ [.param "T"]

/-- The types that a declaration's parts are written as have the symbols of the declarations. -/
theorem declParts_syms {s : Sym} {d : List Name × List Ty} (h : declParts D s = some d) :
    ∀ τ ∈ d.2, ∀ c ∈ τ.syms, c ∈ D.syms := by
  intro τ hτ c hc
  unfold Decls.syms
  cases s with
  | record R n =>
    simp only [declParts, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr := List.mem_of_find?_eq_some hr
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, ?_⟩))
    split at h
    · split at h
      · rename_i e _ hf _
        cases h
        rw [List.mem_singleton.1 hτ] at hc
        rw [hf]
        simp [Ty.inner, hc]
      · cases h
    · cases h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hτ
      exact List.mem_flatMap.2 ⟨f, hf, List.mem_append_left _ hc⟩
  | variant T n =>
    simp only [declParts, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    have ht := List.mem_of_find?_eq_some ht
    split at h
    · cases h
      rw [List.mem_singleton.1 hτ] at hc
      exact List.mem_append_right _ (by simpa [syms_eq, Ty.sym, Ty.inner] using hc)
    · cases h
      obtain ⟨k, hk, hτ⟩ := List.mem_flatMap.1 hτ
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht,
        List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨τ, hτ, hc⟩⟩⟩))
  | _ => cases h

/-- A type's parts are written with the symbols of the type and of the declarations. -/
theorem parts_syms {τ ρ : Ty} {S : Shape} (h : τ.shape D = some S) (hρ : ρ ∈ S.parts) :
    ∀ c ∈ ρ.syms, c ∈ τ.syms ∨ c ∈ D.syms := by
  intro c hc
  rcases parts_eq h with ⟨-, hp⟩ | ⟨-, hp⟩
  · rw [hp] at hρ; exact .inl (syms_arg hρ c hc)
  · rw [hp] at hρ
    cases hd : declParts D τ.sym with
    | none => rw [hd] at hρ; cases hρ
    | some d =>
      rw [hd] at hρ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hρ
      rcases syms_subst c hc with hc | ⟨x, υ, hx, hc⟩
      · exact .inr (declParts_syms hd σ hσ c hc)
      · exact .inl (syms_arg (List.mem_of_lookup_zip hx) c hc)

theorem getElem?_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    l[l.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-- **What a type's shape gives is what its head holds** (meta.shapes, tests.growth-test). -/
theorem parts_code {L : List (Label C)} {τ : Ty} {S : Shape} (h : τ.shape D = some S)
    (hL : K.label τ ∈ L) : S.parts.map (K.code L) =
      children (K.heads D L) (L.idxOf (K.label τ)) (τ.inner.map (K.code L)) := by
  have hf : (K.heads D L).fields (L.idxOf (K.label τ)) = K.fields D L (K.label τ) := by
    simp only [Classing.heads, getElem?_idxOf hL, Option.map_some, Option.getD_some]
  unfold children
  rw [hf, Classing.fields]
  rcases parts_eq h with ⟨hh, hp⟩ | ⟨hh, hp⟩
  · simp [Classing.label, hh, hp]
  · simp only [Classing.label, hh, Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some, hp]
    cases declParts D τ.sym with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.getD_some, substAll_map, List.map_map]
      refine List.map_congr_left fun σ _ => ?_
      exact congrArg Prod.snd (code_instance (K := K) (L := L) d.1 τ.inner σ)

/-- Whether a symbol is of types without a shape (meta.types-without-shape). -/
def bareSym (D : Decls) : Sym → Bool
  | .record R n => (declParts D (.record R n)).isNone
  | .variant T n => (declParts D (.variant T n)).isNone
  | .never | .param _ | .fn .. | .view | .shared | .value _ => true
  | _ => false

theorem bareSym_iff (τ : Ty) : bareSym D τ.sym = true ↔ τ.shape D = none := by
  cases τ with
  | record R as =>
    simp only [Ty.sym, bareSym, declParts, Ty.shape]
    cases D.record? R with
    | none => simp
    | some r =>
      simp only [Option.bind_some, recordShape]
      split
      · split
        · rename_i hf hn; simp [hf, hn]
        · rename_i h
          split
          · rename_i hf hn; exact absurd hn (h _ _ _ hf)
          · simp
      · simp
  | variant T as => simp [Ty.sym, bareSym, declParts, Ty.shape]
  | _ => simp [Ty.sym, bareSym, Ty.shape]

/-! ## The heads of a walk -/

section

variable (K D) (closed : Label C → Bool) (S : List Sym)

/-- The heads whose types have an impl of a guard, whatever their arguments of those classes. -/
def closedAt (h : Nat) : Bool := ((K.labels S)[h]?.map closed).getD false

/-- The heads of types without a shape. -/
def bareAt (h : Nat) : Bool := ((K.labels S)[h]?.map fun l => bareSym D l.1).getD false

/-- The declarations as heads, those with an impl of a guard left without fields. -/
def shutHeads : Heads := shut (K.heads D (K.labels S)) (closedAt K closed S)

/-- The place of a type's label among the heads. -/
def headOf (τ : Ty) : Nat := (K.labels S).idxOf (K.label τ)

/-- A type is written with the symbols `S`. -/
def In (τ : Ty) : Prop := ∀ s ∈ τ.syms, s ∈ S

end

variable {closed : Label C → Bool} {S : List Sym}

theorem In.parts (hS : ∀ s ∈ D.syms, s ∈ S) {τ ρ : Ty} (h : In S τ) {Sh : Shape} (hs : τ.shape D = some Sh)
    (hρ : ρ ∈ Sh.parts) : In S ρ := fun c hc => (parts_syms hs hρ c hc).elim (h c) (hS c)

theorem headFields {τ : Ty} (h : In S τ) :
    (K.heads D (K.labels S)).fields (headOf K S τ) = K.fields D (K.labels S) (K.label τ) := by
  simp only [Classing.heads, headOf, getElem?_idxOf (label_mem h), Option.map_some, Option.getD_some]

theorem closed_head {τ : Ty} (h : In S τ) : closedAt K closed S (headOf K S τ) = closed (K.label τ) := by
  simp only [closedAt, headOf, getElem?_idxOf (label_mem h), Option.map_some, Option.getD_some]

theorem bare_head {τ : Ty} (h : In S τ) : bareAt K D S (headOf K S τ) = bareSym D τ.sym := by
  simp only [bareAt, headOf, getElem?_idxOf (label_mem h), Option.map_some, Option.getD_some]
  rfl

/-- A type of the calculus is written with the heads that there are, each with its arguments. -/
theorem code_fine {τ : Ty} (h : In S τ) : Fine (K.heads D (K.labels S)) 0 (K.code (K.labels S) τ) := by
  induction τ using Ty.byArgs with
  | h τ ih =>
    rw [code_eq]
    refine .app (List.idxOf_lt_length_of_mem (label_mem h)) ?_ fun a ha => ?_
    · simp only [Classing.heads, getElem?_idxOf (label_mem h), Option.map_some, Option.getD_some,
        List.length_map, inner_length]
      rfl
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ha
      exact ih σ hσ fun c hc => h c (syms_arg hσ c hc)

end Stilt.Staging
