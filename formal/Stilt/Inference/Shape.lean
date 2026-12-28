import Stilt.Generics.Commute

/-!
# Types by constructor and parts

A type is its outermost constructor and the types it is applied to. `Ty.outer` is the first,
the type with `()` for each of its parts, and `Ty.kids` the second, in order. Unification
compares types this way, so its proofs need the cases of `Ty` once each, here: an instantiation
keeps the shape of every type that isn't a type parameter and instantiates its parts
(`Ty.outer_subst`, `Ty.kids_subst`), and two types of one shape with the same parts are one
(`Ty.eq_of_outer`).

An effect row belongs to the shape. No row of a well-formed type names a type parameter, and an
instantiation leaves rows as they are.
-/

namespace Stilt

/-- A type that isn't a type parameter. -/
def Ty.Built (τ : Ty) : Prop := ∀ T, τ ≠ .param T

/-- A type's outermost constructor: the type with `()` for each of its parts. -/
def Ty.outer : Ty → Ty
  | .record R τs => .record R (τs.map fun _ => .unit)
  | .variant V τs => .variant V (τs.map fun _ => .unit)
  | .list _ => .list .unit
  | .tuple τs => .tuple (τs.map fun _ => .unit)
  | .map _ _ => .map .unit .unit
  | .set _ => .set .unit
  | .fn ps _ ρ => .fn (ps.map fun p => (p.1, .unit)) .unit ρ
  | .view _ => .view .unit
  | .shared _ => .shared .unit
  | τ => τ

/-- The types that a type's outermost constructor is applied to, in order: a function type's
parameter types, then its result. -/
def Ty.kids : Ty → List Ty
  | .record _ τs | .variant _ τs | .tuple τs => τs
  | .list τ | .set τ | .view τ | .shared τ => [τ]
  | .map κ τ => [κ, τ]
  | .fn ps r _ => ps.map Prod.snd ++ [r]
  | _ => []

theorem Ty.outer_subst {τ : Ty} (h : τ.Built) (s : TySubst) : (τ.substTys s).outer = τ.outer := by
  cases τ <;> first
    | exact absurd rfl (h _)
    | simp [Ty.outer, Ty.substTys, substTyList_eq_map, substParamTys_eq_map, Function.comp_def]

theorem Ty.kids_subst {τ : Ty} (h : τ.Built) (s : TySubst) :
    (τ.substTys s).kids = τ.kids.map (Ty.substTys s) := by
  cases τ <;> first
    | exact absurd rfl (h _)
    | simp [Ty.kids, Ty.substTys, substTyList_eq_map, substParamTys_eq_map, Function.comp_def]

theorem Ty.Built.subst {τ : Ty} (h : τ.Built) (s : TySubst) : (τ.substTys s).Built := by
  cases τ <;> first
    | exact absurd rfl (h _)
    | exact fun _ => Ty.noConfusion

private theorem params_eq {ps qs : List (Mode × Ty)}
    (h₁ : ps.map (fun p => (p.1, Ty.unit)) = qs.map fun p => (p.1, Ty.unit))
    (h₂ : ps.map Prod.snd = qs.map Prod.snd) : ps = qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => simp at h₁
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true] at h₁ h₂
      rw [ih h₁.2 h₂.2, Prod.ext h₁.1 h₂.1]

/-- Two types with the same constructor and the same parts are one type. -/
theorem Ty.eq_of_outer {a b : Ty} (h₁ : a.outer = b.outer) (h₂ : a.kids = b.kids) : a = b := by
  cases a <;> cases b <;> simp only [Ty.outer, Ty.kids, reduceCtorEq, Ty.record.injEq,
    Ty.variant.injEq, Ty.fn.injEq, Ty.tuple.injEq, List.cons.injEq, and_true] at h₁ h₂ <;>
    first
    | rfl
    | exact h₁
    | rw [h₁.1, h₂]
    | rw [h₂.1, h₂.2]
    | rw [h₂]
    | skip
  rename_i ps r ρ qs s σ
  have hl : ps.length = qs.length := by simpa using congrArg List.length h₁.1
  obtain ⟨h₃, h₄⟩ := List.append_inj h₂ (by simpa using hl)
  rw [params_eq h₁.1 h₃, h₁.2.2, (List.cons.inj h₄).1]

/-- Types of one shape have as many parts. -/
theorem Ty.kids_length {a b : Ty} (h : a.outer = b.outer) : a.kids.length = b.kids.length := by
  cases a <;> cases b <;> simp only [Ty.outer, reduceCtorEq, Ty.record.injEq, Ty.variant.injEq,
    Ty.fn.injEq, Ty.tuple.injEq] at h <;> first
    | rfl
    | simpa [Ty.kids] using congrArg List.length h
    | simpa [Ty.kids] using congrArg List.length h.1
    | simpa [Ty.kids] using congrArg List.length h.2

/-- A type parameter's shape is its own alone. -/
theorem Ty.outer_param {τ : Ty} {T : Name} (h : τ.outer = .param T) : τ = .param T := by
  cases τ <;> simp_all [Ty.outer]

/-- The type parameters a type names are those of its parts. -/
theorem Ty.params_kids {τ : Ty} (h : τ.Built) : τ.params = τ.kids.flatMap Ty.params := by
  have hl : ∀ τs : List Ty, tysParams τs = τs.flatMap Ty.params := by
    intro τs
    induction τs with
    | nil => rfl
    | cons τ τs ih => simp [tysParams, ih]
  have hp : ∀ ps : List (Mode × Ty), paramTysParams ps = (ps.map Prod.snd).flatMap Ty.params := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [paramTysParams, ih]
  cases τ <;> first
    | exact absurd rfl (h _)
    | simp [Ty.params, Ty.kids, hl, hp]

/-! ## The weight of a type -/

mutual

/-- How many constructors a type holds. -/
def Ty.weight : Ty → Nat
  | .record _ τs | .variant _ τs | .tuple τs => tysWeight τs + 1
  | .list τ | .set τ | .view τ | .shared τ => τ.weight + 1
  | .map κ τ => κ.weight + τ.weight + 1
  | .fn ps r _ => paramsWeight ps + r.weight + 1
  | _ => 1

def tysWeight : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.weight + tysWeight τs

def paramsWeight : List (Mode × Ty) → Nat
  | [] => 0
  | (_, τ) :: ps => τ.weight + paramsWeight ps

end

theorem tysWeight_append (as bs : List Ty) : tysWeight (as ++ bs) = tysWeight as + tysWeight bs := by
  induction as with
  | nil => simp [tysWeight]
  | cons a as ih => simp [tysWeight, ih, Nat.add_assoc]

theorem Ty.weight_kids (τ : Ty) : τ.weight = tysWeight τ.kids + 1 := by
  have hp : ∀ ps : List (Mode × Ty), paramsWeight ps = tysWeight (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [paramsWeight, tysWeight, ih]
  cases τ <;> simp [Ty.weight, Ty.kids, tysWeight, tysWeight_append, hp]

theorem Ty.weight_mem {κ : Ty} : ∀ {τs : List Ty}, κ ∈ τs → κ.weight ≤ tysWeight τs
  | _ :: _, .head _ => by simp [tysWeight]
  | _ :: _, .tail _ h => by simp only [tysWeight]; have := Ty.weight_mem h; omega

/-- A fact of every type parameter, and of every other type when it holds of the type's parts,
holds of every type. -/
theorem Ty.byKids {P : Ty → Prop} (param : ∀ T, P (.param T))
    (built : ∀ τ : Ty, τ.Built → (∀ κ ∈ τ.kids, P κ) → P τ) (τ : Ty) : P τ := by
  generalize hn : τ.weight = n
  induction n using Nat.strongRecOn generalizing τ with
  | ind n ih =>
    by_cases h : ∃ T, τ = .param T
    · obtain ⟨T, rfl⟩ := h; exact param T
    · refine built τ (fun T hT => h ⟨T, hT⟩) fun κ hκ => ih κ.weight ?_ κ rfl
      have := Ty.weight_mem hκ
      have := τ.weight_kids
      omega

/-! ## Instantiations in sequence -/

/-- Two instantiations in sequence do what a third does when they do on each parameter. -/
theorem Ty.subst_subst {s s' t : TySubst} (τ : Ty)
    (h : ∀ T ∈ τ.params, ((Ty.param T).substTys s).substTys s' = (Ty.param T).substTys t) :
    (τ.substTys s).substTys s' = τ.substTys t := by
  induction τ using Ty.byKids with
  | param T => exact h T (by simp [Ty.params])
  | built τ hb ih =>
    refine Ty.eq_of_outer ?_ ?_
    · rw [Ty.outer_subst (hb.subst s), Ty.outer_subst hb, Ty.outer_subst hb]
    · rw [Ty.kids_subst (hb.subst s), Ty.kids_subst hb, Ty.kids_subst hb, List.map_map]
      refine List.map_congr_left fun κ hκ => ih κ hκ fun T hT => h T ?_
      rw [Ty.params_kids hb]
      exact List.mem_flatMap.2 ⟨κ, hκ, hT⟩

/-- Two instantiations agree on a type when they agree on its parameters. -/
theorem Ty.subst_congr {s t : TySubst} (τ : Ty)
    (h : ∀ T ∈ τ.params, (Ty.param T).substTys s = (Ty.param T).substTys t) :
    τ.substTys s = τ.substTys t := by
  have := Ty.subst_subst (s := []) (s' := s) (t := t) τ (by simpa using h)
  simpa using this

/-- The parameters that an instance names come from the types that its parameters are given. -/
theorem Ty.mem_params_subst {s : TySubst} {T : Name} (τ : Ty) :
    T ∈ (τ.substTys s).params ↔ ∃ U ∈ τ.params, T ∈ ((Ty.param U).substTys s).params := by
  induction τ using Ty.byKids with
  | param U => simp [Ty.params]
  | built τ hb ih =>
    rw [Ty.params_kids (hb.subst s), Ty.kids_subst hb, Ty.params_kids hb]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨κ, hκ, rfl⟩, hT⟩
      obtain ⟨U, hU, hT⟩ := (ih κ hκ).1 hT
      exact ⟨U, ⟨κ, hκ, hU⟩, hT⟩
    · rintro ⟨U, ⟨κ, hκ, hU⟩, hT⟩
      exact ⟨_, ⟨κ, hκ, rfl⟩, (ih κ hκ).2 ⟨U, hU, hT⟩⟩

theorem tysWeight_le {f : Ty → Ty} : ∀ {τs : List Ty} {κ : Ty} {n : Nat}, κ ∈ τs →
    n ≤ (f κ).weight → n ≤ tysWeight (τs.map f)
  | _ :: _, _, _, .head _, h => by simp only [List.map_cons, tysWeight]; omega
  | _ :: _, _, _, .tail _ hκ, h => by
    simp only [List.map_cons, tysWeight]; have := tysWeight_le hκ h; omega

/-- An instance of a type holds the types that its parameters are given. -/
theorem Ty.weight_subst {s : TySubst} {T : Name} (τ : Ty) (h : T ∈ τ.params) :
    ((Ty.param T).substTys s).weight ≤ (τ.substTys s).weight := by
  induction τ using Ty.byKids with
  | param U => simp only [Ty.params, List.mem_singleton] at h; rw [h]; exact Nat.le_refl _
  | built τ hb ih =>
    rw [Ty.params_kids hb] at h
    obtain ⟨κ, hκ, hT⟩ := List.mem_flatMap.1 h
    rw [(τ.substTys s).weight_kids, Ty.kids_subst hb]
    have := tysWeight_le (f := Ty.substTys s) hκ (ih κ hκ hT)
    omega

/-- No type contains itself (types.infinite-types): a type that names `T` and isn't `T` alone is
never what `T` stands for, whatever types its parameters are given. -/
theorem Ty.no_infinite {T : Name} {τ : Ty} (h : T ∈ τ.params) (hb : τ.Built) (s : TySubst) :
    (Ty.param T).substTys s ≠ τ.substTys s := by
  intro he
  rw [Ty.params_kids hb] at h
  obtain ⟨κ, hκ, hT⟩ := List.mem_flatMap.1 h
  have h₁ := tysWeight_le (f := Ty.substTys s) hκ (Ty.weight_subst (s := s) κ hT)
  have h₂ := (τ.substTys s).weight_kids
  rw [Ty.kids_subst hb, ← he] at h₂
  omega

end Stilt
