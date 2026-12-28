import Stilt.Theorems
import Stilt.Maps

/-!
# The minimal value of a type

A property's first case gives each parameter its type's minimal value, and shrinking replaces a
variant's value by it. It is defined through the depth of a type, the least nesting of tuples,
records and variants in one of its values (tests.minimal-values).

`within D n τ` computes whether a value of `τ` nests at most `n` deep, so the depth is the least
such `n` (`IsDepth`). The module proves that each type a property may have has exactly one
minimal value (`exists_minimal`, `Minimal.unique`). `Stilt.Recovery.Made` proves that this value
is of its type, and `Stilt.Recovery.Depth` proves that the depth is what the Reference says it is,
the least nesting of a value.

It leaves out the rule that a map's key type has `Eq` and `Hash`, which nothing here needs.
-/

namespace Stilt.Recovery

/-! ## What a type holds -/

/-- The type `σ` is a part of the type `τ`: an element, a field, a payload, or an element, key or
value type of a list or a map (tests.generable-types). -/
inductive PartOf (D : Decls) : Ty → Ty → Prop
  | tuple {τs σ} : σ ∈ τs → PartOf D (.tuple τs) σ
  | list {τ} : PartOf D (.list τ) τ
  | key {κ τ} : PartOf D (.map κ τ) κ
  | value {κ τ} : PartOf D (.map κ τ) τ
  | field {R args r f} : D.record? R = some r → f ∈ r.fieldsAt args → PartOf D (.record R args) f.2
  | payload {T args t c σ} :
      D.variant? T = some t → c ∈ t.ctorsAt args → σ ∈ c.2 → PartOf D (.variant T args) σ

/-- The type `σ` is `τ` or a type that `τ` holds, at any depth. -/
inductive Held (D : Decls) (τ : Ty) : Ty → Prop
  | self : Held D τ τ
  | part {σ ρ} : Held D τ σ → PartOf D σ ρ → Held D τ ρ

theorem Held.of_part {D : Decls} {τ σ ρ : Ty} (h : PartOf D τ σ) (h' : Held D σ ρ) : Held D τ ρ := by
  induction h' with
  | self => exact .part .self h
  | part _ hp ih => exact .part ih hp

/-- A type built from the scalar types with tuples, lists, maps, records and variant types. -/
def Built : Ty → Bool
  | .int _ | .float _ | .bool | .str | .unit | .tuple _ | .list _ | .map _ _ | .record _ _
  | .variant _ _ => true
  | _ => false

/-- A type that can be generated (tests.generable-types): every type it holds is built from the
scalar types and has values, and it holds finitely many.

Missing from tests.generable-types: that a map's key type implements `Eq` and `Hash`. -/
structure Generable (D : Decls) (τ : Ty) : Prop where
  built : ∀ σ, Held D τ σ → Built σ = true
  inhabited : ∀ σ, Held D τ σ → Ty.Inhabited D σ
  finite : ∃ l : List Ty, ∀ σ, Held D τ σ → σ ∈ l

theorem Generable.part {D : Decls} {τ σ : Ty} (h : Generable D τ) (hp : PartOf D τ σ) :
    Generable D σ :=
  ⟨fun ρ hρ => h.built ρ (.of_part hp hρ), fun ρ hρ => h.inhabited ρ (.of_part hp hρ),
    let ⟨l, hl⟩ := h.finite; ⟨l, fun ρ hρ => hl ρ (.of_part hp hρ)⟩⟩

/-! ## Depth -/

/-- Whether a type is of depth 0: a scalar type, a list type or a map type. -/
def flat : Ty → Bool
  | .int _ | .float _ | .bool | .str | .unit | .list _ | .map _ _ => true
  | _ => false

/-- Whether a value of the type nests tuples, records and variants at most `n` deep. -/
def within (D : Decls) : Nat → Ty → Bool
  | 0, τ => flat τ
  | n + 1, τ =>
    match τ with
    | .tuple τs => τs.all (within D n)
    | .record R args => (D.record? R).any fun r => (r.fieldsAt args).all fun f => within D n f.2
    | .variant T args =>
      (D.variant? T).any fun t => (t.ctorsAt args).any fun c => c.2.all (within D n)
    | τ => flat τ

theorem within_flat {D : Decls} {τ : Ty} (h : flat τ = true) : ∀ n, within D n τ = true
  | 0 => h
  | n + 1 => by cases τ <;> simp_all [flat, within]

theorem within_succ {D : Decls} : ∀ n τ, within D n τ = true → within D (n + 1) τ = true
  | 0, _, h => within_flat h _
  | n + 1, τ, h => by
    have ih := within_succ (D := D) n
    cases τ <;> simp only [within] at h ⊢ <;> try exact h
    case tuple τs =>
      rw [List.all_eq_true] at h ⊢
      exact fun σ hσ => ih σ (h σ hσ)
    case record R args =>
      rw [Option.any_eq_true] at h ⊢
      obtain ⟨r, hr, h⟩ := h
      rw [List.all_eq_true] at h
      exact ⟨r, hr, List.all_eq_true.2 fun f hf => ih _ (h f hf)⟩
    case variant T args =>
      rw [Option.any_eq_true] at h ⊢
      obtain ⟨t, ht, h⟩ := h
      rw [List.any_eq_true] at h
      obtain ⟨c, hc, h⟩ := h
      rw [List.all_eq_true] at h
      exact ⟨t, ht, List.any_eq_true.2 ⟨c, hc, List.all_eq_true.2 fun σ hσ => ih _ (h σ hσ)⟩⟩

theorem within_mono {D : Decls} {m n : Nat} (h : m ≤ n) {τ : Ty} (hm : within D m τ = true) :
    within D n τ = true := by
  induction h with
  | refl => exact hm
  | step _ ih => exact within_succ _ _ ih

/-- The depth of a type (tests.minimal-values). -/
def IsDepth (D : Decls) (τ : Ty) (d : Nat) : Prop :=
  within D d τ = true ∧ ∀ n, within D n τ = true → d ≤ n

theorem IsDepth.unique {D : Decls} {τ : Ty} {d e : Nat} (h : IsDepth D τ d) (h' : IsDepth D τ e) :
    d = e := Nat.le_antisymm (h.2 e h'.1) (h'.2 d h.1)

theorem exists_depth {D : Decls} {τ : Ty} : ∀ {n}, within D n τ = true → ∃ d, IsDepth D τ d := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    by_cases hm : ∃ m, m < n ∧ within D m τ = true
    · obtain ⟨m, hm, h'⟩ := hm
      exact ih m hm h'
    · refine ⟨n, h, fun m h' => ?_⟩
      by_cases hmn : m < n
      · exact absurd ⟨m, hmn, h'⟩ hm
      · omega

/-- Types with values, taken together, have values that nest at most some depth. -/
theorem bound_all {D : Decls} : ∀ τs : List Ty, (∀ τ ∈ τs, ∃ n, within D n τ = true) →
    ∃ n, ∀ τ ∈ τs, within D n τ = true
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | τ :: τs, h => by
    obtain ⟨m, hm⟩ := h τ List.mem_cons_self
    obtain ⟨n, hn⟩ := bound_all τs fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
    refine ⟨max m n, fun σ hσ => ?_⟩
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact within_mono (Nat.le_max_left _ _) hm
    · exact within_mono (Nat.le_max_right _ _) (hn σ hσ)

/-- **Every type with values that a property may have has a depth**: so its minimal value is
finite (tests.minimal-values). -/
theorem exists_within {D : Decls} {τ : Ty} (h : Ty.Inhabited D τ)
    (hb : ∀ σ, Held D τ σ → Built σ = true) : ∃ n, within D n τ = true := by
  induction h with
  | int | float | bool | str | unit | list | map => exact ⟨0, rfl⟩
  | set | view | shared | param | fn => exact absurd (hb _ .self) (by simp [Built])
  | @tuple τs _ ih =>
    obtain ⟨n, hn⟩ := bound_all τs fun σ hσ => ih σ hσ fun ρ hρ => hb ρ (.of_part (.tuple hσ) hρ)
    exact ⟨n + 1, List.all_eq_true.2 hn⟩
  | @record R args r hR _ _ ih =>
    obtain ⟨n, hn⟩ := bound_all ((r.fieldsAt args).map Prod.snd) (by
      intro σ hσ
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
      exact ih f hf fun ρ hρ => hb ρ (.of_part (.field hR hf) hρ))
    refine ⟨n + 1, ?_⟩
    simp only [within, hR, Option.any_some, List.all_eq_true]
    exact fun f hf => hn f.2 (List.mem_map_of_mem hf)
  | @variant T args t c hT _ hc _ ih =>
    obtain ⟨n, hn⟩ := bound_all c.2 fun σ hσ => ih σ hσ fun ρ hρ => hb ρ (.of_part (.payload hT hc hσ) hρ)
    refine ⟨n + 1, ?_⟩
    simp only [within, hT, Option.any_some, List.any_eq_true]
    exact ⟨c, hc, List.all_eq_true.2 hn⟩

/-! ## Minimal values -/

/-- The value `0.0` of a float type. -/
def zeroFloat : FloatTy → FloatVal
  | .f32 => .f32 0
  | .f64 => .f64 0

theorem zeroFloat_type (k : FloatTy) : (zeroFloat k).type = k := by cases k <;> rfl

mutual

/-- The minimal value of a type (tests.minimal-values). A variant type's is of its first variant
whose payload types all have the least depth possible, one less than its own. -/
inductive Minimal (D : Decls) : Ty → Value → Prop
  | int {k} : Minimal D (.int k) (.int 0)
  | float {k} : Minimal D (.float k) (.float (zeroFloat k))
  | bool : Minimal D .bool (.bool false)
  | str : Minimal D .str (.str "")
  | unit : Minimal D .unit .unit
  | list {τ} : Minimal D (.list τ) (.list [])
  | map {κ τ} : Minimal D (.map κ τ) (.mapOf [] none)
  | tuple {τs vs} : MinimalAll D τs vs → Minimal D (.tuple τs) (.tuple vs)
  | record {R args r vs} :
      D.record? R = some r → MinimalAll D ((r.fieldsAt args).map Prod.snd) vs →
      Minimal D (.record R args) (.record R (((r.fieldsAt args).map Prod.fst).zip vs))
  | variant {T args t d before C σs after vs} :
      D.variant? T = some t → IsDepth D (.variant T args) (d + 1) →
      t.ctorsAt args = before ++ (C, σs) :: after →
      (∀ c ∈ before, c.2.all (within D d) = false) → σs.all (within D d) = true →
      MinimalAll D σs vs → Minimal D (.variant T args) (.variant T C vs)

/-- The minimal values of types. -/
inductive MinimalAll (D : Decls) : List Ty → List Value → Prop
  | nil : MinimalAll D [] []
  | cons {τ τs v vs} : Minimal D τ v → MinimalAll D τs vs → MinimalAll D (τ :: τs) (v :: vs)

end

/-- Fields are typed as the values at their positions are. -/
theorem fields_typed {D : Decls} : ∀ {fs : List (Name × Ty)} {vs : List Value},
    ValuesHaveTypes D vs (fs.map Prod.snd) →
      FieldValuesHaveTypes D ((fs.map Prod.fst).zip vs) fs
  | [], _, h => by cases h; exact .nil
  | (f, τ) :: fs, _, h => by
    cases h with
    | cons h hs => exact .cons h (fields_typed hs)

/-- The first variant whose payloads fit, with those before it. -/
theorem first_variant {p : Name × List Ty → Bool} : ∀ {l : List (Name × List Ty)},
    l.any p = true → ∃ before c after, l = before ++ c :: after ∧
      (∀ b ∈ before, p b = false) ∧ p c = true
  | [], h => by simp at h
  | c :: l, h => by
    cases hc : p c with
    | true => exact ⟨[], c, l, rfl, fun _ h => absurd h List.not_mem_nil, hc⟩
    | false =>
      simp only [List.any_cons, hc, Bool.false_or] at h
      obtain ⟨b, c', a, rfl, h1, h2⟩ := first_variant h
      refine ⟨c :: b, c', a, rfl, fun d hd => ?_, h2⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact h1 d hd

theorem first_unique {p : Name × List Ty → Bool} : ∀ {b b' a a' : List (Name × List Ty)}
    {c c' : Name × List Ty}, b ++ c :: a = b' ++ c' :: a' → (∀ x ∈ b, p x = false) →
      (∀ x ∈ b', p x = false) → p c = true → p c' = true → c = c'
  | [], [], _, _, _, _, e, _, _, _, _ => (List.cons.inj e).1
  | [], x :: b', _, _, _, _, e, _, h2, h3, _ => by
    rw [show _ = x from (List.cons.inj e).1, h2 x List.mem_cons_self] at h3; cases h3
  | y :: b, [], _, _, _, _, e, h1, _, _, h4 => by
    rw [show _ = y from (List.cons.inj e).1.symm, h1 y List.mem_cons_self] at h4; cases h4
  | y :: b, x :: b', _, _, _, _, e, h1, h2, h3, h4 =>
    first_unique (List.cons.inj e).2 (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) h3 h4

theorem minimalAll_of {D : Decls} : ∀ {τs : List Ty}, (∀ τ ∈ τs, ∃ v, Minimal D τ v) →
    ∃ vs, MinimalAll D τs vs
  | [], _ => ⟨[], .nil⟩
  | τ :: τs, h => by
    obtain ⟨v, hv⟩ := h τ List.mem_cons_self
    obtain ⟨vs, hvs⟩ := minimalAll_of fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
    exact ⟨v :: vs, .cons hv hvs⟩

theorem minimal_within {D : Decls} : ∀ n τ, within D n τ = true → ∃ v, Minimal D τ v := by
  intro n
  induction n with
  | zero =>
    intro τ h
    cases τ <;> simp only [within, flat, Bool.false_eq_true] at h
    all_goals exact ⟨_, by constructor⟩
  | succ n ih =>
    intro τ h
    cases τ <;> simp only [within, flat, Bool.false_eq_true] at h
    case tuple τs =>
      obtain ⟨vs, hvs⟩ := minimalAll_of fun σ hσ => ih σ (List.all_eq_true.1 h σ hσ)
      exact ⟨_, .tuple hvs⟩
    case record R args =>
      obtain ⟨r, hr, h⟩ := (Option.any_eq_true ..).1 h
      obtain ⟨vs, hvs⟩ := minimalAll_of (τs := (r.fieldsAt args).map Prod.snd) fun σ hσ => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
        exact ih _ (List.all_eq_true.1 h f hf)
      exact ⟨_, .record hr hvs⟩
    case variant T args =>
      have hw : within D (n + 1) (.variant T args) = true := h
      obtain ⟨d, hd⟩ := exists_depth hw
      cases d with
      | zero => exact absurd hd.1 (by simp [within, flat])
      | succ d =>
        have hdn := hd.2 _ hw
        obtain ⟨t, ht, h⟩ := (Option.any_eq_true ..).1 (show (D.variant? T).any _ = true from hd.1)
        obtain ⟨b, ⟨C, σs⟩, a, he, h1, h2⟩ := first_variant h
        obtain ⟨vs, hvs⟩ := minimalAll_of fun σ hσ =>
          ih σ (within_mono (by omega) (List.all_eq_true.1 h2 σ hσ))
        exact ⟨_, .variant ht hd he h1 h2 hvs⟩
    all_goals exact ⟨_, by constructor⟩

/-- **Each type that can be generated has a minimal value**, which is finite as every value is
(tests.minimal-values). -/
theorem exists_minimal {D : Decls} {τ : Ty} (h : Generable D τ) : ∃ v, Minimal D τ v :=
  let ⟨n, hn⟩ := exists_within (h.inhabited τ .self) h.built
  minimal_within n τ hn

mutual

/-- A type has one minimal value. -/
theorem Minimal.unique {D : Decls} : ∀ {τ v w}, Minimal D τ v → Minimal D τ w → v = w
  | _, _, _, .int, .int | _, _, _, .float, .float | _, _, _, .bool, .bool | _, _, _, .str, .str
  | _, _, _, .unit, .unit | _, _, _, .list, .list | _, _, _, .map, .map => rfl
  | _, _, _, .tuple h, .tuple h' => by rw [h.unique h']
  | _, _, _, .record hr h, .record hr' h' => by
    cases hr.symm.trans hr'
    rw [h.unique h']
  | _, _, _, .variant (d := d) ht hd he hb ha h, .variant ht' hd' he' hb' ha' h' => by
    cases ht.symm.trans ht'
    cases hd.unique hd'
    cases first_unique (p := fun c => c.2.all (within D d)) (he.symm.trans he') hb hb' ha ha'
    rw [h.unique h']

theorem MinimalAll.unique {D : Decls} : ∀ {τs vs ws}, MinimalAll D τs vs → MinimalAll D τs ws →
    vs = ws
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [h.unique h', hs.unique hs']

end

theorem IntTy.contains_zero (k : IntTy) : k.Contains 0 := by cases k <;> decide

/-- Variant names are distinct in each declared type. -/
def CtorNames (D : Decls) : Prop := ∀ T t, D.variant? T = some t → (t.ctors.map Prod.fst).Nodup

theorem lookup_ctor {D : Decls} (hD : CtorNames D) {T : Name} {t : VariantDecl}
    (ht : D.variant? T = some t) {args : List Ty} {c : Name × List Ty} (hc : c ∈ t.ctorsAt args) :
    (t.ctorsAt args).lookup c.1 = some c.2 := by
  have hn : ((t.ctorsAt args).map Prod.fst).Nodup := by
    simpa [VariantDecl.ctorsAt, Function.comp_def] using hD T t ht
  generalize t.ctorsAt args = l at hc hn
  induction l with
  | nil => cases hc
  | cons d l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨C, σs⟩ := c
      simp
    · have hne : (c.1 == d.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        exact hn.1 (h ▸ List.mem_map_of_mem hc)
      rw [List.lookup_cons, hne]
      exact ih hc hn.2

end Stilt.Recovery
