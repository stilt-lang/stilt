import Stilt.Coverage.Algorithm

/-!
# What a constructor's rows match

The step of the algorithm on one constructor, of values alone. `spec` replaces a pattern of the
first column by patterns for the fields of a constructor, and a value that the constructor built
matches a row exactly when its fields match the new one (`spec_matches`). So a constructor's rows
lose nothing and add nothing, whatever the patterns: variants, records, tuples, literals, and
lists of one length, or longer than every pattern of the column tells apart (`Splitter`).
-/

namespace Stilt.Coverage

mutual

/-- A pattern fits the type of the values it is matched against (patterns.pattern-types): its
constructor is one of the type's, and its parts fit the types of the constructor's fields. -/
inductive Pat.Fits (D : Decls) : Pat → Ty → Prop
  | wild {τ : Ty} : Pat.Fits D .wild τ
  | ctor {c : Ctor} {ps : List Pat} {τ : Ty} {us : List Ty} :
      HasCtor D τ c us → FitsAll D ps us → Pat.Fits D (.ctor c ps) τ
  | «prefix» {ps : List Pat} {σ : Ty} :
      FitsAll D ps (List.replicate ps.length σ) → Pat.Fits D (.prefix ps) (.list σ)
  | or {p q : Pat} {τ : Ty} : Pat.Fits D p τ → Pat.Fits D q τ → Pat.Fits D (.or p q) τ

/-- Patterns fit types position by position. -/
inductive FitsAll (D : Decls) : List Pat → List Ty → Prop
  | nil : FitsAll D [] []
  | cons {p : Pat} {ps : List Pat} {τ : Ty} {τs : List Ty} :
      Pat.Fits D p τ → FitsAll D ps τs → FitsAll D (p :: ps) (τ :: τs)

end

variable {D : Decls}

theorem FitsAll.length : ∀ {ps : List Pat} {τs : List Ty}, FitsAll D ps τs → ps.length = τs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [FitsAll.length h]

theorem FitsAll.append : ∀ {ps qs : List Pat} {τs σs : List Ty}, FitsAll D ps τs →
    FitsAll D qs σs → FitsAll D (ps ++ qs) (τs ++ σs)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hp hps, h => .cons hp (FitsAll.append hps h)

theorem fitsAll_wilds : ∀ τs : List Ty, FitsAll D (wilds τs.length) τs
  | [] => .nil
  | _ :: τs => by
    rw [List.length_cons, wilds, List.replicate_succ]
    exact .cons .wild (fitsAll_wilds τs)

/-! ## Alternatives -/

def Pat.isOr : Pat → Bool
  | .or _ _ => true
  | _ => false

theorem Pat.alts_matches (v : Value) : ∀ p : Pat,
    p.matches v = true ↔ ∃ a ∈ p.alts, a.matches v = true
  | .or p q => by
    simp only [Pat.matches, Bool.or_eq_true, Pat.alts, List.mem_append, or_and_right, exists_or,
      Pat.alts_matches v p, Pat.alts_matches v q]
  | .wild | .ctor _ _ | .prefix _ | .other _ => by simp [Pat.alts]

theorem Pat.Fits.alts : ∀ {p : Pat} {τ : Ty}, p.Fits D τ →
    ∀ a ∈ p.alts, a.Fits D τ ∧ a.isOr = false
  | .or p q, _, .or hp hq, a, ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact Pat.Fits.alts hp a ha
    · exact Pat.Fits.alts hq a ha
  | .wild, _, h, a, ha | .ctor _ _, _, h, a, ha | .prefix _, _, h, a, ha => by
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨h, rfl⟩

theorem mem_expand {rows : List (List Pat)} {r : List Pat} :
    r ∈ expand rows ↔ (r = [] ∧ [] ∈ rows) ∨
      ∃ p rest, p :: rest ∈ rows ∧ ∃ a ∈ p.alts, r = a :: rest := by
  simp only [expand, List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', h⟩
    cases r' with
    | nil => exact .inl ⟨by simpa using h, hr'⟩
    | cons p rest =>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨p, rest, hr', a, ha, rfl⟩
  · rintro (⟨rfl, h⟩ | ⟨p, rest, h, a, ha, rfl⟩)
    · exact ⟨[], h, by simp⟩
    · exact ⟨p :: rest, h, List.mem_map.2 ⟨a, ha, rfl⟩⟩

/-- The rows, one for each alternative, match what the rows did. -/
theorem expand_matches {rows : List (List Pat)} {vs : List Value} :
    (∃ r ∈ expand rows, matchesAll r vs = true) ↔ ∃ r ∈ rows, matchesAll r vs = true := by
  constructor
  · rintro ⟨r, hr, hm⟩
    rcases mem_expand.1 hr with ⟨rfl, h⟩ | ⟨p, rest, h, a, ha, rfl⟩
    · exact ⟨[], h, hm⟩
    · cases vs with
      | nil => simp [matchesAll] at hm
      | cons v vs =>
        simp only [matchesAll, Bool.and_eq_true] at hm
        exact ⟨p :: rest, h, by simp [matchesAll, (p.alts_matches v).2 ⟨a, ha, hm.1⟩, hm.2]⟩
  · rintro ⟨r, hr, hm⟩
    cases r with
    | nil => exact ⟨[], mem_expand.2 (.inl ⟨rfl, hr⟩), hm⟩
    | cons p rest =>
      cases vs with
      | nil => simp [matchesAll] at hm
      | cons v vs =>
        simp only [matchesAll, Bool.and_eq_true] at hm
        obtain ⟨a, ha, hav⟩ := (p.alts_matches v).1 hm.1
        exact ⟨a :: rest, mem_expand.2 (.inr ⟨p, rest, hr, a, ha, rfl⟩), by
          simp [matchesAll, hav, hm.2]⟩

/-- Rows that fit types, one or more, each begin with a pattern of the first. -/
def RowsFit (D : Decls) (rows : List (List Pat)) (τs : List Ty) : Prop := ∀ r ∈ rows, FitsAll D r τs

/-- Rows whose first patterns hold no alternatives. -/
def Flat (rows : List (List Pat)) : Prop := ∀ p rest, p :: rest ∈ rows → p.isOr = false

theorem RowsFit.expand {rows : List (List Pat)} {τs : List Ty} (h : RowsFit D rows τs) :
    RowsFit D (expand rows) τs ∧ Flat (expand rows) := by
  constructor
  · intro r hr
    rcases mem_expand.1 hr with ⟨rfl, h'⟩ | ⟨p, rest, h', a, ha, rfl⟩
    · exact h _ h'
    · cases h _ h' with
      | cons hp hrest => exact .cons (hp.alts a ha).1 hrest
  · intro q rest hr
    rcases mem_expand.1 hr with ⟨h, _⟩ | ⟨p, rest', h', a, ha, he⟩
    · exact nomatch h
    · cases he
      cases h _ h' with
      | cons hp _ => exact (hp.alts _ ha).2

/-! ## Values of a constructor -/

/-- Values of types, position by position. -/
inductive All (V : Value → Ty → Prop) : List Value → List Ty → Prop
  | nil : All V [] []
  | cons {v : Value} {τ : Ty} {vs : List Value} {τs : List Ty} :
      V v τ → All V vs τs → All V (v :: vs) (τ :: τs)

section

variable {V : Value → Ty → Prop}

theorem All.length : ∀ {vs : List Value} {τs : List Ty}, All V vs τs → vs.length = τs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [All.length h]

theorem All.append : ∀ {vs ws : List Value} {τs σs : List Ty}, All V vs τs → All V ws σs →
    All V (vs ++ ws) (τs ++ σs)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hv hvs, h => .cons hv (All.append hvs h)

theorem All.split : ∀ {us τs : List Ty} {xs : List Value}, All V xs (us ++ τs) →
    ∃ ws vs, xs = ws ++ vs ∧ All V ws us ∧ All V vs τs
  | [], _, xs, h => ⟨[], xs, rfl, .nil, h⟩
  | _ :: us, τs, _, .cons hv h => by
    obtain ⟨ws, vs, rfl, hw, hvs⟩ := All.split (us := us) (τs := τs) h
    exact ⟨_ :: ws, vs, rfl, .cons hv hw, hvs⟩

theorem all_replicate {σ : Ty} : ∀ {n : Nat} {vs : List Value},
    All V vs (List.replicate n σ) ↔ vs.length = n ∧ ∀ v ∈ vs, V v σ
  | 0, vs => by
    constructor
    · intro h; cases h; simp
    · rintro ⟨h, _⟩; rw [List.length_eq_zero_iff.1 h]; exact .nil
  | n + 1, vs => by
    rw [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | cons hv h =>
        obtain ⟨hl, hall⟩ := all_replicate.1 h
        exact ⟨by simp [hl], fun w hw => (List.mem_cons.1 hw).elim (· ▸ hv) (hall w)⟩
    · rintro ⟨hl, hall⟩
      cases vs with
      | nil => exact nomatch hl
      | cons v vs =>
        exact .cons (hall v List.mem_cons_self) (all_replicate.2
          ⟨by simpa using hl, fun w hw => hall w (List.mem_cons_of_mem _ hw)⟩)

end

/-- What the algorithm asks of `V v τ`, "the value `v` has the type `τ`": a value of a type has
fields of the types of the constructor that built it, was built by one of the constructors that
the type lists, and is a list when its type is a list's. -/
structure Reads (D : Decls) (V : Value → Ty → Prop) : Prop where
  opened : ∀ {v : Value} {τ : Ty} {c : Ctor} {us : List Ty} {ws : List Value},
    V v τ → HasCtor D τ c us → c.opens v = some ws → All V ws us
  shaped : ∀ {v : Value} {τ : Ty} {cs : List (Ctor × List Ty)},
    V v τ → ctorsOf D τ = some cs → ∃ c ∈ cs, ∃ ws, c.1.opens v = some ws
  list : ∀ {v : Value} {σ : Ty}, V v (.list σ) → ∃ vs, v = .list vs ∧ ∀ w ∈ vs, V w σ

/-- Two constructors of a type never build the same value. -/
theorem HasCtor.disjoint {τ : Ty} {c c' : Ctor} {us us' : List Ty} {v : Value} {ws : List Value}
    (h : HasCtor D τ c us) (h' : HasCtor D τ c' us') (ho : c.opens v = some ws) (hne : c' ≠ c) :
    c'.opens v = none := by
  cases h <;> cases h'
  case record.record h₁ _ _ h₂ _ => exact absurd (by rw [Option.some.inj (h₁.symm.trans h₂)]) hne
  case tuple.tuple => exact absurd rfl hne
  case unit.unit => exact absurd rfl hne
  all_goals
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho ⊢
    split at ho
    · subst_vars
      split
      · subst_vars; exact absurd rfl hne
      · rfl
    · exact nomatch ho

/-- `c` splits a column of the type `τ` into columns of the types `us`: a constructor of the
type, or the lists of at least `n` elements. -/
inductive Splitter (D : Decls) : Ty → Ctor → List Ty → Prop
  | ctor {τ : Ty} {c : Ctor} {us : List Ty} : HasCtor D τ c us → Splitter D τ c us
  | long {σ : Ty} {n : Nat} : Splitter D (.list σ) (.atLeast n) (List.replicate n σ)

theorem Splitter.fieldsOf {τ : Ty} {c : Ctor} {us : List Ty} (h : Splitter D τ c us) :
    fieldsOf D τ c = us := by
  cases h with
  | ctor h => exact h.fieldsOf
  | long => rfl

theorem HasCtor.types {τ : Ty} {c : Ctor} {us us' : List Ty} (h : HasCtor D τ c us)
    (h' : HasCtor D τ c us') : us = us' := h.fieldsOf.symm.trans h'.fieldsOf

/-- The patterns for a constructor's fields fit the fields' types. -/
theorem Splitter.head_fits {τ : Ty} {c : Ctor} {us : List Ty} (h : Splitter D τ c us) {p : Pat}
    (hp : p.Fits D τ) {ps : List Pat} (hs : specHead c us.length p = some ps) : FitsAll D ps us := by
  cases hp with
  | wild =>
    simp only [specHead, Option.some.injEq] at hs
    subst hs; exact fitsAll_wilds us
  | ctor hc hps =>
    simp only [specHead] at hs
    split at hs <;> cases hs
    rename_i he
    subst he
    cases h with
    | ctor h => rwa [h.types hc]
    | long => cases hc
  | @«prefix» ps' σ hps =>
    simp only [specHead] at hs
    split at hs <;> cases hs
    rename_i hle
    have hus : us = List.replicate us.length σ := by
      cases h with
      | ctor h => cases h; simp
      | long => simp
    have : us = List.replicate ps'.length σ ++ List.replicate (us.length - ps'.length) σ := by
      rw [List.replicate_append_replicate, Nat.add_sub_cancel' hle]; exact hus
    rw [this]
    refine hps.append ?_
    have := fitsAll_wilds (D := D) (List.replicate (us.length - ps'.length) σ)
    rw [List.length_replicate] at this
    simpa using this
  | or => exact nomatch hs

theorem Splitter.rows_fit {τ : Ty} {τs : List Ty} {c : Ctor} {us : List Ty} (h : Splitter D τ c us)
    {rows : List (List Pat)} (hr : RowsFit D rows (τ :: τs)) :
    RowsFit D (spec c us.length rows) (us ++ τs) := by
  intro r hr'
  obtain ⟨r', h', hs⟩ := List.mem_filterMap.1 hr'
  cases hr r' h' with
  | cons hp hrest =>
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨ps, hps, rfl⟩ := hs
    exact (h.head_fits hp hps).append hrest

/-- The value `v`, whose fields under the constructor `c` are `ws`, matches the pattern exactly
when the fields match the patterns that the pattern gives them. -/
def Splits (c : Ctor) (ws : List Value) (v : Value) (p : Pat) : Prop :=
  p.matches v = true ↔ ∃ ps, specHead c ws.length p = some ps ∧ matchesAll ps ws = true

/-- A pattern matches a prefix of a list when it matches the prefix with `_` for the rest. -/
private theorem prefix_splits {ps : List Pat} {vs : List Value} {n : Nat} (hn : n = vs.length)
    (hle : ps.length ≤ n) :
    matchesAll (ps ++ wilds (n - ps.length)) vs = matchesAll ps (vs.take ps.length) := by
  conv => lhs; rw [← List.take_append_drop ps.length vs]
  rw [matchesAll_append _ _ (by simp; omega)]
  have := matchesAll_wilds (vs.drop ps.length)
  rw [List.length_drop, ← hn] at this
  rw [this, Bool.and_true]

/-- A constructor of the type splits every pattern of the type. -/
theorem splits_ctor {V : Value → Ty → Prop} (R : Reads D V) {τ : Ty} {c : Ctor} {us : List Ty}
    (hc : HasCtor D τ c us) {v : Value} {ws : List Value} (hv : V v τ) (ho : c.opens v = some ws)
    {p : Pat} (hp : p.Fits D τ) (hno : p.isOr = false) : Splits c ws v p := by
  have hl := (R.opened hv hc ho).length
  unfold Splits
  cases hp with
  | wild => simpa [specHead, Pat.matches] using matchesAll_wilds ws
  | @ctor c' ps _ _ hc' hps =>
    by_cases he : c' = c
    · subst he; simp [specHead, Pat.matches, ho]
    · simp [specHead, he, Pat.matches, hc.disjoint hc' ho he]
  | @«prefix» ps σ hps =>
    obtain ⟨vs, rfl, -⟩ := R.list hv
    cases hc with
    | @list _ n =>
      simp only [Ctor.opens] at ho
      split at ho <;> cases ho
      rename_i hn
      simp only [Pat.matches, specHead]
      by_cases hle : ps.length ≤ ws.length
      · simp [hle, prefix_splits rfl hle]
      · simp only [hle, ↓reduceIte, reduceCtorEq, false_and, exists_false, iff_false]
        intro h
        have := matchesAll_length h
        simp at this
        omega
  | or => exact nomatch hno

/-- Past the longest pattern of a column, the lists of at least `n` elements split every pattern
of the column. -/
theorem splits_long {σ : Ty} {n : Nat} {vs ws : List Value} (ho : (Ctor.atLeast n).opens (.list vs) = some ws)
    {p : Pat} (hp : p.Fits D (.list σ)) (hno : p.isOr = false) (hr : p.reach ≤ n) :
    Splits (.atLeast n) ws (.list vs) p := by
  simp only [Ctor.opens] at ho
  split at ho <;> cases ho
  rename_i hn
  have hl : (vs.take n).length = n := by simp; omega
  unfold Splits
  rw [hl]
  cases hp with
  | wild =>
    have := matchesAll_wilds (vs.take n)
    rw [hl] at this
    simpa [specHead, Pat.matches] using this
  | ctor hc hps =>
    cases hc with
    | @list _ k =>
      simp only [Pat.reach] at hr
      have : vs.length ≠ k := by omega
      simp [Pat.matches, Ctor.opens, specHead, this]
  | @«prefix» ps _ hps =>
    simp only [Pat.reach] at hr
    simp only [Pat.matches, specHead, hr, ↓reduceIte, Option.some.injEq, exists_eq_left',
      prefix_splits hl.symm hr, List.take_take, Nat.min_eq_left hr]
  | or => exact nomatch hno

/-- **A constructor's rows** match the fields of a value that the constructor built, and the rest
of a vector, exactly when the rows match the value and the rest. -/
theorem spec_matches {τ : Ty} {τs : List Ty} {c : Ctor} {us : List Ty} (hc : Splitter D τ c us)
    {rows : List (List Pat)} (hr : RowsFit D rows (τ :: τs)) {v : Value} {ws : List Value}
    (hl : ws.length = us.length)
    (hs : ∀ p rest, p :: rest ∈ rows → Splits c ws v p) (vs : List Value) :
    (∃ r ∈ rows, matchesAll r (v :: vs) = true) ↔
      ∃ r ∈ spec c us.length rows, matchesAll r (ws ++ vs) = true := by
  constructor
  · rintro ⟨r, hr', hm⟩
    cases hr r hr' with
    | @cons p rest _ _ hp hrest =>
      simp only [matchesAll, Bool.and_eq_true] at hm
      obtain ⟨ps, hps, hpm⟩ := (hs p rest hr').1 hm.1
      rw [hl] at hps
      refine ⟨ps ++ rest, List.mem_filterMap.2 ⟨_, hr', by simp [hps]⟩, ?_⟩
      rw [matchesAll_append _ _ (matchesAll_length hpm), hpm, hm.2]; rfl
  · rintro ⟨r, hr', hm⟩
    obtain ⟨r', h', hspec⟩ := List.mem_filterMap.1 hr'
    cases hr r' h' with
    | @cons p rest _ _ hp hrest =>
      simp only [Option.map_eq_some_iff] at hspec
      obtain ⟨ps, hps, rfl⟩ := hspec
      have hpl := (hc.head_fits hp hps).length
      rw [matchesAll_append _ _ (hpl.trans hl.symm), Bool.and_eq_true] at hm
      exact ⟨p :: rest, h', by
        simp [matchesAll, hm.2, (hs p rest h').2 ⟨ps, by rw [hl]; exact hps, hm.1⟩]⟩

end Stilt.Coverage
