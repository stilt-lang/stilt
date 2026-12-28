import Stilt.Exhaustive

/-!
# Plain patterns

A `match`'s arm is tested for being unreachable with each constant in its pattern read as `_`
(patterns.unreachable-arms), and with none of its record patterns naming a field twice, as every
pattern that fits a type has it (`PatFits.plain`). A pattern so read matches every value that it
matched, and one of its alternatives matches a value only when it does, so an arm whose read
pattern matches no value never runs, whether it has a guard or not.
-/

namespace Stilt

mutual

/-- The pattern with each constant in it read as `_`, as an arm under test is
(patterns.unreachable-arms). -/
def Pattern.openConsts : Pattern → Pattern
  | .const _ _ => .wild
  | .tuple ps => .tuple (patternsOpenConsts ps)
  | .record R fps => .record R (fieldPatternsOpenConsts fps)
  | .variant T C ps => .variant T C (patternsOpenConsts ps)
  | .or p q => .or p.openConsts q.openConsts
  | .list ps r => .list (patternsOpenConsts ps) r
  | p => p

def patternsOpenConsts : List Pattern → List Pattern
  | [] => []
  | p :: ps => p.openConsts :: patternsOpenConsts ps

def fieldPatternsOpenConsts : List (Name × Pattern) → List (Name × Pattern)
  | [] => []
  | (f, p) :: fps => (f, p.openConsts) :: fieldPatternsOpenConsts fps

end

mutual

/-- Whether a pattern holds no constant, and each record pattern in it names each field once. -/
def Pattern.plain : Pattern → Bool
  | .const _ _ => false
  | .tuple ps | .variant _ _ ps | .list ps _ => patternsPlain ps
  | .record _ fps => decide (fps.map Prod.fst).Nodup && fieldPatternsPlain fps
  | .or p q => p.plain && q.plain
  | _ => true

def patternsPlain : List Pattern → Bool
  | [] => true
  | p :: ps => p.plain && patternsPlain ps

def fieldPatternsPlain : List (Name × Pattern) → Bool
  | [] => true
  | (_, p) :: fps => p.plain && fieldPatternsPlain fps

end

theorem patternsPlain_iff : ∀ {ps : List Pattern}, patternsPlain ps = true ↔ ∀ p ∈ ps, p.plain = true
  | [] => by simp [patternsPlain]
  | p :: ps => by simp [patternsPlain, patternsPlain_iff]

theorem fieldPatternsPlain_iff : ∀ {fps : List (Name × Pattern)},
    fieldPatternsPlain fps = true ↔ ∀ fp ∈ fps, fp.2.plain = true
  | [] => by simp [fieldPatternsPlain]
  | (_, p) :: fps => by simp [fieldPatternsPlain, fieldPatternsPlain_iff]

/-! ## A pattern matches with its constants read as `_` -/

private theorem map_isSome {α β : Type} {x : Option α} {f : α → β} : (x.map f).isSome = x.isSome := by
  cases x <;> rfl

mutual

/-- A pattern whose constants are read as `_` matches every value that it matches. -/
theorem Pattern.matchOn_openConsts : ∀ (p : Pattern) (v : Value), (p.matchOn v).isSome = true →
    (p.openConsts.matchOn v).isSome = true
  | .wild, _, _ | .bind _, _, _ | .const _ _, _, _ => rfl
  | .int _, _, h | .bool _, _, h | .str _, _, h | .unit, _, h => h
  | .tuple ps, v, h => by
    cases v <;> simp only [Pattern.openConsts, Pattern.matchOn, Option.isSome_none,
      Bool.false_eq_true] at h ⊢
    exact matchOnAll_openConsts ps _ h
  | .record _ fps, v, h => by
    cases v <;> simp only [Pattern.openConsts, Pattern.matchOn, Option.isSome_none,
      Bool.false_eq_true] at h ⊢
    exact matchOnFields_openConsts fps _ h
  | .variant _ _ ps, v, h => by
    cases v <;> simp only [Pattern.openConsts, Pattern.matchOn, Option.isSome_none,
      Bool.false_eq_true] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact matchOnAll_openConsts ps _ h
    · simp at h
  | .or p q, v, h => by
    rw [Pattern.openConsts, Pattern.or_isSome]
    exact (Pattern.or_isSome.1 h).imp (Pattern.matchOn_openConsts p v) (Pattern.matchOn_openConsts q v)
  | .list ps r, v, h => by
    cases v <;> simp only [Pattern.openConsts, Pattern.matchOn, Option.isSome_none,
      Bool.false_eq_true] at h ⊢
    exact matchOnList_openConsts ps r _ h

theorem matchOnAll_openConsts : ∀ (ps : List Pattern) (vs : List Value),
    RowMatches ps vs → RowMatches (patternsOpenConsts ps) vs
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
    obtain ⟨h₁, h₂⟩ := rowMatches_cons.1 h
    exact rowMatches_cons.2 ⟨Pattern.matchOn_openConsts p v h₁, matchOnAll_openConsts ps vs h₂⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [RowMatches, matchOnAll] at h

theorem matchOnFields_openConsts : ∀ (fps : List (Name × Pattern)) (fields : List (Name × Value)),
    (matchOnFields fps fields).isSome = true →
      (matchOnFields (fieldPatternsOpenConsts fps) fields).isSome = true
  | [], _, _ => rfl
  | (f, p) :: fps, fields, h => by
    simp only [fieldPatternsOpenConsts, matchOnFields] at h ⊢
    cases hl : fields.lookup f with
    | none => simp [hl] at h
    | some v =>
      simp only [hl] at h ⊢
      cases hp : p.matchOn v with
      | none => simp [hp] at h
      | some us =>
        cases hfs : matchOnFields fps fields with
        | none => simp [hp, hfs] at h
        | some us' =>
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
            (Pattern.matchOn_openConsts p v (by simp [hp]))
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
            (matchOnFields_openConsts fps fields (by simp [hfs]))
          simp [ha, hb]

theorem matchOnList_openConsts : ∀ (ps : List Pattern) (r : ListRest) (vs : List Value),
    (matchOnList ps r vs).isSome = true → (matchOnList (patternsOpenConsts ps) r vs).isSome = true
  | [], _, _, h => h
  | _ :: _, _, [], h => by simp [matchOnList] at h
  | p :: ps, r, v :: vs, h => by
    simp only [patternsOpenConsts, matchOnList] at h ⊢
    cases hp : p.matchOn v with
    | none => simp [hp] at h
    | some us =>
      cases hvs : matchOnList ps r vs with
      | none => simp [hp, hvs] at h
      | some us' =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Pattern.matchOn_openConsts p v (by simp [hp]))
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
          (matchOnList_openConsts ps r vs (by simp [hvs]))
        simp [ha, hb]

end

/-! ## Fitting patterns are plain -/

theorem fieldPatternsOpenConsts_names : ∀ fps : List (Name × Pattern),
    (fieldPatternsOpenConsts fps).map Prod.fst = fps.map Prod.fst
  | [] => rfl
  | (_, _) :: fps => by simp [fieldPatternsOpenConsts, fieldPatternsOpenConsts_names fps]

mutual

/-- A pattern that fits a type is plain once its constants are read as `_`. -/
theorem PatFits.plain {D : Decls} : ∀ {p : Pattern} {τ : Ty} {σs : List Ty}, PatFits D p τ σs →
    p.openConsts.plain = true
  | _, _, _, .wild | _, _, _, .bind | _, _, _, .int _ | _, _, _, .bool | _, _, _, .str
  | _, _, _, .unit | _, _, _, .const _ _ _ _ _ => rfl
  | _, _, _, .tuple h | _, _, _, .variant _ _ _ h | _, _, _, .list h => by
    simpa only [Pattern.openConsts, Pattern.plain] using h.plain
  | _, _, _, .record _ _ hnd h => by
    simp only [Pattern.openConsts, Pattern.plain, Bool.and_eq_true, decide_eq_true_eq,
      fieldPatternsOpenConsts_names]
    exact ⟨hnd, h.plain⟩
  | _, _, _, .or h₁ h₂ _ => by
    simp only [Pattern.openConsts, Pattern.plain, Bool.and_eq_true]
    exact ⟨h₁.plain, h₂.plain⟩

theorem PatsFit.plain {D : Decls} : ∀ {ps : List Pattern} {τs σs : List Ty}, PatsFit D ps τs σs →
    patternsPlain (patternsOpenConsts ps) = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by
    simp only [patternsOpenConsts, patternsPlain, Bool.and_eq_true]
    exact ⟨h.plain, hs.plain⟩

theorem FieldPatsFit.plain {D : Decls} : ∀ {declared : List (Name × Ty)}
    {fps : List (Name × Pattern)} {σs : List Ty}, FieldPatsFit D declared fps σs →
    fieldPatternsPlain (fieldPatternsOpenConsts fps) = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h hs => by
    simp only [fieldPatternsOpenConsts, fieldPatternsPlain, Bool.and_eq_true]
    exact ⟨h.plain, hs.plain⟩

end

/-! ## Alternatives -/

mutual

/-- A pattern matches what one of its alternatives matches. -/
theorem Pattern.matchOn_of_alternative : ∀ (p : Pattern) {q : Pattern} (v : Value),
    q ∈ p.alternatives → (q.matchOn v).isSome = true → (p.matchOn v).isSome = true
  | .or p₁ p₂, q, v, hq, h => by
    rw [Pattern.or_isSome]
    exact (List.mem_append.1 hq).imp (fun hq => Pattern.matchOn_of_alternative p₁ v hq h)
      (fun hq => Pattern.matchOn_of_alternative p₂ v hq h)
  | .tuple ps, q, v, hq, h => by
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.1 hq
    cases v <;> simp only [Pattern.matchOn, Option.isSome_none, Bool.false_eq_true] at h ⊢
    exact matchOnAll_of_alternative ps _ hqs h
  | .record _ fps, q, v, hq, h => by
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.1 hq
    cases v <;> simp only [Pattern.matchOn, Option.isSome_none, Bool.false_eq_true] at h ⊢
    exact matchOnFields_of_alternative fps _ hqs h
  | .variant _ _ ps, q, v, hq, h => by
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.1 hq
    cases v <;> simp only [Pattern.matchOn, Option.isSome_none, Bool.false_eq_true] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact matchOnAll_of_alternative ps _ hqs h
    · simp at h
  | .list ps r, q, v, hq, h => by
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.1 hq
    cases v <;> simp only [Pattern.matchOn, Option.isSome_none, Bool.false_eq_true] at h ⊢
    exact matchOnList_of_alternative ps r _ hqs h
  | .wild, _, _, hq, h | .bind _, _, _, hq, h | .int _, _, _, hq, h | .bool _, _, _, hq, h
  | .str _, _, _, hq, h | .unit, _, _, hq, h | .const _ _, _, _, hq, h => by
    obtain rfl := List.mem_singleton.1 hq
    exact h

theorem matchOnAll_of_alternative : ∀ (ps : List Pattern) {qs : List Pattern} (vs : List Value),
    qs ∈ patternsAlternatives ps → RowMatches qs vs → RowMatches ps vs
  | [], _, _, hq, h => by
    obtain rfl := List.mem_singleton.1 hq
    exact h
  | p :: ps, qs, vs, hq, h => by
    obtain ⟨q, hq', qs', hqs, rfl⟩ : ∃ q ∈ p.alternatives, ∃ qs' ∈ patternsAlternatives ps,
        q :: qs' = qs := by simpa [patternsAlternatives] using hq
    cases vs with
    | nil => simp [RowMatches, matchOnAll] at h
    | cons v vs =>
      obtain ⟨h₁, h₂⟩ := rowMatches_cons.1 h
      exact rowMatches_cons.2 ⟨Pattern.matchOn_of_alternative p v hq' h₁,
        matchOnAll_of_alternative ps vs hqs h₂⟩

theorem matchOnFields_of_alternative : ∀ (fps : List (Name × Pattern))
    {qs : List (Name × Pattern)} (fields : List (Name × Value)),
    qs ∈ fieldPatternsAlternatives fps → (matchOnFields qs fields).isSome = true →
      (matchOnFields fps fields).isSome = true
  | [], _, _, hq, h => by
    obtain rfl := List.mem_singleton.1 hq
    exact h
  | (f, p) :: fps, qs, fields, hq, h => by
    obtain ⟨q, hq', qs', hqs, rfl⟩ : ∃ q ∈ p.alternatives, ∃ qs' ∈ fieldPatternsAlternatives fps,
        (f, q) :: qs' = qs := by simpa [fieldPatternsAlternatives] using hq
    simp only [matchOnFields] at h ⊢
    cases hl : fields.lookup f with
    | none => simp [hl] at h
    | some v =>
      simp only [hl] at h ⊢
      cases h₁ : q.matchOn v with
      | none => simp [h₁] at h
      | some us =>
        cases h₂ : matchOnFields qs' fields with
        | none => simp [h₁, h₂] at h
        | some us' =>
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
            (Pattern.matchOn_of_alternative p v hq' (by simp [h₁]))
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
            (matchOnFields_of_alternative fps fields hqs (by simp [h₂]))
          simp [ha, hb]

theorem matchOnList_of_alternative : ∀ (ps : List Pattern) (r : ListRest) {qs : List Pattern}
    (vs : List Value), qs ∈ patternsAlternatives ps → (matchOnList qs r vs).isSome = true →
      (matchOnList ps r vs).isSome = true
  | [], _, _, _, hq, h => by
    obtain rfl := List.mem_singleton.1 hq
    exact h
  | p :: ps, r, qs, vs, hq, h => by
    obtain ⟨q, hq', qs', hqs, rfl⟩ : ∃ q ∈ p.alternatives, ∃ qs' ∈ patternsAlternatives ps,
        q :: qs' = qs := by simpa [patternsAlternatives] using hq
    cases vs with
    | nil => simp [matchOnList] at h
    | cons v vs =>
      simp only [matchOnList] at h ⊢
      cases h₁ : q.matchOn v with
      | none => simp [h₁] at h
      | some us =>
        cases h₂ : matchOnList qs' r vs with
        | none => simp [h₁, h₂] at h
        | some us' =>
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
            (Pattern.matchOn_of_alternative p v hq' (by simp [h₁]))
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
            (matchOnList_of_alternative ps r vs hqs (by simp [h₂]))
          simp [ha, hb]

end

/-- A pattern that doesn't match a value matches it in no way that a guard tries. -/
theorem Pattern.ways_eq_nil {p : Pattern} {v : Value} (h : p.matchOn v = none) : p.ways v = [] := by
  rw [Pattern.ways, List.filterMap_eq_nil_iff]
  intro q hq
  cases hm : q.matchOn v with
  | none => rfl
  | some us =>
    have := Pattern.matchOn_of_alternative p v hq (by simp [hm])
    simp [h] at this

end Stilt
