import Stilt.Exhaustive.Decide
import Stilt.Soundness.Ops
import Stilt.Unreachable.Decide
import Stilt.Typing.Else

/-!
# List patterns on arrays

A list pattern matches an `Array<T, n>` when its length fits `n`, which the checker compares as it
compares value arguments (generics.array-patterns), and the array is then matched as a tuple of `n`
elements (generics.array-exhaustiveness). `Pattern.onColumn` is that reading of a pattern, or
nothing where its length doesn't fit, and `onColumn_matches` proves that it matches what the
pattern matches. So what the usefulness algorithm says of tuples holds of arrays: arms that it
finds exhaustive match every array (`arrays_exhaustive`), and an arm that it finds unreachable
matches none that the earlier arms leave (`arrays_unreachable`).

An array is here the list of its elements, the one field of its record in the calculus
(`Decls.Arrays`), where the size is part of the record's name.
-/

namespace Stilt

/-- The type of a column that a `match` takes apart: an `Array<T, n>`, whose elements may be arrays
again, with its size, a value argument; or any other type. -/
inductive Column where
  | other (τ : Ty)
  | array (σ : Column) (size : Ty)

/-- The values of a column: an array of size `n` has `n` elements, and one whose size is a value
parameter of the body has as many as the body's caller chose. -/
def Column.Holds (D : Decls) (η : REnv) : Column → Value → Prop
  | .other τ, v => Value.Typed D v (τ.close η)
  | .array σ (.value (.int .i64 n)), v =>
    ∃ vs, v = .list vs ∧ (vs.length : Int) = n ∧ ∀ x ∈ vs, σ.Holds D η x
  | .array σ _, v => ∃ vs, v = .list vs ∧ ∀ x ∈ vs, σ.Holds D η x

/-- The type that an array is matched as (generics.array-exhaustiveness): a tuple of as many
elements as its size, and a type without values when the size is negative (generics.array-sizes).
An array whose size is a value parameter has one constructor that no pattern takes apart. -/
def Column.type : Column → Ty
  | .other τ => τ
  | .array σ (.value (.int .i64 n)) => if n < 0 then .never else .tuple (List.replicate n.toNat σ.type)
  | .array _ _ => .unit

/-- An array as a value of the type that it is matched as. -/
def Column.value : Column → Value → Value
  | .other _, v => v
  | .array σ (.value (.int .i64 _)), .list vs => .tuple (vs.map σ.value)
  | .array _ _, _ => .unit

/-! ## Patterns that fit -/

/-- A list pattern on an array of the size `size`, as the tuple pattern it is matched as
(generics.array-patterns): `[p₁, …, pₖ]` fits when `k` is the size, and `[p₁, …, pₖ, ..]` when `k`
is at most the size, with `_` for each element after its `k` patterns. Sizes are compared while the
program is checked, so where the size is a value parameter `n`, only `[..]` fits. A rest that binds
a name doesn't fit. A pattern that doesn't fit is E0311. -/
def fitSize (ps : List Pattern) (r : ListRest) (size : Ty) : Option Pattern :=
  match r, size with
  | .exact, .value (.int .i64 n) => if (ps.length : Int) = n then some (.tuple ps) else none
  | .any, .value (.int .i64 n) =>
    if (ps.length : Int) ≤ n then some (.tuple (ps ++ List.replicate (n.toNat - ps.length) .wild)) else none
  | .any, .param _ => if ps.length = 0 then some .wild else none
  | _, _ => none

mutual

/-- A pattern as it is matched on a column, each list pattern on an array as a tuple's. -/
def Pattern.onColumn : Pattern → Column → Option Pattern
  | p, .other _ => some p
  | .wild, .array _ _ => some .wild
  | .bind x, .array _ _ => some (.bind x)
  | .or p q, .array σ s =>
    match p.onColumn (.array σ s), q.onColumn (.array σ s) with
    | some p', some q' => some (.or p' q')
    | _, _ => none
  | .list ps r, .array σ s =>
    match patternsOnColumn ps σ with
    | some qs => fitSize qs r s
    | none => none
  | _, .array _ _ => none

/-- The patterns of an array's elements. -/
def patternsOnColumn : List Pattern → Column → Option (List Pattern)
  | [], _ => some []
  | p :: ps, σ =>
    match p.onColumn σ, patternsOnColumn ps σ with
    | some q, some qs => some (q :: qs)
    | _, _ => none

end

/-- A row of patterns on its columns, those beside an array's among them. -/
def rowOnColumns : List Pattern → List Column → Option (List Pattern)
  | [], [] => some []
  | p :: ps, σ :: σs =>
    match p.onColumn σ, rowOnColumns ps σs with
    | some q, some qs => some (q :: qs)
    | _, _ => none
  | _, _ => none

/-- The arms of a `match`, each a row of patterns on the columns; none where a pattern doesn't fit,
which is an error at it. -/
def rowsOnColumns (σs : List Column) : Rows → Option Rows
  | [] => some []
  | row :: P =>
    match rowOnColumns row σs, rowsOnColumns σs P with
    | some row', some P' => some (row' :: P')
    | _, _ => none

/-- **Which list patterns fit an array** (generics.array-patterns): one of `k` patterns when `k` is
the size, and one of `k` patterns and a rest without a name when `k` is at most the size, or when
`k` is 0 and the size is a value parameter. So against `Array<i64, n>` only `[..]` fits. -/
theorem fitSize_isSome (ps : List Pattern) (r : ListRest) (size : Ty) : (fitSize ps r size).isSome = true ↔
    (r = .exact ∧ size = .value (.int .i64 ps.length)) ∨
      (r = .any ∧ ((∃ n : Int, size = .value (.int .i64 n) ∧ (ps.length : Int) ≤ n) ∨
        ps = [] ∧ ∃ n, size = .param n)) := by
  unfold fitSize
  split
  · rename_i n
    split
    · rename_i h; simp [h]
    · rename_i h; simp [Ne.symm h]
  · rename_i n
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
  · rename_i P
    cases ps <;> simp
  · rename_i h₁ h₂ h₃
    cases r with
    | exact =>
      simp only [Option.isSome_none, Bool.false_eq_true, true_and, reduceCtorEq, false_and, or_false, false_iff]
      exact fun h => h₁ _ rfl h
    | any =>
      simp only [Option.isSome_none, Bool.false_eq_true, reduceCtorEq, false_and, true_and, false_or, false_iff]
      rintro (⟨n, h, -⟩ | ⟨-, n, h⟩)
      · exact h₂ n rfl h
      · exact h₃ n rfl h
    | bind x => simp

/-! ## What they match -/

theorem patternsOnColumn_length {σ : Column} : ∀ {ps qs : List Pattern}, patternsOnColumn ps σ = some qs →
    qs.length = ps.length
  | [], _, h => by cases h; rfl
  | p :: ps, qs, h => by
    unfold patternsOnColumn at h
    split at h
    · rename_i q qs' _ hqs; cases h; exact congrArg Nat.succ (patternsOnColumn_length hqs)
    · cases h

theorem matchOnAll_cons_isSome (p : Pattern) (ps : List Pattern) (v : Value) (vs : List Value) :
    (matchOnAll (p :: ps) (v :: vs)).isSome = ((p.matchOn v).isSome && (matchOnAll ps vs).isSome) := by
  rw [matchOnAll]; cases p.matchOn v <;> cases matchOnAll ps vs <;> rfl

theorem matchOnList_cons_isSome (p : Pattern) (ps : List Pattern) (r : ListRest) (v : Value) (vs : List Value) :
    (matchOnList (p :: ps) r (v :: vs)).isSome = ((p.matchOn v).isSome && (matchOnList ps r vs).isSome) := by
  rw [matchOnList]; cases p.matchOn v <;> cases matchOnList ps r vs <;> rfl

theorem matchOnAll_wilds : ∀ vs : List Value, (matchOnAll (List.replicate vs.length .wild) vs).isSome = true
  | [] => rfl
  | v :: vs => by
    rw [List.length_cons, List.replicate_succ, matchOnAll_cons_isSome, matchOnAll_wilds vs]; rfl

theorem matchOn_tuple (ps : List Pattern) (vs : List Value) :
    (Pattern.tuple ps).matchOn (.tuple vs) = matchOnAll ps vs := by
  simp only [Value.tuple, Pattern.matchOn, positions, map_snd_positionsFrom]

variable {D : Decls} {η : REnv}

mutual

/-- **An array is matched as a tuple** (generics.array-exhaustiveness): a pattern that fits, read as
the tuple pattern, matches the tuple of an array's elements exactly when it matches the array. -/
theorem onColumn_matches : ∀ {p q : Pattern} {σ : Column} {v : Value}, p.onColumn σ = some q →
    σ.Holds D η v → (q.matchOn (σ.value v)).isSome = (p.matchOn v).isSome
  | p, q, .other τ, v, h, _ => by
    have : p.onColumn (.other τ) = some p := by cases p <;> rfl
    rw [this] at h; cases h; rfl
  | .wild, _, .array _ _, _, h, _ => by cases h; simp [Pattern.matchOn]
  | .bind _, _, .array _ _, _, h, _ => by cases h; simp [Pattern.matchOn]
  | .or p₁ p₂, _, .array σ s, v, h, hv => by
    unfold Pattern.onColumn at h
    split at h
    · rename_i q₁ q₂ h₁ h₂
      cases h
      have e₁ := onColumn_matches h₁ hv
      have e₂ := onColumn_matches h₂ hv
      simp only [Pattern.matchOn]
      cases hq : q₁.matchOn (Column.value (.array σ s) v) <;> cases hp : p₁.matchOn v <;>
        rw [hq, hp] at e₁ <;> simp_all
    · cases h
  | .list ps r, q, .array σ s, v, h, hv => by
    unfold Pattern.onColumn at h
    split at h
    · rename_i qs hqs
      have hlen := patternsOnColumn_length hqs
      unfold fitSize at h
      split at h
      · split at h <;> cases h
        rename_i n hn
        obtain ⟨vs, rfl, hl, hvs⟩ := hv
        have := patternsOnColumn_matches (r := .exact) (w := 0) hqs hvs (by omega) (.inr ⟨rfl, rfl⟩)
        simpa [Column.value, matchOn_tuple, Pattern.matchOn] using this
      · split at h <;> cases h
        rename_i n hn
        obtain ⟨vs, rfl, hl, hvs⟩ := hv
        have := patternsOnColumn_matches (r := .any) (w := n.toNat - qs.length) hqs hvs (by omega) (.inl rfl)
        simpa [Column.value, matchOn_tuple, Pattern.matchOn] using this
      · split at h <;> cases h
        rename_i P hn
        obtain ⟨vs, rfl, hvs⟩ := hv
        obtain rfl : ps = [] := List.length_eq_zero_iff.1 (by omega)
        simp [Pattern.matchOn, matchOnList]
      · cases h
    · cases h
  | .int _, _, .array _ _, _, h, _ | .bool _, _, .array _ _, _, h, _ | .str _, _, .array _ _, _, h, _
  | .unit, _, .array _ _, _, h, _ | .tuple _, _, .array _ _, _, h, _ | .record _ _, _, .array _ _, _, h, _
  | .variant _ _ _, _, .array _ _, _, h, _ | .const _ _, _, .array _ _, _, h, _ => by cases h

theorem patternsOnColumn_matches {r : ListRest} {w : Nat} : ∀ {ps qs : List Pattern} {σ : Column} {vs : List Value},
    patternsOnColumn ps σ = some qs → (∀ x ∈ vs, σ.Holds D η x) → vs.length = ps.length + w →
      (r = .any ∨ r = .exact ∧ w = 0) →
      (matchOnAll (qs ++ List.replicate w .wild) (vs.map σ.value)).isSome = (matchOnList ps r vs).isSome
  | [], _, σ, vs, h, _, hl, hr => by
    cases h
    have := matchOnAll_wilds (vs.map σ.value)
    rw [List.length_map, hl, List.length_nil, Nat.zero_add] at this
    rw [List.nil_append, this]
    rcases hr with rfl | ⟨rfl, rfl⟩
    · cases vs <;> rfl
    · obtain rfl : vs = [] := List.length_eq_zero_iff.1 (by simpa using hl)
      rfl
  | p :: ps, qs, σ, [], _, _, hl, _ => by simp at hl; omega
  | p :: ps, qs, σ, v :: vs, h, hv, hl, hr => by
    unfold patternsOnColumn at h
    split at h
    · rename_i q qs' hq hqs
      cases h
      rw [List.map_cons, List.cons_append, matchOnAll_cons_isSome, matchOnList_cons_isSome,
        onColumn_matches hq (hv v (.head _)),
        patternsOnColumn_matches hqs (fun x hx => hv x (.tail _ hx)) (by simpa [Nat.add_right_comm] using hl) hr]
    · cases h

end

/-- A pattern whose length doesn't fit an array's size, or that would bind the rest, is no pattern
that such an array could match: a list pattern without a rest of another length, or with one and
more patterns than elements, matches no array of `n` elements. So the error E0311 loses no match
(generics.array-patterns). -/
theorem unfit_matches_none {ps : List Pattern} {r : ListRest} {vs : List Value} (hr : ∀ x, r ≠ .bind x)
    (h : fitSize ps r (.value (.int .i64 vs.length)) = none) : (Pattern.list ps r).matchOn (.list vs) = none := by
  rw [Pattern.matchOn]
  have key : ∀ (ps : List Pattern) (vs : List Value), (r = .exact ∧ ps.length ≠ vs.length ∨ vs.length < ps.length) →
      matchOnList ps r vs = none := by
    intro ps
    induction ps with
    | nil =>
      intro vs h
      rcases h with ⟨rfl, h⟩ | h
      · cases vs with
        | nil => exact absurd rfl h
        | cons => rfl
      · simp at h
    | cons p ps ih =>
      intro vs h
      cases vs with
      | nil => rw [matchOnList]
      | cons v vs => rw [matchOnList, ih vs (by simpa using h)]; split <;> simp_all
  refine key ps vs ?_
  unfold fitSize at h
  cases r with
  | exact => simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at h; exact .inl ⟨rfl, fun e => h (by rw [e])⟩
  | any => simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at h; exact .inr (by omega)
  | bind x => exact absurd rfl (hr x)

/-! ## Exhaustive and unreachable arms -/

/-- An array is a value of the type that it is matched as. -/
theorem Column.Holds.typed (σ : Column) : ∀ {v : Value}, σ.Holds D η v → Value.Typed D (σ.value v) (σ.type.close η) := by
  induction σ with
  | other τ => exact id
  | array σ s ih =>
    intro v h
    by_cases hs : ∃ n, s = .value (.int .i64 n)
    · obtain ⟨n, rfl⟩ := hs
      obtain ⟨vs, rfl, hl, hvs⟩ := h
      rw [Column.type, ite_eq_right (by omega)]
      have := ValuesAt.of_replicate (D := D) (η := η) (τ := σ.type) (vs := vs.map σ.value) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ih (hvs y hy)
      rw [List.length_map, show vs.length = n.toNat by omega] at this
      exact .tuple this.elems
    · have ht : Column.type (.array σ s) = .unit := by
        rw [Column.type]; exact fun n h => hs ⟨n, h⟩
      have hv : Column.value (.array σ s) v = .unit := by
        rw [Column.value]; intro n; intros; exact hs ⟨n, by assumption⟩
      rw [ht, hv]; exact .unit

/-- Values of the columns, one each. -/
def HoldAll (D : Decls) (η : REnv) : List Column → List Value → Prop
  | [], [] => True
  | σ :: σs, v :: vs => σ.Holds D η v ∧ HoldAll D η σs vs
  | _, _ => False

/-- The values of the columns, as they are matched. -/
def valuesOf : List Column → List Value → List Value
  | σ :: σs, v :: vs => σ.value v :: valuesOf σs vs
  | _, _ => []

theorem HoldAll.typed : ∀ {σs : List Column} {vs : List Value}, HoldAll D η σs vs →
    ValuesAt D η (valuesOf σs vs) (σs.map Column.type)
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => .cons (Column.Holds.typed _ h.1) h.2.typed

theorem rowOnColumns_matches : ∀ {σs : List Column} {row row' : List Pattern} {vs : List Value},
    rowOnColumns row σs = some row' → HoldAll D η σs vs → (RowMatches row' (valuesOf σs vs) ↔ RowMatches row vs)
  | [], [], _, [], h, _ => by cases h; exact .rfl
  | σ :: σs, p :: ps, _, v :: vs, h, hv => by
    unfold rowOnColumns at h
    split at h
    · rename_i q qs hq hqs
      cases h
      rw [valuesOf, rowMatches_cons, rowMatches_cons, onColumn_matches hq hv.1, rowOnColumns_matches hqs hv.2]
    · cases h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

theorem rowsOnColumns_mem {σs : List Column} : ∀ {P P' : Rows}, rowsOnColumns σs P = some P' →
    (∀ row ∈ P, ∃ row' ∈ P', rowOnColumns row σs = some row') ∧ ∀ row' ∈ P', ∃ row ∈ P, rowOnColumns row σs = some row'
  | [], _, h => by cases h; simp
  | row :: P, _, h => by
    unfold rowsOnColumns at h
    split at h
    · rename_i r P' hr hP
      cases h
      obtain ⟨h₁, h₂⟩ := rowsOnColumns_mem hP
      constructor
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨r, .head _, hr⟩
        · obtain ⟨y, hy, h⟩ := h₁ x hx; exact ⟨y, .tail _ hy, h⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨row, .head _, hr⟩
        · obtain ⟨y, hy, h⟩ := h₂ x hx; exact ⟨y, .tail _ hy, h⟩
    · cases h

/-- **Exhaustive arms on arrays** (generics.array-exhaustiveness and patterns.algorithm): when the
algorithm finds the arms exhaustive, each array taken as the tuple of its elements, every value of
the columns is matched by an arm. The columns beside an array's are matched with it.

Missing from generics.array-exhaustiveness: an array inside a record or a variant, whose column is
that of the type around it, and the `else` after an irrefutable pattern on an array. -/
theorem arrays_exhaustive (hD : D.WellFormed) {σs : List Column} {P P' : Rows} (hP : rowsOnColumns σs P = some P')
    (h : Exhaustive D P' (σs.map Column.type)) {vs : List Value} (hv : HoldAll D η σs vs) :
    ∃ row ∈ P, RowMatches row vs := by
  obtain ⟨row', hr, hm⟩ := h.sound hD hv.typed
  obtain ⟨row, hrow, he⟩ := (rowsOnColumns_mem hP).2 row' hr
  exact ⟨row, hrow, (rowOnColumns_matches he hv).1 hm⟩

/-- **Unreachable arms on arrays** (generics.array-exhaustiveness and patterns.unreachable-arms):
what the algorithm finds an arm to match nothing of is matched by an earlier arm. -/
theorem arrays_unreachable (hD : D.WellFormed) {σs : List Column} {P P' : Rows} {row row' : List Pattern}
    (hP : rowsOnColumns σs P = some P') (hr : rowOnColumns row σs = some row') (hp : patternsPlain row' = true)
    {n : Nat} (h : leavesNone D n P' [row'] (σs.map Column.type) = true) {vs : List Value}
    (hv : HoldAll D η σs vs) (hm : RowMatches row vs) : ∃ earlier ∈ P, RowMatches earlier vs := by
  obtain ⟨r, hr', hm'⟩ := leavesNone_sound hD n h _ hv.typed
    ⟨row', .head _, hp, (rowOnColumns_matches hr hv).2 hm⟩
  obtain ⟨e, he, heq⟩ := (rowsOnColumns_mem hP).2 r hr'
  exact ⟨e, he, (rowOnColumns_matches heq hv).1 hm'⟩

/-- A list pattern that fits an array is irrefutable when its elements are
(generics.array-exhaustiveness and patterns.irrefutable-positions). So `let [x, y, z] = v` needs no
`else`. -/
theorem fitSize_irrefutable {ps : List Pattern} {r : ListRest} {size : Ty} {q : Pattern}
    (h : fitSize ps r size = some q) (hp : ∀ p ∈ ps, p.Irrefutable D) : q.Irrefutable D := by
  unfold fitSize at h
  split at h
  · split at h <;> cases h; exact .tuple hp
  · split at h <;> cases h
    refine .tuple fun p hp' => ?_
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact hp p hp'
    · rw [(List.mem_replicate.1 hp').2]; exact .wild
  · split at h <;> cases h; exact .wild
  · cases h

/-! ## Sizes -/

/-- **An array of a negative size has no value** (generics.array-sizes): such a type can only come
from a value argument written for another type, as `Grid<-1>` does. A `match` on one needs no arm. -/
theorem no_array_of_negative {σ : Column} {n : Int} (hn : n < 0) (v : Value) :
    ¬ Column.Holds D η (.array σ (.value (.int .i64 n))) v := by
  rintro ⟨vs, -, hl, -⟩; omega

end Stilt
