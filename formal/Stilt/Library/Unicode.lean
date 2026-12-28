import Stilt.Library.Encoding.Utf8

/-!
# Case mappings and properties of characters

`std.text` over any tables (std.text). A text is the list of its scalar values, as numbers.
A table packs runs of scalar values in one number each, in order, and `lastAtMost` finds the
run of a scalar value by halving. `within_iff` and `mapped_eq` say what the functions compute
from the runs that a table packs. That the tables of `std/text.lt` pack Unicode's data is what
`compiler/stilt-db/tests/unicode_tables.rs` checks.

The numbers of a table are below 2^63 and scalar values below 2^21, so the wrapping operators
of the source never wrap, and the numbers here are natural.
-/

namespace Stilt.Library.Unicode

open Encoding (Scalar)

/-! ## The search -/

/-- The loop of `last_at_most`, for the turns that are left. -/
def search (table : List Nat) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | turns + 1, low, high =>
    if low ≥ high then low
    else
      let middle := (low + high) >>> 1
      if (table[middle]?).getD 0 ≤ key then search table key turns (middle + 1) high
      else search table key turns low middle

/-- `last_at_most(table, key)`. -/
def lastAtMost (table : List Nat) (key : Nat) : Int :=
  (search table key 24 0 table.length : Int) - 1

theorem search_spec {table : List Nat} (hs : table.Pairwise (· < ·)) (key : Nat) :
    ∀ (turns low high : Nat), low ≤ high → high ≤ table.length → high - low < 2 ^ turns →
      (∀ i (h : i < table.length), i < low → table[i] ≤ key) →
      (∀ i (h : i < table.length), high ≤ i → key < table[i]) →
      search table key turns low high ≤ table.length ∧
        ∀ i (h : i < table.length), table[i] ≤ key ↔ i < search table key turns low high := by
  have mono := List.pairwise_iff_getElem.1 hs
  intro turns
  induction turns with
  | zero =>
    intro low high h1 h2 h3 below above
    have : low = high := by omega
    subst this
    refine ⟨h2, fun i h => ⟨fun hk => ?_, below i h⟩⟩
    by_cases hi : i < low
    · exact hi
    · exact absurd (above i h (by omega)) (by omega)
  | succ turns ih =>
    intro low high h1 h2 h3 below above
    unfold search
    by_cases hl : low ≥ high
    · rw [ite_eq_left hl]
      refine ⟨by omega, fun i h => ⟨fun hk => ?_, below i h⟩⟩
      by_cases hi : i < low
      · exact hi
      · exact absurd (above i h (by omega)) (by omega)
    · rw [ite_eq_right hl]
      have hm : (low + high) >>> 1 = (low + high) / 2 := by
        rw [Nat.shiftRight_eq_div_pow]
      have hlt : (low + high) / 2 < table.length := by omega
      simp only [hm, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [Nat.pow_succ] at h3
      by_cases hk : table[(low + high) / 2] ≤ key
      · rw [ite_eq_left hk]
        refine ih _ _ (by omega) h2 (by omega) (fun i h hi => ?_) above
        by_cases he : i = (low + high) / 2
        · subst he; exact hk
        · exact Nat.le_trans (Nat.le_of_lt (mono i _ h hlt (by omega))) hk
      · rw [ite_eq_right hk]
        refine ih _ _ (by omega) (by omega) (by omega) below (fun i h hi => ?_)
        by_cases he : i = (low + high) / 2
        · subst he; omega
        · exact Nat.lt_trans (by omega) (mono _ i hlt h (by omega))

/-- In a table in order, the elements at most `key` are those up to the index that the search
gives. -/
theorem lastAtMost_spec {table : List Nat} (hs : table.Pairwise (· < ·))
    (hl : table.length < 2 ^ 24) (key : Nat) :
    -1 ≤ lastAtMost table key ∧ lastAtMost table key < table.length ∧
      ∀ i (h : i < table.length), table[i] ≤ key ↔ (i : Int) ≤ lastAtMost table key := by
  obtain ⟨h1, h2⟩ := search_spec hs key 24 0 table.length (by omega) (Nat.le_refl _) (by omega)
    (by intro i h hi; omega) (by intro i h hi; omega)
  unfold lastAtMost
  exact ⟨by omega, by omega, fun i h => (h2 i h).trans (by omega)⟩

/-! ## Runs -/

/-- Scalar values from `first` to `first + span`, each of them or every second one. -/
structure Run where
  first : Nat
  span : Nat
  alternate : Bool
  deriving DecidableEq, Repr

def Run.Mem (r : Run) (x : Nat) : Prop :=
  r.first ≤ x ∧ x ≤ r.first + r.span ∧ (r.alternate → (x - r.first) % 2 = 0)

instance (r : Run) (x : Nat) : Decidable (r.Mem x) := by unfold Run.Mem; infer_instance

/-- Runs in order, none meeting the next, each within its 20 bits. -/
def InOrder (runs : List Run) : Prop :=
  runs.Pairwise (fun a b => a.first + a.span < b.first) ∧ ∀ r ∈ runs, r.span < 2 ^ 20

/-- `holds(offset, span, odd)`. -/
def holds (offset : Int) (span odd : Nat) : Bool :=
  decide (offset ≥ 0) && decide (offset ≤ span) && (odd == 0 || offset.toNat &&& 1 == 0)

theorem holds_iff {r : Run} {x : Nat} :
    holds ((x : Int) - r.first) r.span r.alternate.toNat = true ↔ r.Mem x := by
  have h1 : ((x : Int) - r.first).toNat = x - r.first := by omega
  have h2 : (x - r.first) &&& 1 = (x - r.first) % 2 := Nat.and_one_is_mod _
  cases ha : r.alternate <;> simp [holds, Run.Mem, ha, h1, h2] <;> omega

/-- At most one run of runs in order holds a scalar value. -/
theorem run_unique {runs : List Run} (h : InOrder runs) {i j : Nat} (hi : i < runs.length)
    (hj : j < runs.length) {x : Nat} (h1 : runs[i].Mem x) (h2 : runs[j].Mem x) : i = j := by
  have mono := List.pairwise_iff_getElem.1 h.1
  unfold Run.Mem at h1 h2
  rcases Nat.lt_trichotomy i j with hl | he | hl
  · have := mono i j hi hj hl; omega
  · exact he
  · have := mono j i hj hi hl; omega

/-- For `pack`, which puts the first scalar value of a run above `low` bits, the search for
`x` with those bits set finds the last run that doesn't begin after `x`. -/
theorem find_run {A : Type} {runs : List A} (run : A → Run)
    (h : runs.Pairwise fun a b => (run a).first + (run a).span < (run b).first)
    (hl : runs.length < 2 ^ 24) {pack : A → Nat} {low : Nat}
    (hp : ∀ r ∈ runs, pack r / 2 ^ low = (run r).first) (x : Nat) :
    (∀ r ∈ runs, ¬ (run r).Mem x) ∧
        (lastAtMost (runs.map pack) (x * 2 ^ low + (2 ^ low - 1)) = -1 ∨
          ∃ (i : Nat) (hi : i < runs.length), ¬ (run runs[i]).Mem x ∧
            lastAtMost (runs.map pack) (x * 2 ^ low + (2 ^ low - 1)) = i) ∨
      ∃ (i : Nat) (hi : i < runs.length), (run runs[i]).Mem x ∧
        lastAtMost (runs.map pack) (x * 2 ^ low + (2 ^ low - 1)) = i := by
  have hpos : 0 < 2 ^ low := Nat.two_pow_pos low
  have hmono := List.pairwise_iff_getElem.1 h
  have hs : (runs.map pack).Pairwise (· < ·) := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := hp _ (List.getElem_mem hi)
    have h2 := hp _ (List.getElem_mem hj)
    have h3 := hmono i j hi hj hij
    refine Decidable.byContradiction fun hn => ?_
    have := Nat.div_le_div_right (c := 2 ^ low) (Nat.le_of_not_lt hn)
    omega
  have hle : ∀ i (hi : i < runs.length),
      pack runs[i] ≤ x * 2 ^ low + (2 ^ low - 1) ↔ (run runs[i]).first ≤ x := by
    intro i hi
    have h1 := hp _ (List.getElem_mem hi)
    rw [← h1, ← Nat.lt_succ_iff, ← Nat.lt_succ_iff (n := x), Nat.div_lt_iff_lt_mul hpos,
      Nat.succ_mul]
    omega
  obtain ⟨h1, h2, h3⟩ := lastAtMost_spec hs (by simpa using hl) (x * 2 ^ low + (2 ^ low - 1))
  generalize lastAtMost (runs.map pack) (x * 2 ^ low + (2 ^ low - 1)) = at' at *
  simp only [List.length_map, List.getElem_map] at h2 h3
  by_cases he : at' = -1
  · refine .inl ⟨fun r hr hm => ?_, .inl he⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have := (h3 i hi).1 ((hle i hi).2 hm.1)
    omega
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ at' by omega)
    have hi : i < runs.length := by omega
    by_cases hm : (run runs[i]).Mem x
    · exact .inr ⟨i, hi, hm, rfl⟩
    · refine .inl ⟨fun r hr hr' => ?_, .inr ⟨i, hi, hm, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
      have h4 := (h3 j hj).1 ((hle j hj).2 hr'.1)
      by_cases hij : j = i
      · subst hij; exact hm hr'
      · have h5 := hmono j i hj hi (by omega)
        have h6 := (hle i hi).1 ((h3 i hi).2 (Int.le_refl _))
        have := hr'.2.1
        omega

/-! ## Properties -/

/-- A run of a property, `first << 22 | (last - first) << 1 | step - 1`. -/
def Run.pack (r : Run) : Nat := r.first <<< 22 ||| r.span <<< 1 ||| r.alternate.toNat

theorem Run.pack_eq {r : Run} (h : r.span < 2 ^ 20) :
    r.pack = r.first * 2 ^ 22 + r.span * 2 + r.alternate.toNat := by
  have ha : r.alternate.toNat < 2 ^ 1 := by cases r.alternate <;> decide
  have h1 : r.span <<< 1 < 2 ^ 22 := by rw [Nat.shiftLeft_eq]; omega
  unfold Run.pack
  rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt ha,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega

/-- `within(table, x)`. -/
def within (table : List Nat) (x : Nat) : Bool :=
  let at' := lastAtMost table (x <<< 22 ||| 4194303)
  match Lists.get table at' with
  | some r => holds ((x : Int) - (r >>> 22 : Nat)) ((r >>> 1) &&& 1048575) (r &&& 1)
  | none => false

theorem get_nat {T : Type} {xs : List T} {i : Nat} (h : i < xs.length) :
    Lists.get xs i = some xs[i] := by
  rw [Lists.get_eq_some (by simp only [Lists.len]; omega)]; rfl

theorem mem_of_get {T : Type} {xs : List T} {i : Int} {x : T} (h : Lists.get xs i = some x) :
    x ∈ xs := by
  unfold Lists.get at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

/-- `within` is whether a run of the table holds the scalar value. -/
theorem within_iff {runs : List Run} (h : InOrder runs) (hl : runs.length < 2 ^ 24) (x : Nat) :
    within (runs.map Run.pack) x = true ↔ ∃ r ∈ runs, r.Mem x := by
  have hk : x <<< 22 ||| 4194303 = x * 2 ^ 22 + (2 ^ 22 - 1) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  have hd : ∀ r ∈ runs, r.pack / 2 ^ 22 = r.first := by
    intro r hr
    have hs := h.2 r hr
    have ha : r.alternate.toNat ≤ 1 := by cases r.alternate <;> decide
    rw [Run.pack_eq hs]; omega
  have hw : ∀ i (hi : i < runs.length), holds ((x : Int) - (runs[i].pack >>> 22 : Nat))
      ((runs[i].pack >>> 1) &&& 1048575) (runs[i].pack &&& 1) = true ↔ runs[i].Mem x := by
    intro i hi
    have hs := h.2 _ (List.getElem_mem hi)
    have ha : runs[i].alternate.toNat ≤ 1 := by cases runs[i].alternate <;> decide
    have e1 : runs[i].pack >>> 22 = runs[i].first := by
      rw [Nat.shiftRight_eq_div_pow]; exact hd _ (List.getElem_mem hi)
    have e2 : (runs[i].pack >>> 1) &&& 1048575 = runs[i].span := by
      rw [show 1048575 = 2 ^ 20 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Run.pack_eq hs]
      omega
    have e3 : runs[i].pack &&& 1 = runs[i].alternate.toNat := by
      rw [Nat.and_one_is_mod, Run.pack_eq hs]; omega
    rw [e1, e2, e3]; exact holds_iff
  unfold within
  rw [hk]
  obtain ⟨hn, hf | ⟨i, hi, hm, hf⟩⟩ | ⟨i, hi, hm, hf⟩ := find_run (fun r => r) h.1 hl hd x
  · rw [hf]
    simp only [Lists.get_eq_none (xs := runs.map Run.pack) (i := -1) |>.2 (by omega)]
    exact ⟨fun h => (by cases h), fun ⟨r, hr, hm⟩ => absurd hm (hn r hr)⟩
  · rw [hf]
    simp only [get_nat (xs := runs.map Run.pack) (i := i) (by simpa using hi), List.getElem_map]
    exact ⟨fun h => ⟨_, List.getElem_mem hi, (hw i hi).1 h⟩, fun ⟨r, hr, hm⟩ => absurd hm (hn r hr)⟩
  · rw [hf]
    simp only [get_nat (xs := runs.map Run.pack) (i := i) (by simpa using hi), List.getElem_map]
    exact ⟨fun h => ⟨_, List.getElem_mem hi, (hw i hi).1 h⟩, fun _ => (hw i hi).2 hm⟩

/-- `every(text, table)`: `is_letter`, `is_upper`, `is_lower`, `is_numeric` and
`is_whitespace`, each on its table. -/
def every (text table : List Nat) : Bool := !text.isEmpty && text.all (within table)

/-- `is_alphanumeric(text)`. -/
def isAlphanumeric (alphabetic numeric text : List Nat) : Bool :=
  !text.isEmpty && text.all fun c => within alphabetic c || within numeric c

/-- Each function is whether the text isn't empty and each of its scalar values has the
property, or one of the two properties (std.text). -/
theorem every_iff {runs : List Run} (h : InOrder runs) (hl : runs.length < 2 ^ 24)
    (text : List Nat) :
    every text (runs.map Run.pack) = true ↔ text ≠ [] ∧ ∀ c ∈ text, ∃ r ∈ runs, r.Mem c := by
  simp only [every, Bool.and_eq_true, List.all_eq_true, within_iff h hl]
  cases text <;> simp

theorem isAlphanumeric_iff {letters numbers : List Run} (h1 : InOrder letters)
    (h2 : InOrder numbers) (l1 : letters.length < 2 ^ 24) (l2 : numbers.length < 2 ^ 24)
    (text : List Nat) :
    isAlphanumeric (letters.map Run.pack) (numbers.map Run.pack) text = true ↔
      text ≠ [] ∧ ∀ c ∈ text, (∃ r ∈ letters, r.Mem c) ∨ ∃ r ∈ numbers, r.Mem c := by
  simp only [isAlphanumeric, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    within_iff h1 l1, within_iff h2 l2]
  cases text <;> simp

/-- The property White_Space of the first scalar values: a tab to a carriage return, and a
space. A letter isn't one, and an empty text has none. -/
example : let runs : List Run := [⟨9, 4, false⟩, ⟨32, 0, false⟩]
    every [32, 9, 10] (runs.map Run.pack) = true ∧ every [32, 65] (runs.map Run.pack) = false ∧
      every [] (runs.map Run.pack) = false := by decide

end Stilt.Library.Unicode
