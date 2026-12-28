import Stilt.Library.Unicode

/-!
# Case mappings

`upper` and `lower` of `std.text` are `mapped`, each on its own tables (std.text): one of the
scalar values that become several, with what each becomes, and one of runs of scalar values
that a number is added to.
-/

namespace Stilt.Library.Unicode

open Encoding (Scalar)

/-- A run of scalar values, and what is added to each to give its mapping. -/
structure Shift extends Run where
  add : Int
  deriving DecidableEq, Repr

/-- `first << 42 | (last - first) << 22 | (step - 1) << 21 | add + 2^20`. -/
def Shift.pack (r : Shift) : Nat :=
  r.first <<< 42 ||| r.span <<< 22 ||| r.alternate.toNat <<< 21 ||| (r.add + 2 ^ 20).toNat

/-- A scalar value and the up to three that it becomes, 0 for none. -/
structure Special where
  key : Nat
  (a b c : Nat)
  deriving DecidableEq, Repr

/-- `a << 42 | b << 21 | c`. -/
def Special.pack (s : Special) : Nat := s.a <<< 42 ||| s.b <<< 21 ||| s.c

/-- The scalar values that a special one becomes. -/
def Special.to (s : Special) : List Nat := [s.a, s.b, s.c].filter (· ≠ 0)

/-- What `mapped` pushes for the scalar value `x`. A number that isn't a `u32` leaves `x`. -/
def mapOne (table keys to : List Nat) (x : Nat) : List Nat :=
  let at' := lastAtMost keys x
  if Lists.get keys at' = some x then
    let t := (Lists.get to at').getD 0
    [t >>> 42, (t >>> 21) &&& 2097151, t &&& 2097151].filter (· ≠ 0)
  else
    let r := (Lists.get table (lastAtMost table (x <<< 42 ||| 4398046511103))).getD 0
    let inside := decide (r ≠ 0) &&
      holds ((x : Int) - (r >>> 42 : Nat)) ((r >>> 22) &&& 1048575) ((r >>> 21) &&& 1)
    let add : Int := if inside then ((r &&& 2097151 : Nat) : Int) - 1048576 else 0
    [if IntTy.u32.Contains (x + add) then (x + add).toNat else x]

/-- `mapped(text, table, (keys, to))`. `str.from_code_points` gives a text when each number is
a scalar value. -/
def mapped (text table keys to : List Nat) : List Nat := Id.run do
  let mut out : List Nat := []
  for x in text do out := out ++ mapOne table keys to x
  return if ∀ c ∈ out, Scalar c then out else text

/-- Tables that pack `specials` and `shifts`, in order, whose mappings are scalar values. -/
structure Tables (specials : List Special) (shifts : List Shift) : Prop where
  specials_order : specials.Pairwise fun a b => a.key < b.key
  specials_length : specials.length < 2 ^ 24
  specials_scalar : ∀ s ∈ specials, Scalar s.a ∧ Scalar s.b ∧ Scalar s.c
  shifts_order : shifts.Pairwise fun a b => a.first + a.span < b.first
  shifts_length : shifts.length < 2 ^ 24
  shifts_span : ∀ r ∈ shifts, r.span < 2 ^ 20
  shifts_add : ∀ r ∈ shifts, -2 ^ 20 ≤ r.add ∧ r.add < 2 ^ 20
  shifts_scalar : ∀ r ∈ shifts, ∀ x, r.Mem x → 0 ≤ (x : Int) + r.add ∧ Scalar (x + r.add).toNat

theorem Shift.pack_eq {r : Shift} (hs : r.span < 2 ^ 20)
    (ha : -2 ^ 20 ≤ r.add ∧ r.add < 2 ^ 20) :
    r.pack = r.first * 2 ^ 42 + r.span * 2 ^ 22 + r.alternate.toNat * 2 ^ 21 +
      (r.add + 2 ^ 20).toNat := by
  have h1 : (r.add + 2 ^ 20).toNat < 2 ^ 21 := by omega
  have h2 : r.alternate.toNat ≤ 1 := by cases r.alternate <;> decide
  have h3 : r.alternate.toNat <<< 21 + (r.add + 2 ^ 20).toNat < 2 ^ 22 := by
    rw [Nat.shiftLeft_eq]; omega
  have h4 : r.span <<< 22 + (r.alternate.toNat <<< 21 + (r.add + 2 ^ 20).toNat) < 2 ^ 42 := by
    rw [Nat.shiftLeft_eq r.span]; omega
  unfold Shift.pack
  rw [Nat.or_assoc, Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt h1,
    ← Nat.shiftLeft_add_eq_or_of_lt h3, ← Nat.shiftLeft_add_eq_or_of_lt h4]
  simp only [Nat.shiftLeft_eq]
  omega

theorem Special.unpack {s : Special} (h : s.a < 2 ^ 21 ∧ s.b < 2 ^ 21 ∧ s.c < 2 ^ 21) :
    s.pack >>> 42 = s.a ∧ (s.pack >>> 21) &&& 2097151 = s.b ∧ s.pack &&& 2097151 = s.c := by
  have h1 : s.b <<< 21 + s.c < 2 ^ 42 := by rw [Nat.shiftLeft_eq]; omega
  have he : s.pack = s.a * 2 ^ 42 + s.b * 2 ^ 21 + s.c := by
    unfold Special.pack
    rw [Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt h.2.2, ← Nat.shiftLeft_add_eq_or_of_lt h1]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [he, show 2097151 = 2 ^ 21 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  omega

theorem scalar_lt {c : Nat} (h : Scalar c) : c < 2 ^ 21 := by unfold Encoding.Scalar at h; omega

section
variable {specials : List Special} {shifts : List Shift} (h : Tables specials shifts)
include h

/-- The search among the special scalar values finds one exactly when it is there. -/
theorem find_special (x : Nat) :
    (∃ (i : Nat) (hi : i < specials.length), specials[i].key = x ∧
        lastAtMost (specials.map Special.key) x = i) ∨
      (∀ s ∈ specials, s.key ≠ x) ∧
        Lists.get (specials.map Special.key) (lastAtMost (specials.map Special.key) x) ≠ some x := by
  have hs : (specials.map Special.key).Pairwise (· < ·) := List.pairwise_map.2 h.specials_order
  obtain ⟨h1, h2, h3⟩ := lastAtMost_spec hs (by simpa using h.specials_length) x
  simp only [List.length_map, List.getElem_map] at h2 h3
  by_cases hx : ∃ s ∈ specials, s.key = x
  · obtain ⟨s, hm, hk⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    refine .inl ⟨i, hi, hk, ?_⟩
    have h4 := (h3 i hi).1 (by omega)
    refine Decidable.byContradiction fun hne => ?_
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ lastAtMost (specials.map Special.key) x by omega)
    have hjl : j < specials.length := by omega
    have h5 := List.pairwise_iff_getElem.1 h.specials_order i j hi hjl (by omega)
    have h6 := (h3 j hjl).2 (by omega)
    omega
  · refine .inr ⟨fun s hs hk => hx ⟨s, hs, hk⟩, fun hg => hx ?_⟩
    have := mem_of_get hg
    obtain ⟨s, hs, hk⟩ := List.mem_map.1 this
    exact ⟨s, hs, hk⟩

/-- A scalar value of the first table becomes what the table gives. Another in a run becomes
its sum with the run's number, and one in neither stays. -/
theorem mapOne_spec {x : Nat} (hx : Scalar x) :
    let one := mapOne (shifts.map Shift.pack) (specials.map Special.key) (specials.map Special.pack) x
    (∀ s ∈ specials, s.key = x → one = s.to) ∧
      ((∀ s ∈ specials, s.key ≠ x) →
        (∀ r ∈ shifts, r.Mem x → one = [(x + r.add).toNat]) ∧
          ((∀ r ∈ shifts, ¬ r.Mem x) → one = [x])) := by
  have hkey := List.pairwise_iff_getElem.1 h.specials_order
  intro one
  have hxu : IntTy.u32.Contains ((x : Int) + 0) := by
    have := scalar_lt hx
    simp [IntTy.Contains, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega
  rcases find_special h x with ⟨i, hi, hk, hf⟩ | ⟨hn, hg⟩
  · refine ⟨fun s hs hsk => ?_, fun hn => absurd hk (hn _ (List.getElem_mem hi))⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    have hij : j = i := by
      rcases Nat.lt_trichotomy j i with hl | he | hl
      · have := hkey j i hj hi hl; omega
      · exact he
      · have := hkey i j hi hj hl; omega
    subst hij
    have hs' := h.specials_scalar _ (List.getElem_mem hj)
    obtain ⟨u1, u2, u3⟩ := Special.unpack ⟨scalar_lt hs'.1, scalar_lt hs'.2.1, scalar_lt hs'.2.2⟩
    have g1 : Lists.get (specials.map Special.key) ((j : Nat) : Int) = some x := by
      rw [get_nat (by simpa using hj), List.getElem_map, hk]
    have g2 : Lists.get (specials.map Special.pack) ((j : Nat) : Int) = some specials[j].pack := by
      rw [get_nat (by simpa using hj), List.getElem_map]
    show mapOne _ _ _ x = _
    unfold mapOne
    simp only [hf, g1, g2, ↓reduceIte, Option.getD_some, u1, u2, u3]
    rfl
  · refine ⟨fun s hs hsk => absurd hsk (hn s hs), fun _ => ?_⟩
    have hk : x <<< 42 ||| 4398046511103 = x * 2 ^ 42 + (2 ^ 42 - 1) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    have hp : ∀ r ∈ shifts, r.pack / 2 ^ 42 = r.first := by
      intro r hr
      have := h.shifts_span r hr
      have := h.shifts_add r hr
      have : r.alternate.toNat ≤ 1 := by cases r.alternate <;> decide
      rw [Shift.pack_eq (h.shifts_span r hr) (h.shifts_add r hr)]; omega
    have parts : ∀ i (hi : i < shifts.length),
        shifts[i].pack >>> 42 = shifts[i].first ∧
          (shifts[i].pack >>> 22) &&& 1048575 = shifts[i].span ∧
          (shifts[i].pack >>> 21) &&& 1 = shifts[i].alternate.toNat ∧
          ((shifts[i].pack &&& 2097151 : Nat) : Int) - 1048576 = shifts[i].add := by
      intro i hi
      have h1 := h.shifts_span _ (List.getElem_mem hi)
      have h2 := h.shifts_add _ (List.getElem_mem hi)
      have h3 : shifts[i].alternate.toNat ≤ 1 := by cases shifts[i].alternate <;> decide
      rw [show 1048575 = 2 ^ 20 - 1 from rfl, show 2097151 = 2 ^ 21 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_one_is_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Shift.pack_eq h1 h2]
      omega
    have stay : ∀ r : Nat, holds ((x : Int) - (r >>> 42 : Nat)) ((r >>> 22) &&& 1048575)
        ((r >>> 21) &&& 1) = false ∨ r = 0 →
        (Lists.get (shifts.map Shift.pack)
          (lastAtMost (shifts.map Shift.pack) (x <<< 42 ||| 4398046511103))).getD 0 = r →
        one = [x] := by
      intro r hr hg'
      show mapOne _ _ _ x = _
      unfold mapOne
      simp only [ite_eq_right hg, hg']
      have : (decide (r ≠ 0) && holds ((x : Int) - (r >>> 42 : Nat)) ((r >>> 22) &&& 1048575)
          ((r >>> 21) &&& 1)) = false := by
        rcases hr with hr | hr
        · rw [hr, Bool.and_false]
        · rw [decide_eq_false (not_not_intro hr), Bool.false_and]
      simp only [this, Bool.false_eq_true, ↓reduceIte, ite_eq_left hxu]
      simp
    rw [hk] at stay
    obtain ⟨hno, hf | ⟨i, hi, hm, hf⟩⟩ | ⟨i, hi, hm, hf⟩ :=
      find_run Shift.toRun h.shifts_order h.shifts_length hp x
    · refine ⟨fun r hr hm => absurd hm (hno r hr), fun _ => stay 0 (.inr rfl) ?_⟩
      rw [hf]; rfl
    · refine ⟨fun r hr hm => absurd hm (hno r hr), fun _ => stay shifts[i].pack (.inl ?_) ?_⟩
      · obtain ⟨p1, p2, p3, -⟩ := parts i hi
        rw [p1, p2, p3]
        exact Bool.eq_false_iff.2 fun hh => hm (holds_iff.1 hh)
      · rw [hf, get_nat (by simpa using hi), List.getElem_map]; rfl
    · refine ⟨fun r hr hmr => ?_, fun hno => absurd hm (hno _ (List.getElem_mem hi))⟩
      have hr' : r = shifts[i] := by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
        have := run_unique (runs := shifts.map Shift.toRun) ⟨List.pairwise_map.2 h.shifts_order,
          by simpa using h.shifts_span⟩ (i := j) (j := i) (by simpa using hj) (by simpa using hi)
          (x := x) (by simpa using hmr) (by simpa using hm)
        subst this; rfl
      subst hr'
      obtain ⟨p1, p2, p3, p4⟩ := parts i hi
      obtain ⟨s1, s2⟩ := h.shifts_scalar _ hr x hm
      have hu : IntTy.u32.Contains ((x : Int) + shifts[i].add) := by
        have := scalar_lt s2
        simp [IntTy.Contains, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega
      have hne : shifts[i].pack ≠ 0 := by
        intro h0
        rw [h0] at p1 p4
        have h1 : shifts[i].first = 0 := by rw [← p1]; rfl
        have h2 : shifts[i].add = -1048576 := by rw [← p4]; rfl
        have := scalar_lt hx
        have hm' := hm.2.1
        have := h.shifts_span _ hr
        omega
      have g : Lists.get (shifts.map Shift.pack) ((i : Nat) : Int) = some shifts[i].pack := by
        rw [get_nat (by simpa using hi), List.getElem_map]
      show mapOne _ _ _ x = _
      unfold mapOne
      simp only [ite_eq_right hg, hk, hf, g, Option.getD_some, p1, p2, p3, p4, holds_iff.2 hm, hne,
        ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, ite_eq_left hu]

/-- `upper` and `lower` replace each scalar value by its mapping in the tables, and keep their
order (std.text).

Missing from std.text: Unicode's data, which the functions take as tables here. -/
theorem mapped_eq {text : List Nat} (ht : ∀ c ∈ text, Scalar c) :
    mapped text (shifts.map Shift.pack) (specials.map Special.key) (specials.map Special.pack) =
      text.flatMap (mapOne (shifts.map Shift.pack) (specials.map Special.key)
        (specials.map Special.pack)) := by
  unfold mapped
  simp only [Id.run_bind, Id.run_pure, List.forIn_pure_yield_eq_foldl]
  rw [← List.flatMap_eq_foldl]
  refine ite_eq_left fun c hc => ?_
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨h1, h2⟩ := mapOne_spec h (ht x hx)
  by_cases hs : ∃ s ∈ specials, s.key = x
  · obtain ⟨s, hs, hk⟩ := hs
    rw [h1 s hs hk] at hc
    obtain ⟨ha, hb, hc'⟩ := h.specials_scalar s hs
    have := (List.mem_filter.1 hc).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  · obtain ⟨h3, h4⟩ := h2 fun s hs' hk => hs ⟨s, hs', hk⟩
    by_cases hr : ∃ r ∈ shifts, r.Mem x
    · obtain ⟨r, hr, hm⟩ := hr
      rw [h3 r hr hm] at hc
      rw [List.mem_singleton.1 hc]; exact (h.shifts_scalar r hr x hm).2
    · rw [h4 fun r hr' hm => hr ⟨r, hr', hm⟩] at hc
      rw [List.mem_singleton.1 hc]; exact ht x hx

end

/-- `"straße"` becomes `"STRASSE"` with the uppercase of `a` to `z` and of `ß`, and
`"\u{1c6}"`, whose uppercase is two before it, becomes it. -/
example :
    let shifts : List Shift := [⟨⟨97, 25, false⟩, -32⟩, ⟨⟨454, 0, false⟩, -2⟩]
    let specials : List Special := [⟨223, 83, 83, 0⟩]
    mapped [115, 116, 114, 97, 223, 101] (shifts.map Shift.pack) (specials.map Special.key)
        (specials.map Special.pack) = [83, 84, 82, 65, 83, 83, 69] ∧
      mapped [454, 49] (shifts.map Shift.pack) (specials.map Special.key)
        (specials.map Special.pack) = [452, 49] := by decide

end Stilt.Library.Unicode
