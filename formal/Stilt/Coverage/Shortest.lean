import Stilt.Coverage.Digits

/-!
# The digits that a float prints with

`shortest_spec` proves what numbers.float-digits says of the digits of every finite float but
zero: they read back as the float, no string of fewer digits does, none of as many is nearer the
float's exact value, and of two as near the last digit is even. A string is any digits at any
power of ten, so the claim is over all of them and not only those with the float's exponent.

A tie between `9` and `10`, which is the one-digit string `1` a power higher, would have no even
last digit. `no_nine` proves that no float is halfway between them when its digits are that few.
-/

namespace Stilt.Coverage

variable {F : BinaryFormat} {m : Nat} {e k : Int} {lower : Bool}

/-- The digits `d`, `n` of them, at the exponent `k` are those that numbers.float-digits describes
for the float `m × 2^e`. -/
structure Shortest (F : BinaryFormat) (m : Nat) (e : Int) (d n : Nat) (k : Int) : Prop where
  /-- `d` has `n` digits, and the first isn't zero. -/
  digits : 0 < n ∧ 10 ^ (n - 1) ≤ d ∧ d < 10 ^ n
  /-- `0.d × 10^k` rounds to the float. -/
  back : Nearest F (dec d (k - n)) m e
  /-- A string of `j` digits that does has `j ≥ n`. -/
  short : ∀ c q j, c < 10 ^ j → Nearest F (dec c q) m e → n ≤ j
  /-- Of the strings of `n` digits that do, none is nearer, and of two as near `d` is even. -/
  near : ∀ c q, c < 10 ^ n → Nearest F (dec c q) m e →
    away (bin m e) (dec d (k - n)) ≤ away (bin m e) (dec c q) ∧
      (away (bin m e) (dec d (k - n)) = away (bin m e) (dec c q) → dec c q = dec d (k - n) ∨ d % 2 = 0)

/-! ## Powers of ten -/

theorem lt_of_le_lt {a b c : Rat} (h : a ≤ b) (h' : b < c) : a < c := by grind

theorem le_or_le (a b : Rat) : a ≤ b ∨ b ≤ a := by grind

theorem ten_le {p q : Int} (h : p ≤ q) : (10 : Rat) ^ p ≤ 10 ^ q := by
  have hs := pow_split (b := 10) (by decide) h
  rw [show ((10 : Nat) : Rat) = 10 from rfl] at hs
  have h1 : ((1 : Nat) : Rat) ≤ ((10 ^ (q - p).toNat : Nat) : Rat) :=
    Rat.natCast_le_natCast.2 (Nat.one_le_pow _ _ (by decide))
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (dec_pow_pos p))
  rw [hs]
  simpa using this

theorem dec_ten (j : Nat) (p : Int) : dec (10 ^ j) p = 10 ^ (p + j) := by
  rw [dec, Rat.natCast_pow, show ((10 : Nat) : Rat) = 10 from rfl, Rat.zpow_add (by decide), Rat.zpow_natCast]
  grind

/-- A string of `j` digits that isn't below `10^(k-1)` is a whole number of `10^(k-j)`. -/
theorem align {c j : Nat} {q : Int} (hc : c < 10 ^ j) (h : (10 : Rat) ^ (k - 1) ≤ dec c q) :
    ∃ c', dec c q = dec c' (k - j) := by
  have hlt : dec c q < 10 ^ (q + j) := by
    rw [← dec_ten]
    exact (Rat.mul_lt_mul_right (dec_pow_pos q)).2 (Rat.natCast_lt_natCast.2 hc)
  have hq : k - j ≤ q := by
    rcases Int.lt_or_le (k - 1) (q + j) with h' | h'
    · omega
    · exact absurd (lt_of_le_lt h hlt) (Rat.not_lt.2 (ten_le h'))
  refine ⟨c * 10 ^ (q - (k - j)).toNat, ?_⟩
  have hs := pow_split (b := 10) (by decide) hq
  rw [show ((10 : Nat) : Rat) = 10 from rfl] at hs
  rw [dec, dec, hs, Rat.natCast_mul]
  grind

/-! ## One length after another -/

/-- The digits of the float at the precision `10^(k - (i+1))`, the last cut off. -/
def floorAt (m : Nat) (e k : Int) (i : Nat) : Nat :=
  let p := k - (i + 1 : Nat)
  (m * 2 ^ e.toNat * 10 ^ (-p).toNat) / (2 ^ (-e).toNat * 10 ^ p.toNat)

theorem floorAt_spec (m : Nat) (e k : Int) (i : Nat) :
    dec (floorAt m e k i) (k - (i + 1 : Nat)) ≤ bin m e ∧
      bin m e < dec (floorAt m e k i + 1) (k - (i + 1 : Nat)) := by
  unfold floorAt
  generalize k - (i + 1 : Nat) = p
  have hB : 0 < 2 ^ (-e).toNat * 10 ^ p.toNat :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h1 := Nat.div_mul_le_self (m * 2 ^ e.toNat * 10 ^ (-p).toNat) (2 ^ (-e).toNat * 10 ^ p.toNat)
  have h2 := Nat.lt_div_mul_add (a := m * 2 ^ e.toNat * 10 ^ (-p).toNat) hB
  generalize m * 2 ^ e.toNat * 10 ^ (-p).toNat / (2 ^ (-e).toNat * 10 ^ p.toNat) = d at *
  constructor
  · refine Rat.not_lt.1 fun h => ?_
    have := compareScaled_gt.2 h
    rw [compareScaled, Nat.compare_eq_gt] at this
    rw [Nat.mul_comm (2 ^ (-e).toNat), ← Nat.mul_assoc] at h1
    omega
  · rw [← compareScaled_gt, compareScaled, Nat.compare_eq_gt]
    rw [Nat.mul_comm (2 ^ (-e).toNat), ← Nat.mul_assoc] at h2
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- The digits cut off are `i + 1`, the first not zero, when `k` is the float's exponent. -/
theorem floorAt_digits (hk : (10 : Rat) ^ (k - 1) ≤ bin m e ∧ bin m e < 10 ^ k) (i : Nat) :
    10 ^ i ≤ floorAt m e k i ∧ floorAt m e k i < 10 ^ (i + 1) := by
  obtain ⟨h1, h2⟩ := floorAt_spec m e k i
  constructor
  · have : dec (10 ^ i) (k - (i + 1 : Nat)) < dec (floorAt m e k i + 1) (k - (i + 1 : Nat)) := by
      rw [dec_ten, show k - (i + 1 : Nat) + i = k - 1 by omega]
      exact lt_of_le_lt hk.1 h2
    have := Rat.not_le.2 this
    rw [dec_le] at this
    omega
  · have : dec (floorAt m e k i) (k - (i + 1 : Nat)) < dec (10 ^ (i + 1)) (k - (i + 1 : Nat)) := by
      rw [dec_ten, show k - (i + 1 : Nat) + (i + 1 : Nat) = k by omega]
      exact lt_of_le_lt h1 hk.2
    have := Rat.not_le.2 this
    rw [dec_le] at this
    omega

theorem findSome_first {β : Type} (f : Nat → Option β) : ∀ N, (∃ i < N, f i ≠ none) →
    ∃ i < N, ∃ b, f i = some b ∧ (List.range N).findSome? f = some b ∧ ∀ j < i, f j = none
  | 0, ⟨_, h, _⟩ => nomatch h
  | N + 1, h => by
    rw [List.range_succ, List.findSome?_append]
    by_cases hN : ∃ i < N, f i ≠ none
    · obtain ⟨i, hi, b, hb, hs, hj⟩ := findSome_first f N hN
      exact ⟨i, by omega, b, hb, by rw [hs]; rfl, hj⟩
    · have hnone : ∀ j < N, f j = none := fun j hj => Decidable.not_not.1 fun h' => hN ⟨j, hj, h'⟩
      obtain ⟨i, hi, hf⟩ := h
      have : i = N := by
        rcases Nat.lt_or_ge i N with h' | h'
        · exact absurd (hnone i h') hf
        · omega
      subst this
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hf
      refine ⟨i, by omega, b, hb, ?_, hnone⟩
      rw [List.findSome?_eq_none_iff.2 fun j hj => hnone j (List.mem_range.1 hj)]
      simp [hb]

/-- Zero doesn't read back as a float that isn't zero. -/
theorem not_back_zero (hm : 0 < m) (q : Int) : ¬ Back m e lower 0 q := by
  rw [Back, readsBack_iff hm]
  have hp := bin_pow_pos e
  have h1 : ((1 : Nat) : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.2 hm
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  have h0 : dec 0 q = 0 := by simp [dec]
  rw [h0, bin]
  simp at this
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

/-- A string of `j` digits that reads back gives one at the float's own exponent. -/
theorem reach (hm : 0 < m) (hk : (10 : Rat) ^ (k - 1) ≤ bin m e) {c j : Nat} {q : Int} (hc : c < 10 ^ j)
    (h : Back m e lower c q) : 0 < j ∧ ∃ c', Back m e lower c' (k - j) := by
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : c = 0 := by simpa using hc
      exact absurd (this ▸ h) (not_back_zero hm q)
    · exact hj
  refine ⟨hj, ?_⟩
  rcases le_or_le ((10 : Rat) ^ (k - 1)) (dec c q) with hle | hle
  · obtain ⟨c', hc'⟩ := align hc hle
    refine ⟨c', ?_⟩
    rw [Back, readsBack_iff hm] at *
    rwa [← hc']
  · refine ⟨10 ^ (j - 1), back_between hm h (.inl ?_)⟩
    rw [dec_ten, show k - j + ((j - 1 : Nat) : Int) = k - 1 by omega]
    exact ⟨hle, hk⟩

/-! ## The shortest -/

/-- As many digits as the significand has bits always read back. -/
theorem enough (hb : 2 ≤ F.bits) (h : Finite F m e) (hm : 0 < m)
    (hk : (10 : Rat) ^ (k - 1) ≤ bin m e ∧ bin m e < 10 ^ k) :
    ∃ c, Back m e lower c (k - (F.bits + 1 : Nat)) := by
  have hs := floorAt_spec m e k F.bits
  refine ⟨floorAt m e k F.bits, (readsBack_iff hm e lower _ _).2 ?_⟩
  rw [dec_succ] at hs
  generalize dec (floorAt m e k F.bits) (k - (F.bits + 1 : Nat)) = x at *
  have hsmall : (10 : Rat) ^ (k - (F.bits + 1 : Nat)) ≤ 1 / 8 * 2 ^ e := by
    have h8 : ∀ b ≥ 2, 2 ^ (b + 1) * 8 ≤ 10 ^ b := by
      intro b hb
      induction b with
      | zero => omega
      | succ b ih =>
        rcases Nat.lt_or_ge b 2 with h2 | h2
        · have : b = 1 := by omega
          subst this; decide
        · have := ih h2
          rw [Nat.pow_succ 2 (b + 1), Nat.pow_succ 10 b]
          omega
    have h1 := Rat.natCast_le_natCast.2 (h8 F.bits hb)
    have h2 := Rat.natCast_lt_natCast.2 h.fits
    have h3 := pow_split (b := 10) (by decide) (show k - (F.bits + 1 : Nat) ≤ k - 1 by omega)
    rw [show (k - 1 - (k - (F.bits + 1 : Nat))).toNat = F.bits by omega, show ((10 : Nat) : Rat) = 10 from rfl] at h3
    have hp := bin_pow_pos e
    have hq := dec_pow_pos (k - (F.bits + 1 : Nat))
    have h4 := (Rat.mul_lt_mul_right hp).2 h2
    have h5 := hk.1
    rw [h3] at h5
    rw [bin] at h5
    rw [Rat.natCast_mul] at h1
    generalize (10 : Rat) ^ (k - (F.bits + 1 : Nat)) = u at *
    generalize (((2 : Nat) ^ (F.bits + 1) : Nat) : Rat) = w at *
    generalize ((10 ^ F.bits : Nat) : Rat) = t at *
    have h6 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hq)
    have hw : 0 < w := lt_of_le_lt (by exact_mod_cast Nat.zero_le m) h2
    refine Rat.not_lt.1 fun hc => ?_
    have h7 := (Rat.mul_lt_mul_right hw).2 hc
    simp at h6
    grind
  have hp := bin_pow_pos e
  cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

/-- A power of two times 19 isn't a multiple of 5. -/
theorem five_not (j : Nat) : 19 * 2 ^ j % 5 ≠ 0 := by
  have : 2 ^ j % 5 ≠ 0 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  omega

/-- No float whose digits are so few is halfway between `9` and `10` at a power of ten. -/
theorem no_nine (hb : 4 ≤ F.bits) (he : F.minExp ≤ -5) (h : Finite F m e) (hm : 0 < m)
    (h9 : Back m e lower 9 k) : 2 * bin m e ≠ dec 19 k := by
  intro hv
  have hp := bin_pow_pos e
  have hm9 : m < 10 := by
    have h9 := (readsBack_iff hm e lower 9 k).1 h9
    have h19 : dec 19 k = 19 * 10 ^ k := by simp [dec]
    have h9' : dec 9 k = 9 * 10 ^ k := by simp [dec]
    rw [h19] at hv
    rw [h9'] at h9
    have : (10 : Rat) ^ k ≤ 2 ^ e := by
      cases lower <;> simp only [Bool.false_eq_true, ↓reduceIte] at h9 <;> grind
    rw [bin] at hv
    refine Rat.natCast_lt_natCast.1 ((Rat.mul_lt_mul_right hp).1 ?_)
    simp
    grind
  have h16 : 2 ^ 4 ≤ 2 ^ F.bits := Nat.pow_le_pow_right (by decide) hb
  have hmin : e = F.minExp := h.normal.resolve_left (by omega)
  rw [← bin_double, eq_comm, ← compareScaled_eq, compareScaled, Nat.compare_eq_eq,
    show e.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at hv
  rcases Int.lt_or_le k 0 with hk | hk
  · rw [show k.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one,
      show (-k).toNat = (-k).toNat - 1 + 1 by omega, Nat.pow_succ] at hv
    refine five_not (-e).toNat ?_
    rw [hv, ← Nat.mul_assoc]
    omega
  · rw [show (-k).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at hv
    have h1 : 1 ≤ 10 ^ k.toNat := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ 5 ≤ 2 ^ (-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 19) h1) h2
    omega

theorem back_dec {c c' : Nat} {q q' : Int} (hm : 0 < m) (h : dec c q = dec c' q') (hb : Back m e lower c q) :
    Back m e lower c' q' := by
  rw [Back, readsBack_iff hm] at *
  rwa [← h]

/-- **A finite float prints with the shortest digits that read back as it, the nearest of those, and
the even ones of two as near** (numbers.float-digits). -/
theorem shortest_spec (hb : 4 ≤ F.bits) (he : F.minExp ≤ -5) (h : Finite F m e) (hm : 0 < m)
    (hl : -1150 ≤ (Nat.log2 m : Int) + e) (hu : (Nat.log2 m : Int) + e < 1150) :
    let r := F.shortest m e (decide (m = 2 ^ F.bits ∧ F.minExp < e))
    ∃ n, Shortest F m e r.1 n r.2 := by
  intro r
  have hk := decimalExponent_spec hm hl hu
  have back := fun c p => readsBack_nearest h hm c p
  generalize hlow : decide (m = 2 ^ F.bits ∧ F.minExp < e) = lower at *
  generalize hke : FloatDigits.decimalExponent m e = k at *
  -- The first length at which a string reads back.
  let f : Nat → Option (Nat × Int) := fun i =>
    (FloatDigits.pick m e lower (floorAt m e k i) (k - (i + 1 : Nat))).map fun c =>
      if c = 10 ^ (i + 1) then (1, k + 1) else (c, k)
  have some_of : ∀ i, (∃ c, Back m e lower c (k - (i + 1 : Nat))) → f i ≠ none := by
    rintro i ⟨c, hc⟩ hn
    have hs := floorAt_spec m e k i
    exact (pick_spec hm hs.1 hs.2).2 (by simpa [f] using hn) c hc
  obtain ⟨i, -, b, hfi, hr, hfirst⟩ := findSome_first f (F.bits + 1)
    ⟨F.bits, by omega, some_of _ (enough (by omega) h hm hk)⟩
  have hrb : r = b := by
    show (F.shortest m e _) = b
    unfold BinaryFormat.shortest
    simp only [hlow, hke]
    show ((List.range (F.bits + 1)).findSome? f).getD (m, k) = b
    rw [hr]
    rfl
  have least : ∀ c q j, c < 10 ^ j → Back m e lower c q → i + 1 ≤ j := by
    intro c q j hc hq
    obtain ⟨hj, hc'⟩ := reach hm hk.1 hc hq
    rcases Nat.lt_or_ge (j - 1) i with hi | hi
    · refine absurd (hfirst _ hi) (some_of _ ?_)
      rwa [show j - 1 + 1 = j by omega]
    · omega
  have hs := floorAt_spec m e k i
  obtain ⟨c, hc, hbc⟩ := Option.map_eq_some_iff.1 hfi
  obtain ⟨hcd, best⟩ := (pick_spec hm hs.1 hs.2).1 c hc
  have hdig := floorAt_digits hk i
  -- The best of a precision is the best of every string of as many digits.
  have near : ∀ c' q, c' < 10 ^ (i + 1) → Back m e lower c' q →
      away (bin m e) (dec c (k - (i + 1 : Nat))) ≤ away (bin m e) (dec c' q) ∧
      (away (bin m e) (dec c (k - (i + 1 : Nat))) = away (bin m e) (dec c' q) →
        ∃ c'', dec c' q = dec c'' (k - (i + 1 : Nat)) ∧ Back m e lower c'' (k - (i + 1 : Nat)) ∧ (c'' = c ∨ c % 2 = 0)) := by
    intro c' q hc' hq
    rcases le_or_le ((10 : Rat) ^ (k - 1)) (dec c' q) with hle | hle
    · obtain ⟨c'', hv⟩ := align (k := k) hc' hle
      have hb' := back_dec hm hv hq
      have hn := best.near c'' hb'
      rw [hv]
      exact ⟨hn.1, fun h => ⟨c'', rfl, hb', hn.2 h⟩⟩
    · have hone : Back m e lower 1 (k - 1) := back_between hm hq (.inl (by rw [one_dec]; exact ⟨hle, hk.1⟩))
      have hi := least 1 (k - 1) 1 (by decide) hone
      have hi0 : i = 0 := by omega
      subst hi0
      have hn := (best.near 1 hone).1
      by_cases heq : dec c' q = 10 ^ (k - 1)
      · have hv : dec c' q = dec 1 (k - (0 + 1 : Nat)) := by rw [heq, ← one_dec]; rfl
        have hn := best.near 1 hone
        rw [hv]
        exact ⟨hn.1, fun h => ⟨1, rfl, hone, hn.2 h⟩⟩
      · have : away (bin m e) (dec 1 (k - 1)) < away (bin m e) (dec c' q) := by
          have h1 := hk.1
          rw [one_dec]
          unfold away
          grind
        exact ⟨Rat.le_of_lt (lt_of_le_lt hn this), fun h => absurd (lt_of_le_lt hn this) (by
          rw [h]; exact Rat.lt_irrefl)⟩
  rw [hrb, ← hbc]
  by_cases hten : c = 10 ^ (i + 1)
  · have hv : dec 1 k = dec c (k - (i + 1 : Nat)) := by
      rw [hten, dec_ten, one_dec, show k - (i + 1 : Nat) + (i + 1 : Nat) = k by omega]
    have hi0 : i = 0 := by
      have := least 1 k 1 (by decide) (back_dec hm hv.symm best.back)
      omega
    subst hi0
    refine ⟨1, ?_⟩
    rw [ite_eq_left hten]
    have hk1 : k + 1 - ((1 : Nat) : Int) = k := by omega
    refine ⟨⟨by decide, Nat.le_refl 1, show 1 < 10 from by decide⟩, ?_,
      fun c q j hc hq => least c q j hc ((back c q).2 hq), fun c' q hc' hq => ?_⟩
    · rw [hk1]
      exact (back 1 k).1 (back_dec hm hv.symm best.back)
    · have hn := near c' q hc' ((back c' q).2 hq)
      rw [hk1, hv]
      refine ⟨hn.1, fun heq => ?_⟩
      obtain ⟨c'', hc'', hb'', -⟩ := hn.2 heq
      rw [hc''] at heq ⊢
      -- Two as near would be `9` and `10`.
      refine .inl ?_
      have hc10 : c = 10 := hten
      subst hc10
      have hd9 : floorAt m e k 0 = 9 := by have := hdig.2; omega
      rw [hd9] at hs
      refine Decidable.byContradiction fun hne => ?_
      have hne' : c'' ≠ 10 := fun h => hne (by rw [h])
      rcases Nat.lt_or_ge c'' 10 with hlt | hge
      · have h9 : Back m e lower 9 (k - (0 + 1 : Nat)) :=
          back_between hm hb'' (.inl ⟨(dec_le _).2 (by omega), hs.1⟩)
        have hn9 := (best.near 9 h9).1
        have hle := (dec_le (k - (0 + 1 : Nat))).2 (show c'' ≤ 9 by omega)
        refine no_nine hb he h hm h9 ?_
        have hmid := dec_middle 9 (k - (0 + 1 : Nat))
        rw [show 2 * 9 + 1 = 19 from rfl] at hmid
        rw [hmid]
        unfold away at *
        grind
      · have h11 := (dec_le (k - (0 + 1 : Nat))).2 (show 11 ≤ c'' by omega)
        have hs11 := dec_succ 10 (k - (0 + 1 : Nat))
        have := dec_pow_pos (k - (0 + 1 : Nat))
        unfold away at heq
        grind
  · refine ⟨i + 1, ?_⟩
    rw [ite_eq_right hten]
    refine ⟨⟨by omega, by rw [Nat.add_sub_cancel]; omega, by omega⟩, (back _ _).1 best.back,
      fun c q j hc hq => least c q j hc ((back c q).2 hq), fun c' q hc' hq => ?_⟩
    have hn := near c' q hc' ((back c' q).2 hq)
    refine ⟨hn.1, fun heq => ?_⟩
    obtain ⟨c'', hc'', -, h | h⟩ := hn.2 heq
    · exact .inl (by rw [hc'', h])
    · exact .inr h

end Stilt.Coverage
