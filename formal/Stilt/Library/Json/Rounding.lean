import Stilt.Coverage.FloatText

/-!
# The float nearest a decimal

`magnitude F c q` gives the bits of the float of the format `F` nearest `c × 10^q`, with natural
numbers alone. `magnitude_nearest` proves that it is the one that IEEE 754 defines, to nearest with
ties to even, and `Nearest.unique` that there is no other. So a text that is read by `magnitude` is
rounded once, from its own value.
-/

namespace Stilt.Library.Json

open Coverage (Finite Nearest dec bin away)

/-- `c × 10^q` in units of the format's least float, as a fraction. -/
def inUnits (F : BinaryFormat) (c : Nat) (q : Int) : Nat × Nat :=
  (c * 10 ^ q.toNat * 2 ^ (-F.minExp).toNat, 10 ^ (-q).toNat)

/-- How many places the last bit of the nearest float stands above that of the least float. -/
def place (F : BinaryFormat) (N D : Nat) : Nat := (N / D).log2 - F.bits

/-- `N / D` divided by `2^s`, rounded to nearest with ties to even. -/
def quotient (N D s : Nat) : Nat :=
  if D * 2 ^ s < 2 * (N % (D * 2 ^ s)) ∨
      2 * (N % (D * 2 ^ s)) = D * 2 ^ s ∧ N / (D * 2 ^ s) % 2 = 1 then N / (D * 2 ^ s) + 1
  else N / (D * 2 ^ s)

/-- The bits of a float without its sign: a significand of `F.bits + 1` bits adds 1 to the
exponent's field. -/
def pack (F : BinaryFormat) (m : Nat) (e : Int) : Nat := (e - F.minExp).toNat * 2 ^ F.bits + m

/-- The bits of the float nearest `c × 10^q`, without a sign. Past the largest finite float, they
are those of no finite float of the format. -/
def magnitude (F : BinaryFormat) (c : Nat) (q : Int) : Nat :=
  let (N, D) := inUnits F c q
  place F N D * 2 ^ F.bits + quotient N D (place F N D)

/-! ## One nearest float -/

variable {F : BinaryFormat} {m m' : Nat} {e e' : Int} {x : Rat}

/-- A number is one float at most: its significand and its exponent follow from it. -/
theorem Finite.unique (h : Finite F m e) (h' : Finite F m' e') (hv : bin m e = bin m' e') :
    m = m' ∧ e = e' := by
  have key : ∀ {m m' : Nat} {e e' : Int}, Finite F m e → Finite F m' e' → bin m e = bin m' e' →
      ¬ e' < e := by
    intro m m' e e' h h' hv hlt
    have hn := h.normal.resolve_right (by have := h'.least; omega)
    have hb := Coverage.below_normal h' hlt
    have hp := Coverage.bin_pow_pos e
    have hq := Coverage.bin_pow_pos (e - 1)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hn) (Rat.le_of_lt hp)
    rw [← hv, bin] at hb
    grind
  have he : e = e' := by
    have h₁ := key h h' hv
    have h₂ := key h' h hv.symm
    omega
  subst he
  refine ⟨?_, rfl⟩
  have hp := Coverage.bin_pow_pos e
  have hmul : (m : Rat) = m' := by
    simp only [bin] at hv
    generalize (2 : Rat) ^ e = p at *
    have : p ≠ 0 := by grind
    grind
  exact Rat.natCast_inj.1 hmul

/-- **A number has one nearest float** (numbers.ieee-754): ties to even leave no choice. -/
theorem Nearest.unique (h : Finite F m e) (h' : Finite F m' e') (hx : Nearest F x m e)
    (hx' : Nearest F x m' e') : m = m' ∧ e = e' := by
  have key : ∀ {m m' : Nat} {e e' : Int}, Finite F m e → Finite F m' e' → Nearest F x m e →
      Nearest F x m' e' → ¬ bin m e < bin m' e' := by
    intro m m' e e' h h' hx hx' hlt
    obtain ⟨m₁, e₁, h₁, hv₁⟩ := Coverage.exists_above h
    have hp := Coverage.bin_pow_pos e
    have hle := Coverage.next_above h h' hlt
    have a := hx m' e' h'
    have b := hx' m e h
    have a₁ := hx m₁ e₁ h₁
    have he : away x (bin m e) = away x (bin m' e') := by grind
    have hm : m % 2 = 0 := (a.2 he).resolve_left (by grind)
    have hm' : m' % 2 = 0 := (b.2 he.symm).resolve_left (by grind)
    have hv : bin m' e' = bin m₁ e₁ := by
      rw [hv₁] at a₁ ⊢
      unfold away at he a₁ a b
      grind
    obtain ⟨rfl, rfl⟩ := Finite.unique h' h₁ hv
    -- The float above an even one is odd, or the first of the next power of two.
    by_cases hlast : m + 1 < 2 ^ (F.bits + 1)
    · have hs : Finite F (m + 1) e := ⟨hlast, h.least, h.normal.imp_left (by omega)⟩
      have : bin (m + 1) e = bin m' e' := by
        rw [hv₁, bin, bin, Rat.natCast_add]; grind
      obtain ⟨rfl, _⟩ := Finite.unique hs h' this
      omega
    · have := h.fits
      have : m + 1 = 2 * 2 ^ F.bits := by rw [Nat.pow_succ] at *; omega
      omega
  refine Finite.unique h h' ?_
  have h₁ := key h h' hx hx'
  have h₂ := key h' h hx' hx
  grind

/-! ## The function gives it -/

section
variable {c : Nat} {q : Int} {N D s : Nat}

/-- The units compare with a float as the decimal does. -/
theorem units_scale (hmin : F.minExp ≤ 0) (hu : inUnits F c q = (N, D)) (k s : Nat) :
    dec c q * (4 * D) = ((4 * N : Nat) : Rat) * 2 ^ F.minExp ∧
      bin k (F.minExp + s - 2) * (4 * D) = ((k * (D * 2 ^ s) : Nat) : Rat) * 2 ^ F.minExp := by
  have h10 := Coverage.pow_toNat (b := 10) (by decide) q
  have h2 := Coverage.pow_toNat (b := 2) (by decide) F.minExp
  rw [show F.minExp.toNat = 0 by omega, Rat.pow_zero] at h2
  simp only [inUnits, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  constructor
  · simp only [dec, Rat.natCast_mul, Rat.natCast_pow]
    rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((2 : Nat) : Rat) = 2 from rfl,
      show ((4 : Nat) : Rat) = 4 from rfl]
    grind
  · have h4 : (2 : Rat) ^ (F.minExp + s) = 4 * 2 ^ (F.minExp + s - 2) := by
      rw [show F.minExp + s = F.minExp + s - 2 + 1 + 1 by omega, Rat.zpow_add_one (by decide),
        Rat.zpow_add_one (by decide), show F.minExp + s - 2 + 1 + 1 - 2 = F.minExp + s - 2 by omega]
      grind
    rw [Rat.zpow_add (by decide), Rat.zpow_natCast] at h4
    simp only [bin, Rat.natCast_mul, Rat.natCast_pow]
    rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((2 : Nat) : Rat) = 2 from rfl]
    grind

theorem units_pos (hu : inUnits F c q = (N, D)) : 0 < D := by
  simp only [inUnits, Prod.mk.injEq] at hu
  rw [← hu.2]; exact Nat.pow_pos (by decide)

theorem units_compare (hmin : F.minExp ≤ 0) (hu : inUnits F c q = (N, D)) (k s : Nat) :
    (dec c q < bin k (F.minExp + s - 2) ↔ 4 * N < k * (D * 2 ^ s)) ∧
      (bin k (F.minExp + s - 2) < dec c q ↔ k * (D * 2 ^ s) < 4 * N) := by
  obtain ⟨h₁, h₂⟩ := units_scale hmin hu k s
  have hD : (0 : Rat) < 4 * D := by
    have : ((0 : Nat) : Rat) < D := Rat.natCast_lt_natCast.2 (units_pos hu)
    rw [show ((0 : Nat) : Rat) = 0 from rfl] at this
    grind
  have hp := Coverage.bin_pow_pos F.minExp
  constructor
  · rw [← Rat.mul_lt_mul_right hD, h₁, h₂, Rat.mul_lt_mul_right hp, Rat.natCast_lt_natCast]
  · rw [← Rat.mul_lt_mul_right hD, h₁, h₂, Rat.mul_lt_mul_right hp, Rat.natCast_lt_natCast]

/-- The last place is one where the quotient has the bits of a significand, and no more. -/
theorem quotient_bounds (hs : s = place F N D) :
    N / (D * 2 ^ s) < 2 ^ (F.bits + 1) ∧ (0 < s → 2 ^ F.bits ≤ N / (D * 2 ^ s)) := by
  rw [← Nat.div_div_eq_div_mul]
  unfold place at hs
  generalize N / D = t at *
  have hlt : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  · intro h0
    have ht : t ≠ 0 := by rintro rfl; simp at hs; omega
    have := Nat.log2_self_le ht
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add]
    rwa [show F.bits + s = t.log2 by omega]

/-- What is at most half of the least float is nearest 0. -/
theorem nearest_zero {x : Rat} (hx : x ≤ bin 2 (F.minExp - 2)) :
    Nearest F x 0 F.minExp := by
  intro m' e' h'
  obtain ⟨n, hn⟩ := Coverage.units_of (m' := m') h'.least
  have hp := Coverage.bin_pow_pos F.minExp
  have h4 : (2 : Rat) ^ F.minExp = 4 * 2 ^ (F.minExp - 2) := by
    rw [show F.minExp = F.minExp - 2 + 1 + 1 by omega, Rat.zpow_add_one (by decide),
      Rat.zpow_add_one (by decide), show F.minExp - 2 + 1 + 1 - 2 = F.minExp - 2 by omega]
    grind
  have hz : bin 0 F.minExp = 0 := by simp [bin]
  have h2 : bin 2 (F.minExp - 2) = 2 * 2 ^ (F.minExp - 2) := rfl
  refine ⟨?_, fun _ => .inr rfl⟩
  rw [hn, hz]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have : ((1 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.2 hpos
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
    rw [show ((1 : Nat) : Rat) = 1 from rfl] at this
    unfold away
    split <;> split <;> grind

/-- **`magnitude` gives the bits of the float nearest `c × 10^q`** (numbers.ieee-754), counting on
past the format's largest finite float. -/
theorem magnitude_nearest (hb : 1 ≤ F.bits) (hmin : F.minExp ≤ 0) (c : Nat) (q : Int) :
    ∃ m e, Finite F m e ∧ Nearest F (dec c q) m e ∧ magnitude F c q = pack F m e := by
  obtain ⟨⟨N, D⟩, hu⟩ : ∃ p, inUnits F c q = p := ⟨_, rfl⟩
  have hD := units_pos hu
  obtain ⟨s, hs⟩ : ∃ s, s = place F N D := ⟨_, rfl⟩
  obtain ⟨hlt, hge⟩ := quotient_bounds hs
  have hcmp := fun k => units_compare hmin hu k s
  have hmag : magnitude F c q = s * 2 ^ F.bits + quotient N D s := by
    unfold magnitude; rw [hu, hs]
  have hU : 0 < D * 2 ^ s := Nat.mul_pos hD (Nat.pow_pos (by decide))
  have hdiv := Nat.div_add_mod N (D * 2 ^ s)
  have hmod := Nat.mod_lt N hU
  -- A quotient whose half-units on each side hold `N` is the nearest float.
  have near : ∀ {m : Nat} {e : Int} {lo hi : Nat} {lower : Bool}, Finite F m e → 0 < m →
      lower = decide (m = 2 ^ F.bits ∧ F.minExp < e) →
      bin (4 * m - (if lower then 1 else 2)) (e - 2) = bin lo (F.minExp + s - 2) →
      bin (4 * m + 2) (e - 2) = bin hi (F.minExp + s - 2) →
      (lo * (D * 2 ^ s) < 4 * N ∨ lo * (D * 2 ^ s) = 4 * N ∧ m % 2 = 0) →
      (4 * N < hi * (D * 2 ^ s) ∨ hi * (D * 2 ^ s) = 4 * N ∧ m % 2 = 0) →
      Nearest F (dec c q) m e := by
    intro m e lo hi lower hf hm hl elo ehi h₁ h₂
    refine (Coverage.readsBack_nearest hf hm c q).1 ?_
    rw [← hl]
    have eq : ∀ k, k * (D * 2 ^ s) = 4 * N → dec c q = bin k (F.minExp + s - 2) := by
      intro k hk
      have a := (hcmp k).1
      have b := (hcmp k).2
      rw [hk] at a b
      have a := mt a.1 (Nat.lt_irrefl _)
      have b := mt b.1 (Nat.lt_irrefl _)
      grind
    simp only [FloatDigits.readsBack, Bool.and_eq_true, decide_eq_true_eq,
      Coverage.compareScaled_gt, Coverage.compareScaled_lt, Coverage.compareScaled_eq, elo, ehi]
    exact ⟨h₁.imp (hcmp lo).2.2 fun h => ⟨eq lo h.1, h.2⟩,
      h₂.imp (hcmp hi).1.2 fun h => ⟨eq hi h.1, h.2⟩⟩
  have hfin : Finite F (N / (D * 2 ^ s)) (F.minExp + s) :=
    ⟨hlt, by omega, (Nat.eq_zero_or_pos s).elim (fun h => .inr (by omega)) fun h => .inl (hge h)⟩
  rw [hmag]
  unfold quotient
  generalize N / (D * 2 ^ s) = k at *
  generalize N % (D * 2 ^ s) = r at *
  generalize D * 2 ^ s = U at *
  have hpack : ∀ k, pack F k (F.minExp + s) = s * 2 ^ F.bits + k := fun k => by
    unfold pack; rw [show (F.minExp + s - F.minExp).toNat = s by omega]
  split
  · rename_i hup
    by_cases hcarry : k + 1 < 2 ^ (F.bits + 1)
    · -- Up, to a float with the same exponent.
      have hf : Finite F (k + 1) (F.minExp + s) :=
        ⟨hcarry, hfin.least, hfin.normal.imp_left (by omega)⟩
      refine ⟨k + 1, F.minExp + s, hf, near (lo := 4 * k + 2) (hi := 4 * k + 6) (lower := false) hf
        (by omega) ?_ rfl rfl ?_ ?_, (hpack _).symm⟩
      · symm; refine decide_eq_false fun h => ?_
        have := hge (by omega)
        omega
      · rcases hup with h | h
        · exact .inl (by grind)
        · exact .inr ⟨by grind, by omega⟩
      · exact .inl (by grind)
    · -- Up, to the first float of the next exponent.
      have hk : k + 1 = 2 * 2 ^ F.bits := by rw [Nat.pow_succ] at *; omega
      have hpos : 1 ≤ 2 ^ F.bits := Nat.one_le_two_pow
      have heven : 2 ^ F.bits % 2 = 0 := by
        obtain ⟨n, hn⟩ : ∃ n, F.bits = n + 1 := ⟨F.bits - 1, by omega⟩
        rw [hn, Nat.pow_succ]; omega
      have hf : Finite F (2 ^ F.bits) (F.minExp + s + 1) :=
        ⟨by rw [Nat.pow_succ]; omega, by omega, .inl (Nat.le_refl _)⟩
      have double : ∀ a : Nat, bin a (F.minExp + s + 1 - 2) = bin (2 * a) (F.minExp + s - 2) := by
        intro a
        rw [bin, bin, show F.minExp + s + 1 - 2 = F.minExp + s - 2 + 1 by omega,
          Rat.zpow_add_one (by decide), Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]
        grind
      refine ⟨2 ^ F.bits, F.minExp + s + 1, hf, near (lower := true) hf (by omega) ?_ (double _)
        (double _) ?_ ?_, ?_⟩
      · symm; exact decide_eq_true ⟨rfl, by omega⟩
      · rw [show 2 * (4 * 2 ^ F.bits - (if true = true then 1 else 2)) = 4 * k + 2 by simp; omega]
        rcases hup with h | h
        · exact .inl (by grind)
        · exact .inr ⟨by grind, heven⟩
      · rw [show 2 * (4 * 2 ^ F.bits + 2) = 4 * k + 8 by omega]
        exact .inl (by grind)
      · unfold pack
        rw [show (F.minExp + s + 1 - F.minExp).toNat = s + 1 by omega, Nat.add_mul]
        omega
  · rename_i hdown
    have hdown : 2 * r < U ∨ 2 * r = U ∧ k % 2 = 0 := by omega
    refine ⟨k, F.minExp + s, hfin, ?_, (hpack _).symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos fun h => by
        have := hge h
        have : 1 ≤ 2 ^ F.bits := Nat.one_le_two_pow
        omega
      subst hs0
      have h := mt (hcmp 2).2.1 (by omega)
      rw [show F.minExp + (0 : Nat) - 2 = F.minExp - 2 by omega] at h
      rw [show F.minExp + (0 : Nat) = F.minExp by omega]
      exact nearest_zero (by grind)
    · refine near (lower := decide (k = 2 ^ F.bits ∧ F.minExp < F.minExp + s)) hfin hpos rfl rfl rfl
        ?_ ?_
      · refine .inl ?_
        have : 4 * k - (if decide (k = 2 ^ F.bits ∧ F.minExp < F.minExp + s) = true
            then 1 else 2) + 1 ≤ 4 * k := by split <;> omega
        have := Nat.mul_le_mul_right U this
        grind
      · rcases hdown with h | h
        · exact .inl (by grind)
        · exact .inr ⟨by grind, h.2⟩

end

end Stilt.Library.Json
