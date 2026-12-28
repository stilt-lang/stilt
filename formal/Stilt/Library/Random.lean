import Stilt.Library.Lists.Changes

/-!
# Random numbers

`Rng` is SplitMix64 (std.random). Its mix is a bijection and its state runs through every
`u64`, so each draw is given by exactly one state. `bounded`, the loop under `below` and
`range`, ends from every state, since some state mixes to the greatest `u64`, which it takes.

`float` multiplies a number under `2^53` by `2^-53`, which an `f64` does exactly, so a rational
number says which `f64` it gives.
-/

namespace Stilt.Library.Random

/-- `Rng`: its state. -/
abbrev Rng := BitVec 64

@[irreducible] def gamma : BitVec 64 := 0x9E3779B97F4A7C15#64

/-- The three steps that `next_u64()` mixes the new state in. -/
def mix (z : BitVec 64) : BitVec 64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9#64
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB#64
  z ^^^ (z >>> 31)

/-- `rng.next_u64()`: the number, and the state it leaves. -/
def nextU64 (state : Rng) : BitVec 64 × Rng := (mix (state + gamma), state + gamma)

/-! ## The mix is a bijection -/

/-- What undoes `z ^ (z >> k)` for a `k` of at least a third of the bits. -/
def unshift (k : Nat) (y : BitVec 64) : BitVec 64 := y ^^^ (y >>> k) ^^^ (y >>> (2 * k))

theorem unshift_shift {k : Nat} (hk : 64 ≤ 3 * k) (z : BitVec 64) :
    unshift k (z ^^^ (z >>> k)) = z := by
  ext i hi
  simp only [unshift, BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight]
  have h3 : z.getLsbD (k + (2 * k + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  rw [h3, show 2 * k + i = k + (k + i) by omega, ← BitVec.getLsbD_eq_getElem]
  cases z.getLsbD i <;> cases z.getLsbD (k + i) <;> cases z.getLsbD (k + (k + i)) <;> rfl

theorem shift_unshift {k : Nat} (hk : 64 ≤ 3 * k) (y : BitVec 64) :
    unshift k y ^^^ (unshift k y >>> k) = y := by
  ext i hi
  simp only [unshift, BitVec.getElem_xor, BitVec.getElem_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight]
  have h3 : y.getLsbD (2 * k + (k + i)) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  rw [h3, show 2 * k + i = k + (k + i) by omega, ← BitVec.getLsbD_eq_getElem]
  cases y.getLsbD i <;> cases y.getLsbD (k + i) <;> cases y.getLsbD (k + (k + i)) <;> rfl

/-- The inverse of `mix`: its steps undone from the last. -/
def unmix (y : BitVec 64) : BitVec 64 :=
  let z := unshift 31 y * 0x319642B2D24D8EC3#64
  let z := unshift 27 z * 0x96DE1B173F119089#64
  unshift 30 z

/-- The two multipliers are odd, so each has an inverse. -/
theorem inverses : 0x94D049BB133111EB#64 * 0x319642B2D24D8EC3#64 = 1#64 ∧
    0xBF58476D1CE4E5B9#64 * 0x96DE1B173F119089#64 = 1#64 := by simp

theorem unmix_mix (z : BitVec 64) : unmix (mix z) = z := by
  obtain ⟨h1, h2⟩ := inverses
  simp only [unmix, mix]
  rw [unshift_shift (by decide), BitVec.mul_assoc, h1, BitVec.mul_one,
    unshift_shift (by decide), BitVec.mul_assoc, h2, BitVec.mul_one, unshift_shift (by decide)]

theorem mix_unmix (y : BitVec 64) : mix (unmix y) = y := by
  obtain ⟨h1, h2⟩ := inverses
  rw [BitVec.mul_comm] at h1 h2
  simp only [unmix, mix]
  rw [shift_unshift (by decide), BitVec.mul_assoc, h2, BitVec.mul_one,
    shift_unshift (by decide), BitVec.mul_assoc, h1, BitVec.mul_one, shift_unshift (by decide)]

attribute [irreducible] mix unmix

/-- The first two draws of the source's example, a generator seeded with 0. -/
example : (nextU64 0#64).1 = 16294208416658607535#64 ∧
    (nextU64 (nextU64 0#64).2).1 = 7960286522194355700#64 := by
  unfold nextU64 gamma mix; simp

/-- Two states that give one number are one state (std.random).

Missing from std.random: `random.entropy`, and the structural impls. -/
theorem nextU64_inj {s t : Rng} (h : (nextU64 s).1 = (nextU64 t).1) : s = t := by
  have := congrArg unmix h
  simp only [nextU64, unmix_mix] at this
  exact (BitVec.add_left_inj _).1 this

/-- The state after `n` draws. -/
def after (s : Rng) (n : Nat) : Rng := s + BitVec.ofNat 64 n * gamma

theorem after_succ (s : Rng) (n : Nat) : after s (n + 1) = (nextU64 (after s n)).2 := by
  simp only [after, nextU64, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

theorem gamma_inverse : 0xF1DE83E19937733D#64 * gamma = 1#64 := by unfold gamma; simp

/-- How many draws lead from one state to another. -/
def steps (s t : Rng) : Nat := ((t - s) * 0xF1DE83E19937733D#64).toNat

/-- Every state is reached from every other within 2^64 draws, so the generator gives every
`u64` once before it repeats (std.random). -/
theorem after_steps (s t : Rng) : after s (steps s t) = t := by
  rw [after, steps, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_assoc, gamma_inverse,
    BitVec.mul_one,
    BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## Numbers below a bound -/

theorem le_top (x : BitVec 64) : x ≤ BitVec.allOnes 64 := by
  have := x.isLt
  rw [BitVec.le_def, BitVec.toNat_allOnes]; omega

theorem toNat_ne {m : BitVec 64} (hm : m ≠ 0#64) : m.toNat ≠ 0 := by
  intro h
  exact hm (BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.zero_mod]))

/-- The state whose draw is the greatest `u64`. -/
@[irreducible] def greatest : Rng := unmix (BitVec.allOnes 64) - gamma

theorem mix_greatest : (nextU64 greatest).1 = BitVec.allOnes 64 := by
  unfold greatest
  simp only [nextU64, BitVec.sub_add_cancel, mix_unmix]

theorem steps_succ {s : Rng} (h : s ≠ greatest) :
    steps (nextU64 s).2 greatest < steps s greatest := by
  have hg : gamma * 0xF1DE83E19937733D#64 = 1#64 := by rw [BitVec.mul_comm, gamma_inverse]
  have h0 : (greatest - s) * 0xF1DE83E19937733D#64 ≠ 0#64 := by
    intro h0
    have := after_steps s greatest
    rw [steps, h0] at this
    simp only [after, BitVec.toNat_ofNat, Nat.zero_mod, BitVec.zero_mul,
      BitVec.add_zero] at this
    exact h this
  have he : (greatest - (s + gamma)) * 0xF1DE83E19937733D#64 =
      (greatest - s) * 0xF1DE83E19937733D#64 - 1#64 := by
    rw [← BitVec.sub_sub, BitVec.sub_eq_add_neg (greatest - s), BitVec.add_mul, BitVec.neg_mul, hg,
      BitVec.sub_eq_add_neg _ 1#64]
  simp only [steps, nextU64, he]
  generalize (greatest - s) * 0xF1DE83E19937733D#64 = v at *
  have hv := toNat_ne h0
  rw [BitVec.toNat_sub]
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- The `loop` of `bounded`, for the draws from `floor` up. It ends within a turn of the
generator's cycle. -/
def drawFrom (floor : BitVec 64) (s : Rng) : BitVec 64 × Rng :=
  if _h : (nextU64 s).1 ≥ floor then nextU64 s else drawFrom floor (nextU64 s).2
termination_by steps s greatest
decreasing_by
  refine steps_succ fun he => _h ?_
  rw [he, mix_greatest]
  exact le_top _

/-- `rng.bounded(m)`. -/
def bounded (m : BitVec 64) (s : Rng) : BitVec 64 × Rng :=
  let r := drawFrom ((0#64 - m) % m) s
  (r.1 % m, r.2)

/-- `rng.below(n)`. -/
def below (n : Int) (s : Rng) : Except Panic (Int × Rng) :=
  if n < 1 then .error (.explicit s!"below needs a bound of at least 1, not {n}")
  else
    let r := bounded (BitVec.ofInt 64 n) s
    .ok (r.1.toInt, r.2)

/-- `rng.range(lo, hi)`. -/
def range (lo hi : Int) (s : Rng) : Except Panic (Int × Rng) :=
  if lo ≥ hi then .error (.explicit s!"range needs lo < hi, not {lo} and {hi}")
  else
    let r := bounded (BitVec.ofInt 64 hi - BitVec.ofInt 64 lo) s
    .ok ((BitVec.ofInt 64 lo + r.1).toInt, r.2)

theorem drawFrom_ge (floor : BitVec 64) (s : Rng) : floor ≤ (drawFrom floor s).1 := by
  induction h : steps s greatest using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [drawFrom]
    split
    · assumption
    · rename_i hf
      refine ih _ ?_ _ rfl
      subst h
      refine steps_succ fun he => hf ?_
      rw [he, mix_greatest]
      exact le_top _

/-- `floor` is what 2^64 leaves over, divided by `m`: the draws that count are as many for
each remainder. -/
theorem floor_eq {m : BitVec 64} (hm : m ≠ 0#64) :
    ((0#64 - m) % m).toNat = 2 ^ 64 % m.toNat := by
  have h0 := toNat_ne hm
  have := m.isLt
  rw [BitVec.toNat_umod, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - m.toNat < 2 ^ 64 by omega)]
  conv => rhs; rw [show 2 ^ 64 = (2 ^ 64 - m.toNat) + m.toNat by omega, Nat.add_mod_right]

/-- One of any `m` numbers that follow each other leaves the remainder `r`. -/
theorem one_of {m f r : Nat} (hf : f < m) (hr : r < m) :
    ((List.range m).filter fun i => (f + i) % m = r).length = 1 := by
  have h : ∀ i ∈ List.range m, decide ((f + i) % m = r) =
      (i == if f ≤ r then r - f else r + m - f) := by
    intro i hi
    rw [List.mem_range] at hi
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    by_cases hlt : f + i < m
    · rw [Nat.mod_eq_of_lt hlt]; split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [List.filter_congr h, ← List.countP_eq_length_filter]
  exact List.nodup_range.count_of_mem (List.mem_range.2 (by split <;> omega))

/-- Of the numbers from `N % m` to `N`, as many leave each remainder, so every number below `m`
is equally likely when every draw is (std.random-numbers). -/
theorem equally {N m : Nat} (hm : 0 < m) {r : Nat} (hr : r < m) :
    ((List.range N).filter fun x => N % m ≤ x ∧ x % m = r).length = N / m := by
  have hf := Nat.mod_lt N hm
  have hN := Nat.div_add_mod' N m
  suffices h : ∀ q f : Nat, f < m →
      ((List.range (q * m + f)).filter fun x => f ≤ x ∧ x % m = r).length = q by
    have := h (N / m) (N % m) hf
    rwa [hN] at this
  intro q f hf
  induction q with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range] at hx
    simp only [decide_eq_true_eq]; omega
  | succ q ih =>
    rw [show (q + 1) * m + f = (q * m + f) + m by rw [Nat.add_mul]; omega, List.range_add,
      List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    congr 1
    rw [← one_of hf hr]
    congr 1
    refine List.filter_congr fun i _ => ?_
    simp only [Function.comp, decide_eq_decide]
    rw [show q * m + f + i = f + i + q * m by omega, Nat.add_mul_mod_self_right]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The draw that counts is the first from `floor` up. -/
theorem drawFrom_first (floor : BitVec 64) (s : Rng) :
    ∃ k, drawFrom floor s = nextU64 (after s k) ∧ floor ≤ (nextU64 (after s k)).1 ∧
      ∀ j < k, (nextU64 (after s j)).1 < floor := by
  have h0 : ∀ s, after s 0 = s := fun s => by simp [after]
  induction h : steps s greatest using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [drawFrom]
    split
    · rename_i hf
      exact ⟨0, by rw [h0], by rw [h0]; exact hf, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rename_i hf
      have hne : s ≠ greatest := fun he => hf (by
        rw [he, mix_greatest]; exact le_top _)
      obtain ⟨k, h1, h2, h3⟩ := ih _ (h ▸ steps_succ hne) (nextU64 s).2 rfl
      have hs : ∀ j, after (nextU64 s).2 j = after s (j + 1) := by
        intro j
        simp only [after, nextU64, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul,
          BitVec.add_assoc]
        rw [BitVec.add_comm gamma]
      rw [hs] at h1 h2
      refine ⟨k + 1, h1, h2, fun j hj => ?_⟩
      cases j with
      | zero => rw [h0]; exact BitVec.not_le.1 hf
      | succ j => rw [← hs]; exact h3 j (by omega)

theorem bounded_lt {m : BitVec 64} (hm : m ≠ 0#64) (s : Rng) :
    (bounded m s).1.toNat < m.toNat := by
  unfold bounded
  generalize drawFrom ((0#64 - m) % m) s = r
  rw [BitVec.toNat_umod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (toNat_ne hm))

theorem toInt_ofInt {n : Int} (h : IntTy.i64.Contains n) : (BitVec.ofInt 64 n).toInt = n := by
  rw [i64_contains] at h
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `below(n)` gives a number from 0 to `n - 1`, and panics exactly when `n < 1`, with its
message (std.random-numbers). -/
theorem below_spec {n : Int} (hn : IntTy.i64.Contains n) (s : Rng) :
    (∀ p, below n s = .error p ↔
      n < 1 ∧ p = .explicit s!"below needs a bound of at least 1, not {n}") ∧
    ∀ r, below n s = .ok r → 0 ≤ r.1 ∧ r.1 < n := by
  unfold below
  constructor
  · intro p
    split
    · rename_i h1; simp [h1, eq_comm]
    · rename_i h1; simp [h1]
  · intro r hr
    split at hr
    · cases hr
    · rename_i h1
      rw [i64_contains] at hn
      have hm : (BitVec.ofInt 64 n).toNat = n.toNat := by
        rw [BitVec.toNat_ofInt]; omega
      have hlt := bounded_lt (m := BitVec.ofInt 64 n) (fun h => by
        rw [h] at hm; simp at hm; omega) s
      cases hr
      simp only []
      rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
      omega

/-- `range(lo, hi)` gives a number from `lo` to `hi - 1`, however wide the range, and panics
exactly when `lo >= hi`, with its message (std.random-numbers). -/
theorem range_spec {lo hi : Int} (hl : IntTy.i64.Contains lo) (hh : IntTy.i64.Contains hi)
    (s : Rng) :
    (∀ p, range lo hi s = .error p ↔
      lo ≥ hi ∧ p = .explicit s!"range needs lo < hi, not {lo} and {hi}") ∧
    ∀ r, range lo hi s = .ok r → lo ≤ r.1 ∧ r.1 < hi := by
  unfold range
  constructor
  · intro p
    split
    · rename_i h1; simp [h1, eq_comm]
    · rename_i h1; simp [h1]
  · intro r hr
    split at hr
    · cases hr
    · rename_i h1
      rw [i64_contains] at hl hh
      have hw : BitVec.ofInt 64 hi - BitVec.ofInt 64 lo = BitVec.ofInt 64 (hi - lo) := by
        rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
      have hm : (BitVec.ofInt 64 (hi - lo)).toNat = (hi - lo).toNat := by
        rw [BitVec.toNat_ofInt]; omega
      have hlt := bounded_lt (m := BitVec.ofInt 64 (hi - lo)) (fun h => by
        rw [h] at hm; simp at hm; omega) s
      cases hr
      rw [hw]
      simp only []
      generalize (bounded (BitVec.ofInt 64 (hi - lo)) s).1 = b at *
      have hb : b = BitVec.ofInt 64 (b.toNat : Int) := by
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hb, ← BitVec.ofInt_add, toInt_ofInt (i64_contains.2 (by omega))]
      omega

/-! ## Floats -/

/-- `rng.float()`: the top 53 bits of `next_u64()` times `2^-53` (std.random-numbers). -/
def float (s : Rng) : Rat × Rng :=
  (((((nextU64 s).1 >>> 11).toNat : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat), (nextU64 s).2)

/-- `rng.chance(p)`, for a `p` that is a number. -/
def chance (p : Rat) (s : Rng) : Bool × Rng := (decide ((float s).1 < p), (float s).2)

/-- `float()` gives a number from 0 on and under 1 (std.random-numbers). -/
theorem float_range (s : Rng) : 0 ≤ (float s).1 ∧ (float s).1 < 1 := by
  have h : ((nextU64 s).1 >>> 11).toNat < 2 ^ 53 := by
    have := (nextU64 s).1.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact this)
  have h2 : (0 : Rat) < ((2 ^ 53 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.2 (Nat.pow_pos (by decide))
  unfold float
  dsimp only
  generalize ((nextU64 s).1 >>> 11).toNat = k at h
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 h2))
  · rw [Rat.div_lt_iff h2, Rat.one_mul]
    exact Rat.natCast_lt_natCast.2 h

/-- `chance(0.0)` is never true, and `chance(1.0)` always is (std.random-numbers). -/
theorem chance_ends (s : Rng) : (chance 0 s).1 = false ∧ (chance 1 s).1 = true := by
  obtain ⟨h1, h2⟩ := float_range s
  unfold chance
  exact ⟨by simpa using Rat.not_lt.2 h1, by simpa using h2⟩

end Stilt.Library.Random
