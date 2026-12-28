/-!
# The numbers that a property's cases draw

The seed of a property is the FNV-1a hash of its text, and each of its cases draws from a
SplitMix64 generator (tests.seeds and tests.draws). Both are defined here on 64-bit words, and
checked against published vectors.

What could be false of them is that they repeat. `seed_one_byte` proves that changing one byte
of a property changes its seed, and `seedStep_injective` that no byte makes two seeds meet.
`draw_injective` proves that a case draws no number twice before 2⁶⁴ draws, and `first_draws`
that no two of a property's cases start with the same number. Nothing stops two texts of
different lengths from having one seed: there are more texts than seeds.
-/

namespace Stilt.Recovery

abbrev Word := BitVec 64

/-! ## Words -/

theorem mul_cancel {m n : Word} (h : m * n = 1) {a b : Word} (he : a * m = b * m) : a = b := by
  have h' := congrArg (· * n) he
  simpa [BitVec.mul_assoc, h] using h'

/-- `x ^ (x >> k)` loses nothing: the highest `k` bits are those of `x`, and each other bit gives
one of `x` from a higher one. -/
theorem xorShift_injective {k : Nat} (hk : 0 < k) {x y : Word}
    (h : x ^^^ (x >>> k) = y ^^^ (y >>> k)) : x = y := by
  have key : ∀ n i, 64 ≤ i + n → x.getLsbD i = y.getLsbD i := by
    intro n
    induction n with
    | zero => intro i hi; rw [BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_of_ge y i (by omega)]
    | succ n ih =>
      intro i hi
      have h1 := congrArg (·.getLsbD i) h
      have h2 := ih (k + i) (by omega)
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, h2] at h1
      revert h1
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases y.getLsbD (k + i) <;> simp
  exact BitVec.eq_of_getLsbD_eq fun i hi => key 64 i (by omega)

/-! ## The seed -/

def fnvBasis : Word := 0xcbf29ce484222325
def fnvPrime : Word := 0x100000001b3

/-- One byte of the hash: exclusive-or, then multiply, modulo 2⁶⁴. -/
def seedStep (h : Word) (b : BitVec 8) : Word := (h ^^^ b.setWidth 64) * fnvPrime

/-- A property's seed, from its text in UTF-8 (tests.seeds). -/
def seed (text : List (BitVec 8)) : Word := text.foldl seedStep fnvBasis

example : seed [] = 0xcbf29ce484222325 := by decide
example : seed [0x61] = 0xaf63dc4c8601ec8c := by decide
example : seed [0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72] = 0x85944171f73967e8 := by decide

theorem prime_inverse : fnvPrime * 0xce965057aff6957b = 1 := by decide

theorem seedStep_injective {h h' : Word} {b : BitVec 8} (he : seedStep h b = seedStep h' b) :
    h = h' := by
  have := mul_cancel prime_inverse he
  simpa using congrArg (· ^^^ b.setWidth 64) this

theorem foldl_seedStep_injective : ∀ (s : List (BitVec 8)) {h h' : Word},
    s.foldl seedStep h = s.foldl seedStep h' → h = h'
  | [], _, _, he => he
  | _ :: s, _, _, he => seedStep_injective (foldl_seedStep_injective s he)

/-- **A property's seed changes when one byte of it does** (tests.seeds). -/
theorem seed_one_byte (s t : List (BitVec 8)) {a b : BitVec 8} (hab : a ≠ b) :
    seed (s ++ a :: t) ≠ seed (s ++ b :: t) := by
  intro he
  simp only [seed, List.foldl_append, List.foldl_cons] at he
  have h1 := mul_cancel prime_inverse (foldl_seedStep_injective t he)
  have h2 := congrArg (fun w : Word => (s.foldl seedStep fnvBasis) ^^^ w) h1
  simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h2
  refine hab (BitVec.eq_of_toNat_eq ?_)
  have h3 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_setWidth] at h3
  have := a.isLt
  have := b.isLt
  omega

/-! ## The generator -/

/-- What each draw adds to the state. -/
def gamma : Word := 0x9e3779b97f4a7c15

/-- What a draw returns, from the new state (tests.draws). -/
def mix (s : Word) : Word :=
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- One draw: the number, and the new state. -/
def next (s : Word) : Word × Word := (mix (s + gamma), s + gamma)

/-- The state after `n` draws. -/
def stateAfter (s : Word) : Nat → Word
  | 0 => s
  | n + 1 => (next (stateAfter s n)).2

/-- The number that a generator draws after `n` others. -/
def drawAt (s : Word) (n : Nat) : Word := (next (stateAfter s n)).1

/-- The state from which case `i` of a property draws. -/
def caseState (seed : Word) (i : Nat) : Word := seed + BitVec.ofNat 64 i

/-- `below(n)`, which draws one number even when `n` is 1. -/
def below (n : Nat) (s : Word) : Nat × Word := ((next s).1.toNat % n, (next s).2)

/-- The first numbers of a published run of the generator, from the state 1234567. -/
example : drawAt 1234567 0 = 0x599ed017fb08fc85 ∧ drawAt 1234567 1 = 0x2c73f08458540fa5 := by
  decide

theorem mix_injective {s t : Word} (h : mix s = mix t) : s = t := by
  have h1 := xorShift_injective (by omega) h
  have h2 := mul_cancel (n := 0x319642b2d24d8ec3) (by decide) h1
  have h3 := xorShift_injective (by omega) h2
  have h4 := mul_cancel (n := 0x96de1b173f119089) (by decide) h3
  exact xorShift_injective (by omega) h4

theorem gamma_inverse : gamma * 0xf1de83e19937733d = 1 := by decide

theorem stateAfter_succ (s : Word) (n : Nat) : stateAfter s (n + 1) = stateAfter s n + gamma := rfl

theorem drawAt_mix (s : Word) (n : Nat) : drawAt s n = mix (stateAfter s n + gamma) := rfl

attribute [local irreducible] mix gamma

theorem add_cancel {a b c : Word} (h : a + b = a + c) : b = c := (BitVec.add_right_inj a).1 h

theorem stateAfter_eq (s : Word) (n : Nat) : stateAfter s n = s + BitVec.ofNat 64 n * gamma := by
  induction n with
  | zero => simp [stateAfter]
  | succ n ih =>
    rw [stateAfter_succ, ih, show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    rw [BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

theorem drawAt_eq (s : Word) (n : Nat) : drawAt s n = mix (s + BitVec.ofNat 64 (n + 1) * gamma) := by
  rw [drawAt_mix, ← stateAfter_succ, stateAfter_eq]

/-- **A case draws no number twice** in its first 2⁶⁴ draws (tests.draws): each draw is an
injective function of the state, which goes through every word before it repeats. -/
theorem draw_injective {s : Word} {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : drawAt s m = drawAt s n) : m = n := by
  rw [drawAt_eq, drawAt_eq] at h
  have h1 := add_cancel (mix_injective h)
  have h2 := congrArg BitVec.toNat (mul_cancel gamma_inverse h1)
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- **No two cases of a property start with the same number** (tests.draws): they draw from
different states. -/
theorem first_draws {s : Word} {i j : Nat} (hi : i < 100) (hj : j < 100)
    (h : drawAt (caseState s i) 0 = drawAt (caseState s j) 0) : i = j := by
  rw [drawAt_eq, drawAt_eq, caseState, caseState, BitVec.add_assoc, BitVec.add_assoc] at h
  have h1 := (BitVec.add_left_inj _).1 (add_cancel (mix_injective h))
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  omega

theorem below_lt {n : Nat} (h : 0 < n) (s : Word) : (below n s).1 < n := Nat.mod_lt _ h

end Stilt.Recovery
