import Stilt.Library.Loops

/-!
# Hashes of bytes

`std.hashing` (std.hashing). `Fips` states SHA-256 as FIPS 180-4 does: the constants as the
first bits of the fractional parts of roots of primes, the padding by what it makes of the
length, the schedule as a recurrence and a round on eight working variables. `sha256_eq` says
that the loops of the source compute it. `hmac_eq` is RFC 2104's formula.

A byte is a `BitVec 8`, a `u32` a `BitVec 32` and a `u64` a `BitVec 64`, whose `+` and `*` wrap
as `+%` and `*%` do.
-/

namespace Stilt.Library.Hashing

abbrev Byte := BitVec 8
abbrev Word := BitVec 32

/-! ## The standard -/

namespace Fips

/-- `ROTR^n(x)`. -/
def rotr (n : Nat) (x : Word) : Word := (x >>> n) ||| (x <<< (32 - n))

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : Word) : Word := rotr 2 x ^^^ rotr 13 x ^^^ rotr 22 x
def bigSigma1 (x : Word) : Word := rotr 6 x ^^^ rotr 11 x ^^^ rotr 25 x
def sigma0 (x : Word) : Word := rotr 7 x ^^^ rotr 18 x ^^^ (x >>> 3)
def sigma1 (x : Word) : Word := rotr 17 x ^^^ rotr 19 x ^^^ (x >>> 10)

/-- The first 64 primes. -/
def primes : List Nat := (List.range 312).filter fun n =>
  n ≥ 2 && (List.range n).all fun d => d < 2 || n % d != 0

/-- `k` is the first 32 bits of the fractional part of the `e`th root of `p`: for a whole
number `w`, `w * 2^32 + k` is the largest whose `e`th power is at most `p * 2^(32 * e)`. -/
def RootBits (e p k : Nat) : Prop :=
  k < 2 ^ 32 ∧ ∃ w, w < 20 ∧ (w * 2 ^ 32 + k) ^ e ≤ p * 2 ^ (32 * e) ∧
    p * 2 ^ (32 * e) < (w * 2 ^ 32 + k + 1) ^ e

instance (e p k : Nat) : Decidable (RootBits e p k) := by unfold RootBits; infer_instance

/-- The word of four bytes, the first the most significant. -/
def word (a b c d : Byte) : Word := (a ++ b ++ c ++ d : BitVec 32)

/-- The schedule `W` of a block, whose words are `m`. -/
def schedule (m : Nat → Word) (t : Nat) : Word :=
  if _h : t < 16 then m t
  else sigma1 (schedule m (t - 2)) + schedule m (t - 7) + sigma0 (schedule m (t - 15)) +
    schedule m (t - 16)

/-- The working variables. -/
structure Vars where
  (a b c d e f g h : Word)
  deriving DecidableEq, Repr

def Vars.toList (v : Vars) : List Word := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- One of the 64 rounds, on a constant and a word of the schedule. -/
def round (v : Vars) (k w : Word) : Vars :=
  let t1 := v.h + bigSigma1 v.e + ch v.e v.f v.g + k + w
  let t2 := bigSigma0 v.a + maj v.a v.b v.c
  ⟨t1 + t2, v.a, v.b, v.c, v.d + t1, v.e, v.f, v.g⟩

/-- The variables after the first `t` rounds. -/
def rounds (k w : Nat → Word) (v : Vars) : Nat → Vars
  | 0 => v
  | t + 1 => round (rounds k w v t) (k t) (w t)

def Vars.add (v w : Vars) : Vars :=
  ⟨v.a + w.a, v.b + w.b, v.c + w.c, v.d + w.d, v.e + w.e, v.f + w.f, v.g + w.g, v.h + w.h⟩

/-- The hash value after a block. -/
def block (k m : Nat → Word) (v : Vars) : Vars := v.add (rounds k (schedule m) v 64)

/-- The words of block `i` of a padded message. -/
def words (data : List Byte) (i t : Nat) : Word :=
  let byte (j : Nat) := (data[64 * i + 4 * t + j]?).getD 0
  word (byte 0) (byte 1) (byte 2) (byte 3)

/-- The bytes of a word, the most significant first. -/
def bytes (x : Word) : List Byte :=
  [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]

end Fips

/-! ## The source -/

/-- `K`. -/
def constants : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The first hash value. -/
def start : Fips.Vars :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- `rotr(x, n)`. -/
def rotr (x : Word) (n : Nat) : Word := (x >>> n) ||| (x <<< (32 - n))

/-- The inner loop of `schedule`: the word at byte `i` of `data`. -/
def wordAt (data : List Byte) (i : Nat) : Word := Id.run do
  let mut word : Word := 0
  for k in List.range 4 do
    word := (word <<< 8) ||| ((data[i + k]?).getD 0).setWidth 32
  return word

/-- `schedule(data, at)`. -/
def schedule (data : List Byte) (at' : Nat) : List Word := Id.run do
  let mut w : List Word := []
  for i in List.range 16 do w := w ++ [wordAt data (at' + 4 * i)]
  for i in List.range' 16 48 do
    let a := (w[i - 15]?).getD 0
    let b := (w[i - 2]?).getD 0
    let s0 := rotr a 7 ^^^ rotr a 18 ^^^ (a >>> 3)
    let s1 := rotr b 17 ^^^ rotr b 19 ^^^ (b >>> 10)
    w := w ++ [(w[i - 16]?).getD 0 + s0 + (w[i - 7]?).getD 0 + s1]
  return w

/-- The loop's body in `compress`, on the list of the working variables. -/
def step (v : List Word) (k w : Word) : List Word :=
  let at' (i : Nat) := (v[i]?).getD 0
  let (a, b, c, d) := (at' 0, at' 1, at' 2, at' 3)
  let (e, f, g, hh) := (at' 4, at' 5, at' 6, at' 7)
  let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
  let t1 := hh + s1 + ((e &&& f) ^^^ (~~~e &&& g)) + k + w
  let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
  let t2 := s0 + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- `compress(inout h, data, at)`, as the state it leaves. -/
def compress (h : List Word) (data : List Byte) (at' : Nat) : List Word := Id.run do
  let w := schedule data at'
  let mut v := h
  for i in List.range 64 do v := step v ((constants[i]?).getD 0) ((w[i]?).getD 0)
  return (h.zip v).map fun p => p.1 + p.2

/-- The part of `sha256` that pads the bytes. -/
def pad (bytes : List Byte) : List Byte := Id.run do
  let n : Int := bytes.length
  let mut data := bytes ++ [128]
  for _ in List.range ((55 - n) % 64).toNat do data := data ++ [0]
  let bits : BitVec 64 := BitVec.ofInt 64 n * 8
  for k in List.range 8 do data := data ++ [(bits >>> (56 - 8 * k)).setWidth 8]
  return data

/-- `sha256(bytes)`. -/
def sha256 (bytes : List Byte) : List Byte := Id.run do
  let mut h := start.toList
  let data := pad bytes
  for block in List.range (data.length / 64) do h := compress h data (64 * block)
  let mut out : List Byte := []
  for x in h do
    out := out ++ [(x >>> 24).setWidth 8]
    out := out ++ [(x >>> 16).setWidth 8]
    out := out ++ [(x >>> 8).setWidth 8]
    out := out ++ [x.setWidth 8]
  return out

/-- `hmac_sha256(key, message)`. -/
def hmacSha256 (key message : List Byte) : List Byte := Id.run do
  let mut k := if key.length > 64 then sha256 key else key
  for _ in List.range (64 - k.length) do k := k ++ [0]
  let inner := sha256 (k.map (· ^^^ 0x36) ++ message)
  return sha256 (k.map (· ^^^ 0x5c) ++ inner)

/-- `fnv1a(bytes)`. -/
def fnv1a (bytes : List Byte) : BitVec 64 := Id.run do
  let mut h : BitVec 64 := 0xcbf29ce484222325
  for b in bytes do h := (h ^^^ b.setWidth 64) * 0x100000001b3
  return h

/-! ## The constants -/

/-- The constants of the rounds are the first bits of the cube roots of the first 64 primes,
and the first hash value those of the square roots of the first 8. -/
theorem constants_spec :
    Fips.primes.length = 64 ∧ constants.length = 64 ∧
      (∀ p ∈ Fips.primes.zip constants, Fips.RootBits 3 p.1 p.2.toNat) ∧
      ∀ p ∈ (Fips.primes.take 8).zip start.toList, Fips.RootBits 2 p.1 p.2.toNat := by
  refine ⟨?_, rfl, ?_, ?_⟩ <;> decide +kernel

/-! ## The padding -/

/-- A loop that pushes what `f` gives for each element. -/
theorem forIn_push {A B : Type} (f : A → B) (xs : List A) (s : List B) :
    Id.run (forIn xs s fun x s => (pure (.yield (s ++ [f x])) : Id _)) = s ++ xs.map f := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons]
    show Id.run (forIn xs (s ++ [f x]) _) = _
    rw [ih]; simp

/-- The padded message is the bytes, `0x80`, the fewest zeros that make its length a multiple
of 64 bytes with the 8 of the length in bits, and that length, most significant byte first. -/
theorem pad_spec (bytes : List Byte) :
    ∃ k, k < 64 ∧ (bytes.length + 1 + k + 8) % 64 = 0 ∧
      pad bytes = bytes ++ [128] ++ List.replicate k 0 ++
        (List.range 8).map fun i =>
          (BitVec.ofNat 64 (8 * bytes.length)).extractLsb' (56 - 8 * i) 8 := by
  refine ⟨((55 - (bytes.length : Int)) % 64).toNat, by omega, by omega, ?_⟩
  unfold pad
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_push, forIn_push]
  have hb : BitVec.ofInt 64 (bytes.length : Int) * 8 = BitVec.ofNat 64 (8 * bytes.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mul_comm 8]
    simp [Nat.mod_mul_mod]
  have hx : ∀ i, (BitVec.ofNat 64 (8 * bytes.length) >>> (56 - 8 * i)).setWidth 8 =
      (BitVec.ofNat 64 (8 * bytes.length)).extractLsb' (56 - 8 * i) 8 := fun i => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
  rw [hb, List.map_congr_left fun i _ => hx i]
  simp [List.map_const']

theorem pad_length (bytes : List Byte) : (pad bytes).length % 64 = 0 := by
  obtain ⟨k, -, h, hp⟩ := pad_spec bytes
  rw [hp]
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range,
    List.length_singleton]
  exact h

/-! ## The loops -/

theorem wordAt_eq (data : List Byte) (i : Nat) :
    wordAt data i = Fips.word ((data[i]?).getD 0) ((data[i + 1]?).getD 0) ((data[i + 2]?).getD 0)
      ((data[i + 3]?).getD 0) := by
  have shift : ∀ (w : Word) (b : Byte), w.toNat < 2 ^ 24 →
      ((w <<< 8) ||| b.setWidth 32).toNat = w.toNat * 256 + b.toNat := by
    intro w b hw
    have hb := b.isLt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := b.toNat) (by omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt hb,
      Nat.shiftLeft_eq]
  have h4 : wordAt data i = (((((((0 : Word) <<< 8) ||| ((data[i]?).getD 0).setWidth 32) <<< 8) |||
      ((data[i + 1]?).getD 0).setWidth 32) <<< 8 ||| ((data[i + 2]?).getD 0).setWidth 32) <<< 8) |||
      ((data[i + 3]?).getD 0).setWidth 32 := rfl
  rw [h4]
  generalize (data[i]?).getD 0 = a
  generalize (data[i + 1]?).getD 0 = b
  generalize (data[i + 2]?).getD 0 = c
  generalize (data[i + 3]?).getD 0 = d
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have h1 := shift 0 a (by decide)
  rw [show (0 : Word).toNat = 0 from rfl] at h1
  have h2 := shift _ b (by rw [h1]; omega)
  have h3 := shift _ c (by rw [h2, h1]; omega)
  have h4 := shift _ d (by rw [h3, h2, h1]; omega)
  apply BitVec.eq_of_toNat_eq
  rw [h4, h3, h2, h1]
  unfold Fips.word
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hc,
    ← Nat.shiftLeft_add_eq_or_of_lt hd]
  simp only [Nat.shiftLeft_eq]
  omega

theorem fips_schedule {m : Nat → Word} {t : Nat} (h : 16 ≤ t) :
    Fips.schedule m t = Fips.sigma1 (Fips.schedule m (t - 2)) + Fips.schedule m (t - 7) +
      Fips.sigma0 (Fips.schedule m (t - 15)) + Fips.schedule m (t - 16) := by
  rw [Fips.schedule, dite_eq_right (by omega)]

/-- The schedule of the source holds the words of the recurrence. -/
theorem schedule_eq (data : List Byte) (i : Nat) :
    schedule data (64 * i) = (List.range 64).map (Fips.schedule (Fips.words data i)) := by
  have first : (List.range 16).map (fun t => wordAt data (64 * i + 4 * t)) =
      (List.range 16).map (Fips.schedule (Fips.words data i)) := by
    refine List.map_congr_left fun t ht => ?_
    rw [Fips.schedule, dite_eq_left (List.mem_range.1 ht), wordAt_eq]
    rfl
  unfold schedule
  simp only [Id.run_bind, Id.run_pure]
  rw [forIn_push (fun t => wordAt data (64 * i + 4 * t)), List.nil_append, first]
  suffices h : ∀ n i', 16 ≤ i' → ∀ b : Nat → List Word → Id (ForInStep (List Word)),
      (∀ t w, b t w = .yield (w ++ [(w[t - 16]?).getD 0 + Fips.sigma0 ((w[t - 15]?).getD 0) +
        (w[t - 7]?).getD 0 + Fips.sigma1 ((w[t - 2]?).getD 0)])) →
      Id.run (forIn (List.range' i' n) ((List.range i').map (Fips.schedule (Fips.words data i))) b) =
        (List.range (i' + n)).map (Fips.schedule (Fips.words data i)) from
    h 48 16 (Nat.le_refl _) _ fun t w => rfl
  intro n
  induction n with
  | zero => intro i' _ b _; simp
  | succ n ih =>
    intro i' hi b hb
    have at' : ∀ j, j < i' → (((List.range i').map (Fips.schedule (Fips.words data i)))[j]?).getD 0
        = Fips.schedule (Fips.words data i) j := fun j hj => by simp [hj]
    rw [List.range'_succ, List.forIn_cons, hb, at' _ (by omega), at' _ (by omega),
      at' _ (by omega), at' _ (by omega)]
    have := ih (i' + 1) (by omega) b hb
    rw [List.range_succ, List.map_append, List.map_singleton, fips_schedule hi] at this
    rw [show i' + (n + 1) = i' + 1 + n by omega, ← this]
    show Id.run (forIn (List.range' (i' + 1) n) _ b) = _
    congr 4
    ac_rfl

/-- The constant of round `t`. -/
def constant (t : Nat) : Word := (constants[t]?).getD 0

/-- `compress` updates the hash value as the standard does for a block. -/
theorem compress_eq (data : List Byte) (i : Nat) (v : Fips.Vars) :
    compress v.toList data (64 * i) = (Fips.block constant (Fips.words data i) v).toList := by
  have loop : ∀ n, n ≤ 64 → Id.run (forIn (List.range n) v.toList fun t s =>
      (pure (.yield (step s ((constants[t]?).getD 0)
        ((((List.range 64).map (Fips.schedule (Fips.words data i)))[t]?).getD 0))) : Id _)) =
      (Fips.rounds constant (Fips.schedule (Fips.words data i)) v n).toList := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have := ih (by omega)
      rw [List.forIn_pure_yield_eq_foldl] at this ⊢
      simp only [Id.run_pure] at this ⊢
      rw [List.range_succ (n := n), List.foldl_append, this]
      have hw : (((List.range 64).map (Fips.schedule (Fips.words data i)))[n]?).getD 0 =
          Fips.schedule (Fips.words data i) n := by simp [show n < 64 by omega]
      simp only [List.foldl_cons, List.foldl_nil, hw]
      rfl
  unfold compress
  simp only [Id.run_bind, Id.run_pure]
  rw [schedule_eq, loop 64 (Nat.le_refl _)]
  rfl

/-- The hash value after the first `n` blocks of a padded message. -/
def hashed (data : List Byte) (n : Nat) : Fips.Vars :=
  (List.range n).foldl (fun v i => Fips.block constant (Fips.words data i) v) start

/-- `sha256` is the SHA-256 hash of FIPS 180-4: the hash value after every block of the padded
message, each word written most significant byte first (std.hashing). -/
theorem sha256_eq (bytes : List Byte) :
    sha256 bytes = (hashed (pad bytes) ((pad bytes).length / 64)).toList.flatMap Fips.bytes := by
  have blocks : ∀ n, Id.run (forIn (List.range n) start.toList fun i h =>
      (pure (.yield (compress h (pad bytes) (64 * i))) : Id _)) =
      (hashed (pad bytes) n).toList := by
    intro n
    rw [List.forIn_pure_yield_eq_foldl]
    simp only [Id.run_pure]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, compress_eq, hashed, List.range_succ,
        List.foldl_append]
  have hx : ∀ x : Word, Fips.bytes x =
      [(x >>> 24).setWidth 8, (x >>> 16).setWidth 8, (x >>> 8).setWidth 8, x.setWidth 8] := by
    intro x
    unfold Fips.bytes
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
      simp [BitVec.extractLsb'_toNat]
  unfold sha256
  simp only [Id.run_bind, Id.run_pure]
  rw [blocks]
  generalize (hashed (pad bytes) ((pad bytes).length / 64)).toList = h
  rw [List.forIn_pure_yield_eq_foldl]
  simp only [Id.run_pure, List.append_assoc, List.singleton_append]
  suffices ∀ s, List.foldl (fun (out : List Byte) (x : Word) => out ++ [(x >>> 24).setWidth 8, (x >>> 16).setWidth 8,
      (x >>> 8).setWidth 8, x.setWidth 8]) s h = s ++ h.flatMap Fips.bytes by
    simpa using this []
  induction h with
  | nil => simp
  | cons x h ih => intro s; rw [List.foldl_cons, ih, List.flatMap_cons, hx]; simp

/-- A hash has 32 bytes (std.hashing). -/
theorem sha256_length (bytes : List Byte) : (sha256 bytes).length = 32 := by
  rw [sha256_eq]; rfl

/-- RFC 2104's key of one block: the key, or its hash when it is longer than a block, then
zeros. -/
def blockKey (key : List Byte) : List Byte :=
  let k := if key.length > 64 then sha256 key else key
  k ++ List.replicate (64 - k.length) 0

theorem blockKey_length (key : List Byte) : (blockKey key).length = 64 := by
  unfold blockKey
  by_cases h : key.length > 64
  · simp [h, sha256_length]
  · simp only [h, ↓reduceIte, List.length_append, List.length_replicate]; omega

/-- `hmac_sha256(key, message)` is `H((K ^ opad) || H((K ^ ipad) || message))` for the key `K`
of one block, 32 bytes (std.hashing). -/
theorem hmac_eq (key message : List Byte) :
    hmacSha256 key message = sha256 ((blockKey key).map (· ^^^ 0x5c) ++
        sha256 ((blockKey key).map (· ^^^ 0x36) ++ message)) ∧
      (hmacSha256 key message).length = 32 := by
  have h : hmacSha256 key message = sha256 ((blockKey key).map (· ^^^ 0x5c) ++
      sha256 ((blockKey key).map (· ^^^ 0x36) ++ message)) := by
    unfold hmacSha256
    simp only [Id.run_bind, Id.run_pure]
    rw [forIn_push (fun _ => (0 : Byte))]
    simp [blockKey, List.map_const']
  exact ⟨h, by rw [h, sha256_length]⟩

/-- `fnv1a` starts from its basis, and combines each byte with `^`, then multiplies by its
prime, wrapping (std.hashing). -/
theorem fnv1a_append (bytes : List Byte) (b : Byte) :
    fnv1a [] = 0xcbf29ce484222325 ∧
      fnv1a (bytes ++ [b]) = (fnv1a bytes ^^^ b.setWidth 64) * 0x100000001b3 := by
  refine ⟨rfl, ?_⟩
  unfold fnv1a
  simp only [Id.run_bind, Id.run_pure, List.forIn_pure_yield_eq_foldl, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-! The examples of FIPS 180-4 and of the source, run rather than proved. -/

def ascii (s : String) : List Byte := s.toUTF8.toList.map fun b => b.toBitVec

#guard sha256 (ascii "abc") = [
  0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
  0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
#guard (sha256 []).take 4 = [227, 176, 196, 66]
#guard (hmacSha256 (ascii "key") (ascii "The quick brown fox jumps over the lazy dog")).take 4 =
  [247, 188, 131, 244]
#guard fnv1a (ascii "a") = 0xaf63dc4c8601ec8c

end Stilt.Library.Hashing
