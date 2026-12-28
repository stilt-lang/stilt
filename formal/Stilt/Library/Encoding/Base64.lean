import Stilt.Library.Lists.Slices

/-!
# Base64

A list of bytes is a list of natural numbers below 256 here, and a text its UTF-8 bytes, which
are its characters since base64 is ASCII (std.encoding). The groups are `u32`s in the source and
never pass 24 bits, so nothing wraps. An `else return None` is the failure of `Option`.
-/

namespace Stilt.Library.Encoding

open Lists (push take forIn_pure)

/-- Every element is a byte. -/
def Bytes (b : List Nat) : Prop := ∀ x ∈ b, x < 256

/-- `base64_digit(d, plus, slash)`. -/
def base64Digit (plus slash d : Nat) : Nat :=
  if d < 26 then d + 65 else if d < 52 then d + 71 else if d < 62 then d - 4
  else if d = 62 then plus else slash

/-- `base64_value(c, plus, slash)`. -/
def base64Value (plus slash c : Nat) : Option Nat :=
  if 65 ≤ c ∧ c ≤ 90 then some (c - 65) else if 97 ≤ c ∧ c ≤ 122 then some (c - 71)
  else if 48 ≤ c ∧ c ≤ 57 then some (c + 4) else if c = plus then some 62
  else if c = slash then some 63 else none

/-- What a turn of `base64` appends, for the group that starts at `3 * start`. -/
def base64Group (bytes : List Nat) (plus slash : Nat) (padded : Bool) (start : Nat) : List Nat :=
  let at' := 3 * start
  let n := min (bytes.length - at') 3
  let group := (List.range 3).foldl (fun group k => group <<< 8 ||| bytes[at' + k]?.getD 0) 0
  (List.range (n + 1)).map (fun k => base64Digit plus slash ((group >>> (18 - 6 * k)) &&& 63)) ++
    if padded then List.replicate (3 - n) 61 else []

/-- `base64(bytes, plus, slash, padded)`. -/
def base64 (bytes : List Nat) (plus slash : Nat) (padded : Bool) : List Nat := Id.run do
  let mut out := []
  for start in List.range ((bytes.length + 2) / 3) do
    out := out ++ base64Group bytes plus slash padded start
  return out

/-- What a turn of `unbase64` appends, for the digits that start at `4 * start`. -/
def unbase64Group (b : List Nat) (plus slash start : Nat) : Option (List Nat) := do
  let at' := 4 * start
  let n := min (b.length - at') 4
  let group ← (List.range 4).foldlM (fun group k => do
    let value ← if k < n then base64Value plus slash (b[at' + k]?.getD 0) else some 0
    return group <<< 6 ||| value) 0
  return (List.range (n - 1)).map fun k => (group >>> (16 - 8 * k)) % 256

/-- `unbase64(b, plus, slash)`. -/
def unbase64 (b : List Nat) (plus slash : Nat) : Option (List Nat) := do
  if b.length % 4 = 1 then failure
  let mut out := []
  for start in List.range ((b.length + 3) / 4) do
    out := out ++ (← unbase64Group b plus slash start)
  return out

def toBase64 (bytes : List Nat) : List Nat := base64 bytes 43 47 true

def toBase64Url (bytes : List Nat) : List Nat := base64 bytes 45 95 false

/-- The end of the digits of `from_base64`, once at most two `=` are taken off. -/
def digitsEnd (b : List Nat) : Nat :=
  (List.range 2).foldl (fun e _ => if e > 0 ∧ b[e - 1]? = some 61 then e - 1 else e) b.length

def fromBase64 (b : List Nat) : Option (List Nat) :=
  if b.length % 4 ≠ 0 then none else unbase64 (b.take (digitsEnd b)) 43 47

def fromBase64Url (b : List Nat) : Option (List Nat) := unbase64 b 45 95

/-! ## One digit -/

/-- A byte that is no letter, no figure and no `=`. -/
def Sign (c : Nat) : Prop :=
  ¬ (65 ≤ c ∧ c ≤ 90) ∧ ¬ (97 ≤ c ∧ c ≤ 122) ∧ ¬ (48 ≤ c ∧ c ≤ 57) ∧ c ≠ 61

/-- The last two digits are two signs. -/
structure Signs (plus slash : Nat) : Prop where
  first : Sign plus
  second : Sign slash
  ne : plus ≠ slash

theorem signs : Signs 43 47 ∧ Signs 45 95 := by
  constructor <;> constructor <;> simp [Sign]

theorem value_digit {plus slash d : Nat} (hs : Signs plus slash) (hd : d < 64) :
    base64Value plus slash (base64Digit plus slash d) = some d ∧ base64Digit plus slash d ≠ 61 := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold Sign at h1 h2
  unfold base64Digit
  by_cases a : d < 26
  · rw [ite_eq_left a]; unfold base64Value
    rw [ite_eq_left (by omega)]; exact ⟨by congr 1, by omega⟩
  · rw [ite_eq_right a]
    by_cases b : d < 52
    · rw [ite_eq_left b]; unfold base64Value
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ⟨by congr 1, by omega⟩
    · rw [ite_eq_right b]
      by_cases c : d < 62
      · rw [ite_eq_left c]; unfold base64Value
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ⟨by congr 1; omega, by omega⟩
      · rw [ite_eq_right c]
        by_cases e : d = 62
        · rw [ite_eq_left e]; unfold base64Value
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left rfl]
          exact ⟨by rw [e], h1.2.2.2⟩
        · rw [ite_eq_right e]; unfold base64Value
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (Ne.symm h3), ite_eq_left rfl]
          exact ⟨by congr 1; omega, h2.2.2.2⟩

theorem digit_value {plus slash c d : Nat} (h : base64Value plus slash c = some d) :
    base64Digit plus slash d = c ∧ d < 64 := by
  unfold base64Value at h
  unfold base64Digit
  split at h
  · cases h; rw [ite_eq_left (by omega)]; omega
  · split at h
    · cases h; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · split at h
      · cases h; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · split at h
        · cases h; simp; omega
        · split at h
          · cases h; simp; omega
          · cases h

/-! ## Groups of three bytes and of four digits -/

theorem or_byte {a b k : Nat} (h : b < 2 ^ k) : a <<< k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem and_63 (a : Nat) : a &&& 63 = a % 64 := Nat.and_two_pow_sub_one_eq_mod a 6

/-- How many values the low bits of the last digit can take that hold no bit of a byte. -/
def spare (bytes : List Nat) : Nat :=
  if bytes.length % 3 = 0 then 1 else if bytes.length % 3 = 1 then 16 else 4

/-- The digits of a text, group by group, with `extra` in the bits of the last digit that hold
no bit of a byte. The writers leave 0 there. -/
def groups (plus slash : Nat) (padded : Bool) (extra : Nat) : List Nat → List Nat
  | a :: b :: c :: rest =>
    [a / 4, a % 4 * 16 + b / 16, b % 16 * 4 + c / 64, c % 64].map (base64Digit plus slash) ++
      groups plus slash padded extra rest
  | [a, b] => [a / 4, a % 4 * 16 + b / 16, b % 16 * 4 + extra].map (base64Digit plus slash) ++
      if padded then [61] else []
  | [a] => [a / 4, a % 4 * 16 + extra].map (base64Digit plus slash) ++
      if padded then [61, 61] else []
  | [] => []

/-- The bytes of a text's digits, group by group. -/
def decode (value : Nat → Option Nat) : List Nat → Option (List Nat)
  | a :: b :: c :: d :: rest => do
    let a ← value a
    let b ← value b
    let c ← value c
    let d ← value d
    let bytes ← decode value rest
    return [a * 4 + b / 16, b % 16 * 16 + c / 4, c % 4 * 64 + d] ++ bytes
  | [a, b, c] => do
    let a ← value a
    let b ← value b
    let c ← value c
    return [a * 4 + b / 16, b % 16 * 16 + c / 4]
  | [a, b] => do
    let a ← value a
    let b ← value b
    return [a * 4 + b / 16]
  | [_] => none
  | [] => some []

theorem range_groups {k : Nat} (hk : 0 < k) (n : Nat) (hn : 0 < n) :
    List.range ((n + (k - 1)) / k) = 0 :: (List.range ((n - k + (k - 1)) / k)).map (· + 1) := by
  have : (n + (k - 1)) / k = (n - k + (k - 1)) / k + 1 := by
    by_cases h : k ≤ n
    · rw [show n + (k - 1) = n - k + (k - 1) + k by omega, Nat.add_div_right _ hk]
    · rw [show n - k + (k - 1) = k - 1 by omega, Nat.div_eq_of_lt (show k - 1 < k by omega)]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this, List.range_succ_eq_map]

theorem base64_eq {plus slash : Nat} {padded : Bool} {bytes : List Nat} (hb : Bytes bytes) :
    base64 bytes plus slash padded = groups plus slash padded 0 bytes := by
  have run : base64 bytes plus slash padded =
      (List.range ((bytes.length + 2) / 3)).flatMap (base64Group bytes plus slash padded) := by
    dsimp only [base64]
    rw [forIn_pure (base64Group bytes plus slash padded) (by intro x s; rfl)]; simp
  rw [run]
  clear run
  have shift : ∀ (a b c : Nat) (rest : List Nat) (start : Nat),
      base64Group (a :: b :: c :: rest) plus slash padded (start + 1) =
        base64Group rest plus slash padded start := by
    intro a b c rest start
    have hg : ∀ k, (a :: b :: c :: rest)[3 * (start + 1) + k]? = rest[3 * start + k]? := by
      intro k; rw [show 3 * (start + 1) + k = 3 * start + k + 3 by omega]; rfl
    have hl : (a :: b :: c :: rest).length - 3 * (start + 1) = rest.length - 3 * start := by
      simp only [List.length_cons]; omega
    simp only [base64Group, hg, hl]
  fun_induction groups plus slash padded 0 bytes with
  | case1 a b c rest ih =>
    have ha : a < 256 := hb a (by simp)
    have hb' : b < 256 := hb b (by simp)
    have hc : c < 256 := hb c (by simp)
    rw [range_groups (k := 3) (by decide) _ (by simp), List.flatMap_cons, List.flatMap_map]
    simp only [List.length_cons, shift]
    have := ih fun x hx => hb x (by simp [hx])
    rw [show rest.length + 1 + 1 + 1 - 3 + (3 - 1) = rest.length + 2 by omega]
    refine congr (congrArg _ ?_) this
    have hn : min (rest.length + 1 + 1 + 1 - 3 * 0) 3 = 3 := by omega
    simp only [base64Group, List.length_cons, hn, List.range, List.range.loop, List.foldl_cons,
      List.foldl_nil, List.map_cons, List.map_nil]
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, or_byte (show a < 2 ^ 8 by omega), or_byte (show b < 2 ^ 8 by omega),
      or_byte (show c < 2 ^ 8 by omega), and_63, Nat.shiftRight_eq_div_pow, Nat.sub_self,
      List.replicate_zero, ite_self, List.append_nil]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 1
        · congr 1; omega
        · congr 1; congr 1; omega
  | case2 a b =>
    have ha : a < 256 := hb a (by simp)
    have hb' : b < 256 := hb b (by simp)
    have run : (List.range (([a, b].length + 2) / 3)).flatMap (base64Group [a, b] plus slash padded) =
        [0, 1, 2].map (fun k => base64Digit plus slash
          (((((0 <<< 8 ||| a) <<< 8 ||| b) <<< 8 ||| 0) >>> (18 - 6 * k)) &&& 63)) ++
          (if padded then [61] else []) := by
      rw [show List.range (([a, b].length + 2) / 3) = [0] by simp [List.range, List.range.loop]]
      cases padded <;> rfl
    rw [run]
    simp only [List.map_cons, List.map_nil, and_63, Nat.shiftRight_eq_div_pow,
      or_byte (show a < 2 ^ 8 by omega), or_byte (show b < 2 ^ 8 by omega),
      or_byte (show 0 < 2 ^ 8 by omega)]
    rw [show ((0 * 2 ^ 8 + a) * 2 ^ 8 + b) * 2 ^ 8 + 0 = a * 65536 + b * 256 by omega,
      show (a * 65536 + b * 256) / 2 ^ (18 - 6 * 0) % 64 = a / 4 by omega,
      show (a * 65536 + b * 256) / 2 ^ (18 - 6 * 1) % 64 = a % 4 * 16 + b / 16 by omega,
      show (a * 65536 + b * 256) / 2 ^ (18 - 6 * 2) % 64 = b % 16 * 4 + 0 by omega]
  | case3 a =>
    have ha : a < 256 := hb a (by simp)
    have run : (List.range (([a].length + 2) / 3)).flatMap (base64Group [a] plus slash padded) =
        [0, 1].map (fun k => base64Digit plus slash
          (((((0 <<< 8 ||| a) <<< 8 ||| 0) <<< 8 ||| 0) >>> (18 - 6 * k)) &&& 63)) ++
          (if padded then [61, 61] else []) := by
      rw [show List.range (([a].length + 2) / 3) = [0] by simp [List.range, List.range.loop]]
      cases padded <;> rfl
    rw [run]
    simp only [List.map_cons, List.map_nil, and_63, Nat.shiftRight_eq_div_pow,
      or_byte (show a < 2 ^ 8 by omega), or_byte (show 0 < 2 ^ 8 by omega)]
    rw [show ((0 * 2 ^ 8 + a) * 2 ^ 8 + 0) * 2 ^ 8 + 0 = a * 65536 by omega,
      show a * 65536 / 2 ^ (18 - 6 * 0) % 64 = a / 4 by omega,
      show a * 65536 / 2 ^ (18 - 6 * 1) % 64 = a % 4 * 16 + 0 by omega]
  | case4 => rfl

/-! ## Reading -/

theorem digit_byte {plus slash d : Nat} (h : d < 64) (hp : plus < 256) (hs : slash < 256) :
    base64Digit plus slash d < 256 := by
  unfold base64Digit
  repeat' split
  all_goals omega

/-- `decode` gives bytes exactly for the digits that `groups` writes for them, whatever the
bits that it ignores. -/
theorem decode_iff {plus slash : Nat} (hs : Signs plus slash) {t bytes : List Nat} :
    decode (base64Value plus slash) t = some bytes ↔
      Bytes bytes ∧ ∃ extra < spare bytes, t = groups plus slash false extra bytes := by
  constructor
  · intro h
    fun_induction decode (base64Value plus slash) t generalizing bytes with
    | case1 a b c d rest ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, vd, hd, bs, hbs, rfl⟩ := h
      obtain ⟨hby, extra, he, rfl⟩ := ih hbs
      obtain ⟨rfl, la⟩ := digit_value ha
      obtain ⟨rfl, lb⟩ := digit_value hb
      obtain ⟨rfl, lc⟩ := digit_value hc
      obtain ⟨rfl, ld⟩ := digit_value hd
      refine ⟨?_, extra, ?_, ?_⟩
      · intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · omega
        · omega
        · omega
        · exact hby x hx
      · have : spare ([va * 4 + vb / 16, vb % 16 * 16 + vc / 4, vc % 4 * 64 + vd] ++ bs) = spare bs := by
          simp only [spare, List.cons_append, List.nil_append, List.length_cons]
          simp only [show (bs.length + 1 + 1 + 1) % 3 = bs.length % 3 by omega]
        exact this ▸ he
      · simp only [List.cons_append, List.nil_append, groups, List.map_cons, List.map_nil]
        rw [show (va * 4 + vb / 16) / 4 = va by omega,
          show (va * 4 + vb / 16) % 4 * 16 + (vb % 16 * 16 + vc / 4) / 16 = vb by omega,
          show (vb % 16 * 16 + vc / 4) % 16 * 4 + (vc % 4 * 64 + vd) / 64 = vc by omega,
          show (vc % 4 * 64 + vd) % 64 = vd by omega]
    | case2 a b c =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, vc, hc, rfl⟩ := h
      obtain ⟨rfl, la⟩ := digit_value ha
      obtain ⟨rfl, lb⟩ := digit_value hb
      obtain ⟨rfl, lc⟩ := digit_value hc
      refine ⟨?_, vc % 4, by simp [spare]; omega, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · simp only [groups, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        rw [show (va * 4 + vb / 16) / 4 = va by omega,
          show (va * 4 + vb / 16) % 4 * 16 + (vb % 16 * 16 + vc / 4) / 16 = vb by omega,
          show (vb % 16 * 16 + vc / 4) % 16 * 4 + vc % 4 = vc by omega]
    | case3 a b =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      obtain ⟨rfl, la⟩ := digit_value ha
      obtain ⟨rfl, lb⟩ := digit_value hb
      refine ⟨?_, vb % 16, by simp [spare]; omega, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; omega
      · simp only [groups, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        rw [show (va * 4 + vb / 16) / 4 = va by omega,
          show (va * 4 + vb / 16) % 4 * 16 + vb % 16 = vb by omega]
    | case4 => cases h
    | case5 => cases h; exact ⟨by simp [Bytes], 0, by simp [spare], rfl⟩
  · rintro ⟨hb, extra, he, rfl⟩
    fun_induction groups plus slash false extra bytes with
    | case1 a b c rest ih =>
      have ha : a < 256 := hb a (by simp)
      have hb' : b < 256 := hb b (by simp)
      have hc : c < 256 := hb c (by simp)
      have hsp : spare (a :: b :: c :: rest) = spare rest := by
        simp only [spare, List.length_cons]
        simp only [show (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 by omega]
      have := ih (fun x hx => hb x (by simp [hx])) (hsp ▸ he)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, decode,
        (value_digit hs (show a / 4 < 64 by omega)).1,
        (value_digit hs (show a % 4 * 16 + b / 16 < 64 by omega)).1,
        (value_digit hs (show b % 16 * 4 + c / 64 < 64 by omega)).1,
        (value_digit hs (show c % 64 < 64 by omega)).1, this]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq, and_true]
      omega
    | case2 a b =>
      have ha : a < 256 := hb a (by simp)
      have hb' : b < 256 := hb b (by simp)
      have he : extra < 4 := by simpa [spare] using he
      simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        decode, (value_digit hs (show a / 4 < 64 by omega)).1,
        (value_digit hs (show a % 4 * 16 + b / 16 < 64 by omega)).1,
        (value_digit hs (show b % 16 * 4 + extra < 64 by omega)).1]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq, and_true]
      omega
    | case3 a =>
      have ha : a < 256 := hb a (by simp)
      have he : extra < 16 := by simpa [spare] using he
      simp only [List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        decode, (value_digit hs (show a / 4 < 64 by omega)).1,
        (value_digit hs (show a % 4 * 16 + extra < 64 by omega)).1]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq, and_true]
      omega
    | case4 => rfl

end Stilt.Library.Encoding
