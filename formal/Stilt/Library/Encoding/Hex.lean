import Stilt.Library.Encoding.Base64

/-!
# Hexadecimal

`to_hex` writes two lowercase digits for each byte, and `from_hex` reads two digits of either
case for each, and nothing else (std.encoding).
-/

namespace Stilt.Library.Encoding

/-- `hex_digit(d)`. -/
def hexDigit (d : Nat) : Nat := if d < 10 then d + 48 else d + 87

/-- `hex_value(c)`. -/
def hexValue (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else none

/-- `to_hex(bytes)`. -/
def toHex (bytes : List Nat) : List Nat := Id.run do
  let mut out := []
  for x in bytes do
    out := Lists.push out (hexDigit (x >>> 4))
    out := Lists.push out (hexDigit (x &&& 15))
  return out

/-- `from_hex(text)`. -/
def fromHex (b : List Nat) : Option (List Nat) := do
  if b.length % 2 ≠ 0 then failure
  let mut out := []
  for i in List.range (b.length / 2) do
    let high ← hexValue (b[2 * i]?.getD 0)
    let low ← hexValue (b[2 * i + 1]?.getD 0)
    out := Lists.push out (high <<< 4 ||| low)
  return out

/-- A digit from `A` to `F` in lowercase. -/
def lower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 70 then c + 32 else c

theorem hexValue_iff {c d : Nat} : hexValue c = some d ↔ d < 16 ∧ lower c = hexDigit d := by
  unfold hexValue lower hexDigit
  constructor
  · intro h
    split at h
    · cases h; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · split at h
      · cases h; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · split at h
        · cases h; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
        · cases h
  · rintro ⟨hd, h⟩
    by_cases hc : 65 ≤ c ∧ c ≤ 70
    · rw [ite_eq_left hc] at h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]
      by_cases h10 : d < 10
      · rw [ite_eq_left h10] at h; omega
      · rw [ite_eq_right h10] at h; congr 1; omega
    · rw [ite_eq_right hc] at h
      by_cases h10 : d < 10
      · rw [ite_eq_left h10] at h; rw [ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right h10] at h
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

/-- Two lowercase digits for each byte: the high four bits, then the low four (std.encoding). -/
theorem toHex_eq (bytes : List Nat) :
    toHex bytes = bytes.flatMap fun x => [hexDigit (x / 16), hexDigit (x % 16)] := by
  dsimp only [toHex]
  rw [Lists.forIn_pure (fun x => [hexDigit (x / 16), hexDigit (x % 16)]) (by
    intro x s
    rw [show x / 16 = x >>> 4 by rw [Nat.shiftRight_eq_div_pow],
      show x % 16 = x &&& 15 from (Nat.and_two_pow_sub_one_eq_mod x 4).symm]
    simp [Lists.push])]
  simp

/-- What `from_hex` reads, two digits at a time. -/
def pairs : List Nat → Option (List Nat)
  | h :: l :: rest => do
    let high ← hexValue h
    let low ← hexValue l
    let bytes ← pairs rest
    return (high * 16 + low) :: bytes
  | [_] => none
  | [] => some []

theorem fromHex_eq (b : List Nat) : fromHex b = pairs b := by
  let step (b : List Nat) (i : Nat) : Option Nat := do
    let high ← hexValue (b[2 * i]?.getD 0)
    let low ← hexValue (b[2 * i + 1]?.getD 0)
    return high <<< 4 ||| low
  have loop : ∀ (l : List Nat) (out : List Nat) (f : Nat → List Nat → Option (ForInStep (List Nat))),
      (∀ x s, f x s = (step b x).map fun g => .yield (s ++ [g])) →
      forIn l out f = (l.mapM (step b)).map fun gs => out ++ gs := by
    intro l
    induction l with
    | nil => intro out f _; simp
    | cons x l ih =>
      intro out f h
      simp only [List.forIn_cons, h, List.mapM_cons]
      cases step b x with
      | none => rfl
      | some g =>
        have := ih (out ++ [g]) f h
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, this]
        cases l.mapM (step b) <;> simp
  have run : fromHex b = if b.length % 2 ≠ 0 then none else
      (List.range (b.length / 2)).mapM (step b) := by
    unfold fromHex
    by_cases h2 : b.length % 2 ≠ 0
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      refine (congrArg (· >>= _) (loop _ [] _ (by
        intro x s
        simp only [step]
        cases hexValue (b[2 * x]?.getD 0) <;> cases hexValue (b[2 * x + 1]?.getD 0) <;> rfl))).trans ?_
      cases List.mapM (step b) (List.range (b.length / 2)) <;> simp
  rw [run]
  clear run loop
  fun_induction pairs b with
  | case1 h l rest ih =>
    have hm : (h :: l :: rest).length % 2 = rest.length % 2 := by
      simp only [List.length_cons]; omega
    have hr : List.range ((h :: l :: rest).length / 2) =
        0 :: (List.range (rest.length / 2)).map (· + 1) := by
      rw [show (h :: l :: rest).length / 2 = rest.length / 2 + 1 by simp only [List.length_cons]; omega,
        List.range_succ_eq_map]
    have hs : ∀ is : List Nat, (is.map (· + 1)).mapM (step (h :: l :: rest)) = is.mapM (step rest) := by
      intro is
      have one : ∀ i, step (h :: l :: rest) (i + 1) = step rest i := by
        intro i
        simp only [step, show 2 * (i + 1) = 2 * i + 2 by omega, List.getElem?_cons_succ,
          show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
      induction is with
      | nil => rfl
      | cons i is ih => simp only [List.map_cons, List.mapM_cons, one, ih]
    rw [hm, hr, List.mapM_cons, hs, ← ih]
    have h0 : step (h :: l :: rest) 0 = (do
        let high ← hexValue h
        let low ← hexValue l
        return high * 16 + low) := by
      simp only [step, Nat.mul_zero, List.getElem?_cons_zero, Option.getD_some, Nat.zero_add,
        List.getElem?_cons_succ]
      cases h1 : hexValue h with
      | none => rfl
      | some high =>
        cases h2 : hexValue l with
        | none => rfl
        | some low =>
          have := (hexValue_iff.1 h2).1
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
          rw [or_byte (show low < 2 ^ 4 by omega)]
    rw [h0]
    by_cases h1 : rest.length % 2 ≠ 0
    · rw [ite_eq_left h1, ite_eq_left h1]
      cases hexValue h <;> cases hexValue l <;> rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      cases hexValue h <;> cases hexValue l <;>
        cases (List.range (rest.length / 2)).mapM (step rest) <;> rfl
  | case2 a => rfl
  | case3 => rfl

/-- `from_hex` reads exactly the texts that are `to_hex`'s once their digits are lowercase
(std.encoding). -/
theorem fromHex_iff {t bytes : List Nat} :
    fromHex t = some bytes ↔ Bytes bytes ∧ t.map lower = toHex bytes := by
  rw [fromHex_eq, toHex_eq]
  constructor
  · intro h
    fun_induction pairs t generalizing bytes with
    | case1 a b rest ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨high, h1, low, h2, bs, h3, rfl⟩ := h
      obtain ⟨l1, e1⟩ := hexValue_iff.1 h1
      obtain ⟨l2, e2⟩ := hexValue_iff.1 h2
      obtain ⟨hb, he⟩ := ih h3
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hb x hx
      · simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, he, e1, e2]
        rw [show (high * 16 + low) / 16 = high by omega, show (high * 16 + low) % 16 = low by omega]
    | case2 => cases h
    | case3 => cases h; exact ⟨by simp [Bytes], rfl⟩
  · rintro ⟨hb, he⟩
    induction bytes generalizing t with
    | nil => obtain rfl : t = [] := by simpa using he
             rfl
    | cons x bytes ih =>
      match t, he with
      | a :: b :: rest, he =>
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.cons.injEq] at he
        have hx := hb x (by simp)
        rw [pairs, hexValue_iff.2 ⟨by omega, he.1⟩, hexValue_iff.2 ⟨by omega, he.2.1⟩,
          ih (fun y hy => hb y (by simp [hy])) he.2.2]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
          List.cons.injEq, and_true]
        omega
      | [a], he => simp at he
      | [], he => simp at he

/-- What `to_hex` writes, `from_hex` reads back. -/
theorem fromHex_toHex {bytes : List Nat} (h : Bytes bytes) : fromHex (toHex bytes) = some bytes := by
  refine fromHex_iff.2 ⟨h, ?_⟩
  rw [toHex_eq]
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
  have := h x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have low : ∀ d < 16, lower (hexDigit d) = hexDigit d := by decide
  rcases hc with rfl | rfl
  · exact low _ (by omega)
  · exact low _ (by omega)

/-- The examples of the source. -/
example : toHex [0, 15, 171] = [48, 48, 48, 102, 97, 98] ∧
    fromHex [48, 48, 48, 102, 65, 66] = some [0, 15, 171] ∧ fromHex [97, 98, 99] = none ∧
    fromHex [122, 122] = none := by decide

end Stilt.Library.Encoding
