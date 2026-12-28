import Stilt.Builds.Contract

/-!
# Addresses, and the value whose bytes are 0

Two of the operations of `std.c` (c.module-std-c). `p.offset(n)` moves an address by `n` elements,
forward or back, and wraps as a `u64` does. `c.zero()` is the value that C holds as bytes that are
all 0, which a program gives to C for a struct that C fills.
-/

namespace Stilt

namespace Builds

/-- `p.offset(n)`: `n` elements of the pointer's type from its address, wrapping
(c.module-std-c).

Missing from c.module-std-c: which modules may name each operation, `is_null`, and what the
implementations of `Eq`, `Ord`, `Hash` and `Show` give. -/
def offset (w : Nat) (t : CType) (a : BitVec 64) (n : Int) : BitVec 64 :=
  a + BitVec.ofInt 64 (n * size w t)

/-- **Two moves are one**, whatever each wraps, so a move back undoes a move. -/
theorem offset_offset (w : Nat) (t : CType) (a : BitVec 64) (n k : Int) :
    offset w t (offset w t a n) k = offset w t a (n + k) := by
  unfold offset
  rw [BitVec.add_assoc, ← BitVec.ofInt_add, Int.add_mul]

theorem offset_zero (w : Nat) (t : CType) (a : BitVec 64) : offset w t a 0 = a := by
  simp [offset]

/-- **`offset` finds the elements of a list that is lent**: the address of the element `i` is `i`
sizes from the first, when the list lies in memory. -/
theorem offset_element {w : Nat} {t : CType} {a : BitVec 64} {i : Nat}
    (h : a.toNat + i * size w t < 2 ^ 64) :
    (offset w t a i).toNat = a.toNat + i * size w t := by
  have : BitVec.ofInt 64 ((i : Int) * size w t) = BitVec.ofNat 64 (i * size w t) := by
    rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  rw [offset, this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

mutual

/-- `c.zero()`: 0 for a number and an address, `false`, and an array or a record of these. -/
def CVal.zero : CType → CVal
  | .one .bool => .flag false
  | .one _ => .bits 0
  | .array t n => .parts (List.replicate n (CVal.zero t))
  | .record fs => .parts (CVal.zeros fs)

def CVal.zeros : List CType → List CVal
  | [] => []
  | f :: fs => CVal.zero f :: CVal.zeros fs

end

theorem ofBytes_zeros : ∀ {bs : List UInt8}, (∀ b ∈ bs, b = 0) → ofBytes bs = 0
  | [], _ => rfl
  | b :: bs, h => by
    rw [ofBytes, h b List.mem_cons_self, ofBytes_zeros fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

mutual

/-- **`c.zero()` is the value of bytes that are all 0**, for every type that C holds
(c.module-std-c). -/
theorem decode_zeros (w : Nat) : (t : CType) → {bs : List UInt8} → (∀ b ∈ bs, b = 0) →
    decode w t bs = .zero t
  | .one s, bs, h => by
    have h0 : (bs.headD 0 != 0) = false := by
      cases bs with
      | nil => rfl
      | cons b bs => rw [h b List.mem_cons_self]; rfl
    have ht : ofBytes (bs.take (s.size w)) = 0 :=
      ofBytes_zeros fun b hb => h b (List.mem_of_mem_take hb)
    cases s <;> simp only [decode, CVal.zero, h0, ht]
  | .array t n, bs, h => by
    rw [decode, CVal.zero]
    refine congrArg _ (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
    rw [List.getElem_map, List.getElem_replicate]
    exact decode_zeros w t fun b hb => h b (List.mem_of_mem_drop hb)
  | .record fs, bs, h => by
    rw [decode, CVal.zero]
    exact congrArg _ (decodeAll_zeros w fs h)

theorem decodeAll_zeros (w : Nat) : (fs : List CType) → {o : Nat} → {bs : List UInt8} →
    (∀ b ∈ bs, b = 0) → decodeAll w o fs bs = CVal.zeros fs
  | [], _, _, _ => by rw [decodeAll, CVal.zeros]
  | f :: fs, _, bs, h => by
    rw [decodeAll, CVal.zeros, decode_zeros w f fun b hb => h b (List.mem_of_mem_drop hb),
      decodeAll_zeros w fs h]

end

/-- It is a value of its type. -/
theorem zero_of (w : Nat) (t : CType) : CVal.Of w t (.zero t) := by
  rw [← decode_zeros w t (bs := []) (by simp)]
  exact decode_of w t []

/-! ## Examples -/

-- Back by one element from the third, and past the last address.
example : offset 8 (.one .i32) 108 (-1) = 104 ∧
    offset 8 (.one .u64) (BitVec.ofNat 64 (2 ^ 64 - 8)) 2 = 8 := by decide

-- A struct of a number and an address.
example : (CVal.zero (.record node)).items.map CVal.toBits = [0, 0] := by decide

end Builds

end Stilt
