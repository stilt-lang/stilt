import Stilt.Builds.Bytes

/-!
# C's memory

`read_write`: what a write puts at an address, a read gives back. `read_element` and `read_field`:
C finds each element of a list that is lent, and each field of a record, where `offsets` says
(c.records, c.lending-buffer).
-/

namespace Stilt

namespace Builds

/-- What C's memory holds at each address. -/
abbrev Bytes := Nat → UInt8

/-- Memory with `bs` from the address `a` on. -/
def store (m : Bytes) (a : Nat) (bs : List UInt8) : Bytes := fun x =>
  if a ≤ x ∧ x < a + bs.length then bs.getD (x - a) 0 else m x

/-- The `n` bytes from the address `a` on. -/
def load (m : Bytes) (a n : Nat) : List UInt8 := (List.range n).map fun i => m (a + i)

/-- `p.write(v)`, at the address of `p` (c.element-types). -/
def writeAt (w : Nat) (t : CType) (m : Bytes) (a : Nat) (v : CVal) : Bytes :=
  store m a (encode w t v)

/-- `p.read()`. -/
def readAt (w : Nat) (t : CType) (m : Bytes) (a : Nat) : CVal := decode w t (load m a (size w t))

/-- The bytes read inside those written. -/
theorem load_store (m : Bytes) (a k n : Nat) (bs : List UInt8) (h : k + n ≤ bs.length) :
    load (store m a bs) (a + k) n = (bs.drop k).take n := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take, List.getElem?_drop, load, List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi, Option.map_some, ite_eq_left hi, store,
      ite_eq_left (by omega), show a + k + i - a = k + i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hi), ite_eq_right hi]; rfl

/-- **What a write puts at an address, a read gives back.** -/
theorem read_write {w : Nat} (hw : Address w) {t : CType} {v : CVal} (h : CVal.Of w t v)
    (m : Bytes) (a : Nat) : readAt w t (writeAt w t m a v) a = v := by
  have hlen := encode_length hw t h
  have := load_store m a 0 (size w t) (encode w t v) (by omega)
  rw [Nat.add_zero, List.drop_zero] at this
  rw [readAt, writeAt, this, ← hlen, List.take_length]
  exact decode_encode hw t h

/-- **A write changes the bytes of its value alone.** -/
theorem write_elsewhere {w : Nat} (hw : Address w) {t : CType} {v : CVal} (h : CVal.Of w t v)
    (m : Bytes) (a x : Nat) (hx : x < a ∨ a + size w t ≤ x) : writeAt w t m a v x = m x := by
  rw [writeAt, store, encode_length hw t h]
  exact ite_eq_right (by omega)

/-- What a read finds of one part of a value that a write put there. -/
theorem read_part {w : Nat} (hw : Address w) {t f : CType} {v u : CVal}
    (hu : CVal.Of w f u) {k : Nat} {rest : List UInt8} (m : Bytes) (a : Nat)
    (hk : (encode w t v).drop k = encode w f u ++ rest) :
    readAt w f (writeAt w t m a v) (a + k) = u := by
  have h₁ := encode_length hw f hu
  have h₂ := congrArg List.length hk
  rw [List.length_drop, List.length_append, h₁] at h₂
  have hle : k + size w f ≤ (encode w t v).length ∨ size w f = 0 := by omega
  rcases hle with hle | h0
  · rw [readAt, writeAt, load_store m a k _ _ hle, hk, List.take_left' h₁]
    exact decode_encode hw f hu
  · rw [readAt, h0]
    have : encode w f u = [] := List.length_eq_zero_iff.1 (h₁.trans h0)
    rw [← decode_encode hw f hu, this]; rfl

/-- **C finds the element `i` of a list that is lent `i` sizes from its start**, as `p.offset(i)`
gives it (c.lending-buffer, c.element-types).

Missing from c.lending-buffer: the calls of the methods, how long an address lasts, the empty list,
`with_c_str`, and E0353.

Missing from c.element-types: `to_str`, a count of 0 or less, and E0353. -/
theorem read_element {w : Nat} (hw : Address w) {t : CType} {vs : List CVal}
    (h : ∀ v ∈ vs, CVal.Of w t v) (m : Bytes) (a : Nat) {i : Nat} (hi : i < vs.length) :
    readAt w t (writeAt w (.array t vs.length) m a (.parts vs)) (a + i * size w t) = vs[i] := by
  refine read_part hw (h _ (List.getElem_mem hi))
    (rest := (vs.drop (i + 1)).flatMap (encode w t)) m a ?_
  rw [encode, CVal.items, drop_flatMap fun u hu => encode_length hw t (h u hu),
    List.drop_eq_getElem_cons hi, List.flatMap_cons]

theorem encodeAll_drop {w : Nat} (hw : Address w) {fs : List CType} {o i k : Nat} {f : CType}
    {vs : List CVal} {u : CVal} (h : CVal.AllOf w fs vs) (hk : (offsets w o fs)[i]? = some k)
    (hf : fs[i]? = some f) (hu : vs[i]? = some u) :
    CVal.Of w f u ∧ ∃ rest, (encodeAll w o fs vs).drop (k - o) = encode w f u ++ rest := by
  induction fs generalizing o i vs with
  | nil => simp at hf
  | cons g fs ih =>
    rw [CVal.AllOf] at h
    obtain ⟨x, xs, rfl, hx, hall⟩ := h
    have hup := le_up o (align_width hw g).pos
    rw [encodeAll, List.headD_cons, List.tail_cons]
    cases i with
    | zero =>
      simp only [offsets, List.getElem?_cons_zero, Option.some.injEq] at hk hf hu
      subst hk hf hu
      exact ⟨hx, _, List.drop_left' (by rw [List.length_replicate])⟩
    | succ i =>
      simp only [offsets, List.getElem?_cons_succ] at hk hf hu
      obtain ⟨hu', rest, hr⟩ := ih hall hk hf hu
      have hle := (offsets_at hw hk hf).2.1
      refine ⟨hu', rest, ?_⟩
      rw [← List.append_assoc, show k - o = (zeros (up o (align w g) - o) ++ encode w g x).length +
        (k - (up o (align w g) + size w g)) by
          rw [List.length_append, List.length_replicate, encode_length hw g hx]; omega,
        ← List.drop_drop, List.drop_left]
      exact hr

/-- **C finds each field of a record where `offsets` says** (c.records). -/
theorem read_field {w : Nat} (hw : Address w) {fs : List CType} {vs : List CVal}
    (h : CVal.AllOf w fs vs) (m : Bytes) (a : Nat) {i k : Nat} {f : CType} {u : CVal}
    (hk : (offsets w 0 fs)[i]? = some k) (hf : fs[i]? = some f) (hu : vs[i]? = some u) :
    readAt w f (writeAt w (.record fs) m a (.parts vs)) (a + k) = u := by
  obtain ⟨hu', rest, hr⟩ := encodeAll_drop hw h hk hf hu
  have hk' := (offsets_at hw hk hf).2.2
  have hlen := encodeAll_length hw fs (o := 0) h
  refine read_part hw hu'
    (rest := rest ++ zeros (size w (.record fs) - ends w 0 fs)) m a ?_
  rw [encode, CVal.items, List.drop_append_of_le_length (by omega), ← List.append_assoc]
  exact congrArg (· ++ _) hr

end Builds

end Stilt
