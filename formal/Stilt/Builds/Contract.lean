import Stilt.Builds.Lent

/-!
# What a call of C may change

No check reads C code, so a program states what it relies on, as the reason of an `unsafe` block
(c.unsafe-because). Two things hold of a list that `with_mut_ptr` lends:

* whatever C writes, even outside what it was lent, the list has as many elements as before, and
  each is a value of its type (`given_of`);
* when C writes nothing of the program's but what it was lent to write (`Honours`), every other
  value of the program is as it was (`Honours.elsewhere`), and so is a list that `with_ptr` lends
  (`Honours.lent`).

The second needs its condition: the example at the end is C code that writes one element too many,
and changes the list that comes after.
-/

namespace Stilt

namespace Builds

/-! ## What a program reads of C's bytes -/

theorem ofBytes_lt : ∀ bs : List UInt8, ofBytes bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have h := ofBytes_lt bs
    have hb : b.toNat < 256 := b.toNat_lt
    rw [ofBytes, List.length_cons, Nat.pow_succ]
    omega

mutual

/-- **Any bytes are a value of any type that C holds**: a number of its width, a `bool` that is
true or false whatever its byte is, and the parts of an array or a record. -/
theorem decode_of (w : Nat) : (t : CType) → (bs : List UInt8) → CVal.Of w t (decode w t bs)
  | .one s, bs => by
    have h := ofBytes_lt (bs.take (s.size w))
    have hle : 256 ^ (bs.take (s.size w)).length ≤ 256 ^ s.size w :=
      Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; omega)
    cases s <;> first | exact ⟨_, rfl⟩ | exact ⟨_, rfl, Nat.lt_of_lt_of_le h hle⟩
  | .array t n, bs => by
    rw [decode, CVal.Of]
    refine ⟨_, rfl, by simp, fun u hu => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
    exact decode_of w t _
  | .record fs, bs => by
    rw [decode, CVal.Of]
    exact ⟨_, rfl, decodeAll_of w fs 0 bs⟩

theorem decodeAll_of (w : Nat) : (fs : List CType) → (o : Nat) → (bs : List UInt8) →
    CVal.AllOf w fs (decodeAll w o fs bs)
  | [], _, _ => by rw [decodeAll, CVal.AllOf]
  | f :: fs, o, bs => by
    rw [decodeAll, CVal.AllOf]
    exact ⟨_, _, rfl, decode_of w f _, decodeAll_of w fs _ bs⟩

end

/-- `p.read_list(n)`: the elements one after another from the address `a`, and none for a count of
0 or less. -/
def readList (w : Nat) (t : CType) (m : Bytes) (a : Nat) (n : Int) : List CVal :=
  (List.range n.toNat).map fun i => readAt w t m (a + i * size w t)

/-- `read_list` reads what a list that is lent holds, and an array of C the same
(c.element-types). -/
theorem readList_write {w : Nat} (hw : Address w) {t : CType} {vs : List CVal}
    (h : ∀ v ∈ vs, CVal.Of w t v) (m : Bytes) (a : Nat) :
    readList w t (writeAt w (.array t vs.length) m a (.parts vs)) a vs.length = vs := by
  refine List.ext_getElem (by simp [readList]) fun i h₁ h₂ => ?_
  simp only [readList, List.getElem_map, List.getElem_range]
  exact read_element hw h m a h₂

/-- What the list holds once the call of `with_mut_ptr` ends: each element as `read` reads it from
the memory that C leaves, `n` of them from the address that was lent. -/
def given (w : Nat) (t : CType) (n : Nat) (m : Bytes) (a : Nat) : List CVal := readList w t m a n

/-- **Whatever C did, the list is one of its type**: it has as many elements as before, each a value
of the elements' type (c.lending-buffer). This asks nothing of the C code.

Missing from c.lending-buffer: that the list holds what C wrote when `f` raises or a handler ends
the call, and E0353.

Missing from c.element-types: `to_str`, and E0353. -/
theorem given_of (w : Nat) (t : CType) (n : Nat) (m : Bytes) (a : Nat) :
    (given w t n m a).length = n ∧ ∀ v ∈ given w t n m a, CVal.Of w t v := by
  refine ⟨by simp [given, readList], fun v hv => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
  exact decode_of w t _

/-! ## The contract -/

/-- Memory that a call of C is lent: `size` bytes from `start`, to write or only to read. -/
structure Lease where
  start : Nat
  size : Nat
  write : Bool

def Lease.Has (l : Lease) (x : Nat) : Prop := l.start ≤ x ∧ x < l.start + l.size

/-- The lease of a list of `n` elements at `a`. -/
def Lease.ofList (w : Nat) (t : CType) (n a : Nat) (write : Bool) : Lease :=
  ⟨a, n * Builds.size w t, write⟩

/-- **What a program relies on of a call of C**, from the memory `m` to the memory `m'`: of the
memory that is the program's, `mine`, the call changes only what it is lent to write. It may
change all other memory, which is C's own, and end in any way. -/
def Honours (mine : Nat → Prop) (leases : List Lease) (m m' : Bytes) : Prop :=
  ∀ x, mine x → (∀ l ∈ leases, l.write = true → ¬ l.Has x) → m' x = m x

/-- Calls that each keep to the contract keep to it one after another. -/
theorem Honours.trans {mine : Nat → Prop} {ls : List Lease} {m₁ m₂ m₃ : Bytes}
    (h : Honours mine ls m₁ m₂) (h' : Honours mine ls m₂ m₃) : Honours mine ls m₁ m₃ :=
  fun x hx hl => (h' x hx hl).trans (h x hx hl)

theorem read_same {w : Nat} {t : CType} {m m' : Bytes} {a : Nat}
    (h : ∀ x, a ≤ x → x < a + size w t → m' x = m x) : readAt w t m' a = readAt w t m a := by
  unfold readAt load
  refine congrArg _ (List.map_congr_left fun i hi => h _ (by omega) ?_)
  have := List.mem_range.1 hi
  omega

/-- **What C wasn't lent to write is as it was**: a value of the program's that stands apart from
each such lease. -/
theorem Honours.elsewhere {mine : Nat → Prop} {ls : List Lease} {m m' : Bytes}
    (h : Honours mine ls m m') {w : Nat} {t : CType} {a : Nat}
    (hm : ∀ x, a ≤ x → x < a + size w t → mine x)
    (ha : ∀ l ∈ ls, l.write = true → a + size w t ≤ l.start ∨ l.start + l.size ≤ a) :
    readAt w t m' a = readAt w t m a :=
  read_same fun x h₁ h₂ => h x (hm x h₁ h₂) fun l hl hw hx => by
    have := ha l hl hw
    unfold Lease.Has at hx
    omega

/-- **A list that `with_ptr` lends is as it was** when the call ends (c.lending-buffer): C may read
it and not write it. -/
theorem Honours.lent {mine : Nat → Prop} {ls : List Lease} {w : Nat} (hw : Address w) {t : CType}
    {vs : List CVal} (hv : ∀ v ∈ vs, CVal.Of w t v) {m m' : Bytes} {a : Nat}
    (h : Honours mine (.ofList w t vs.length a false :: ls)
      (writeAt w (.array t vs.length) m a (.parts vs)) m')
    (hm : ∀ x, a ≤ x → x < a + vs.length * size w t → mine x)
    (ha : ∀ l ∈ ls, l.write = true → a + vs.length * size w t ≤ l.start ∨ l.start + l.size ≤ a) :
    given w t vs.length m' a = vs := by
  refine Eq.trans ?_ (readList_write hw hv m a)
  refine List.map_congr_left fun i hi => ?_
  have hi : i < vs.length := by simpa using hi
  have hle : (i + 1) * size w t ≤ vs.length * size w t := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hle
  refine h.elsewhere (fun x h₁ h₂ => hm x (by omega) (by omega)) fun l hl hlw => ?_
  rcases List.mem_cons.1 hl with rfl | hl
  · cases hlw
  · have := ha l hl hlw
    omega

/-- An empty list lends no byte, so C may write none of the program's through its address. -/
theorem Honours.empty {mine : Nat → Prop} {w : Nat} {t : CType} {m m' : Bytes} {a : Nat}
    (h : Honours mine [.ofList w t 0 a true] m m') {x : Nat} (hx : mine x) : m' x = m x :=
  h x hx fun l hl _ hh => by
    obtain rfl := List.mem_singleton.1 hl
    simp only [Lease.Has, Lease.ofList, Nat.zero_mul] at hh
    omega

/-! ## Strings -/

/-- What `s.with_c_str(f)` lends for the bytes of `s`: a copy that a NUL ends. When `s` holds a
NUL, the call panics, with the offset of the first (c.lending-buffer). -/
def lentString (bs : List UInt8) : Except Nat (List UInt8) :=
  if 0 ∈ bs then .error (bs.idxOf 0) else .ok (bs ++ [0])

/-- The string that C finds at an address: the bytes before the first NUL. -/
def cString (bs : List UInt8) : List UInt8 := bs.takeWhile (· != 0)

/-- **C finds the string that was lent, whole**, and `with_c_str` panics on the strings of which it
would find a part only. -/
theorem lentString_iff {bs : List UInt8} : (∃ lent, lentString bs = .ok lent) ↔
    cString (bs ++ [0]) = bs := by
  unfold lentString cString
  by_cases h : (0 : UInt8) ∈ bs
  · rw [ite_eq_left h]
    refine ⟨fun ⟨_, he⟩ => (by cases he), fun he => ?_⟩
    have : ∀ b ∈ bs, (b != 0) = true := fun b hb => by
      rw [← he] at hb
      exact List.all_eq_true.1 List.all_takeWhile b hb
    exact absurd (this 0 h) (by decide)
  · rw [ite_eq_right h]
    refine ⟨fun _ => ?_, fun _ => ⟨_, rfl⟩⟩
    rw [List.takeWhile_append_of_pos fun b hb => by simpa using fun h0 : b = 0 => h (h0 ▸ hb)]
    simp

/-! ## Examples -/

section Outside

/-- Two lists of two bytes, one after the other. -/
def side : Bytes := store (fun _ => 0) 100 [1, 2, 3, 4]

-- C doubles the elements of the first list, which it was lent.
example : (readList 8 (.one .u8) (store side 100 [2, 4]) 100 2).map CVal.toBits = [2, 4] ∧
    (readList 8 (.one .u8) (store side 100 [2, 4]) 102 2).map CVal.toBits = [3, 4] := by decide

-- C writes three elements through the address of a list of two: the other list changes.
example : (readList 8 (.one .u8) (store side 100 [2, 4, 9]) 102 2).map CVal.toBits = [9, 4] := by
  decide

/-- So it breaks the contract. -/
example : ¬ Honours (fun x => 100 ≤ x ∧ x < 104) [.ofList 8 (.one .u8) 2 100 true] side
    (store side 100 [2, 4, 9]) := fun h =>
  absurd (h 102 (by decide) fun l hl _ hh => by
    obtain rfl := List.mem_singleton.1 hl
    exact absurd hh.2 (by decide)) (by decide)

-- A byte that C leaves in a `bool` is `true` unless it is 0.
example : (readList 8 (.one .bool) (store side 100 [0, 7]) 100 2).map CVal.isTrue =
    [false, true] := by decide

example : lentString [104, 105] = .ok [104, 105, 0] ∧ lentString [104, 0, 105, 0] = .error 1 :=
  ⟨rfl, rfl⟩

end Outside

end Builds

end Stilt
