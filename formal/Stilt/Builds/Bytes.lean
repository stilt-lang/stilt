import Stilt.Builds.Layout

/-!
# What C reads and writes

`encode` gives the bytes of a value as C holds it, and `decode` the value of such bytes
(c.element-types, c.records). `decode_encode`: the bytes of a value give it back.
`encode_padding`: a byte that no field holds is written as 0. `decode_held`: such a byte is never
read.

Every target of Stilt's holds a number's lowest byte first.
-/

namespace Stilt

namespace Builds

/-- A value that C holds: the bits of a number or an address, a `bool`, or the parts of an array or
a record. -/
inductive CVal where
  | bits (n : Nat)
  | flag (b : Bool)
  | parts (vs : List CVal)

def CVal.toBits : CVal → Nat
  | .bits n => n
  | _ => 0

def CVal.isTrue : CVal → Bool
  | .flag b => b
  | _ => false

def CVal.items : CVal → List CVal
  | .parts vs => vs
  | _ => []

mutual

/-- Whether a value is one of a type. -/
def CVal.Of (w : Nat) : CType → CVal → Prop
  | .one .bool, v => ∃ b, v = .flag b
  | .one s, v => ∃ n, v = .bits n ∧ n < 256 ^ s.size w
  | .array t n, v => ∃ vs, v = .parts vs ∧ vs.length = n ∧ ∀ u ∈ vs, CVal.Of w t u
  | .record fs, v => ∃ vs, v = .parts vs ∧ CVal.AllOf w fs vs

def CVal.AllOf (w : Nat) : List CType → List CVal → Prop
  | [], vs => vs = []
  | f :: fs, vs => ∃ u us, vs = u :: us ∧ CVal.Of w f u ∧ CVal.AllOf w fs us

end

/-! ## Bytes -/

/-- The `k` bytes of a number, the lowest first. -/
def toBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => .ofNat n :: toBytes k (n / 256)

/-- The number that bytes are. -/
def ofBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofBytes bs

abbrev zeros (n : Nat) : List UInt8 := List.replicate n 0

mutual

/-- The bytes of a value: an array's elements one after another, and a record's fields where they
stand, with 0 between them and after the last. -/
def encode (w : Nat) : CType → CVal → List UInt8
  | .one .bool, v => [if v.isTrue then 1 else 0]
  | .one s, v => toBytes (s.size w) v.toBits
  | .array t _, v => v.items.flatMap (encode w t)
  | .record fs, v => encodeAll w 0 fs v.items ++ zeros (size w (.record fs) - ends w 0 fs)

def encodeAll (w o : Nat) : List CType → List CVal → List UInt8
  | [], _ => []
  | f :: fs, vs => zeros (up o (align w f) - o) ++ (encode w f (vs.headD (.bits 0)) ++
      encodeAll w (up o (align w f) + size w f) fs vs.tail)

/-- The value of bytes. A `bool` is a byte that isn't 0. -/
def decode (w : Nat) : CType → List UInt8 → CVal
  | .one .bool, bs => .flag (bs.headD 0 != 0)
  | .one s, bs => .bits (ofBytes (bs.take (s.size w)))
  | .array t n, bs => .parts ((List.range n).map fun i => decode w t (bs.drop (i * size w t)))
  | .record fs, bs => .parts (decodeAll w 0 fs bs)

def decodeAll (w o : Nat) : List CType → List UInt8 → List CVal
  | [], _ => []
  | f :: fs, bs => decode w f (bs.drop (up o (align w f))) ::
      decodeAll w (up o (align w f) + size w f) fs bs

/-- Whether a scalar holds the byte `i` of a value. The others are padding. -/
def holds (w : Nat) : CType → Nat → Bool
  | .one s, i => i < s.size w
  | .array t n, i => i < n * size w t && holds w t (i % size w t)
  | .record fs, i => holdsAny w 0 fs i

def holdsAny (w o : Nat) : List CType → Nat → Bool
  | [], _ => false
  | f :: fs, i => (up o (align w f) ≤ i && holds w f (i - up o (align w f))) ||
      holdsAny w (up o (align w f) + size w f) fs i

end

theorem toBytes_length (k n : Nat) : (toBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toBytes, ih]

theorem ofBytes_toBytes (k n : Nat) (h : n < 256 ^ k) : ofBytes (toBytes k n) = n := by
  induction k generalizing n with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [toBytes, ofBytes, ih _ (Nat.div_lt_of_lt_mul (by omega)), UInt8.toNat_ofNat']
    omega

/-! ## Sizes -/

mutual

/-- **A value takes the bytes of its type's size.** -/
theorem encode_length {w : Nat} (hw : Address w) : (t : CType) → {v : CVal} → CVal.Of w t v →
    (encode w t v).length = size w t
  | .one s, v, _ => by
    rw [size]
    cases s <;> simp [encode, toBytes_length, Scalar.size]
  | .array t n, v, h => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, rfl, hall⟩ := h
    rw [size, encode, CVal.items]
    induction vs with
    | nil => simp
    | cons u us ih =>
      rw [List.flatMap_cons, List.length_append, encode_length hw t (hall u List.mem_cons_self),
        ih fun x hx => hall x (List.mem_cons_of_mem _ hx), List.length_cons, Nat.succ_mul,
        Nat.add_comm]
  | .record fs, v, h => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, hall⟩ := h
    have h₁ := encodeAll_length hw fs (o := 0) hall
    have h₂ := (size_record hw fs).2.1
    rw [encode, CVal.items, List.length_append, List.length_replicate]
    omega

theorem encodeAll_length {w : Nat} (hw : Address w) : (fs : List CType) → {o : Nat} →
    {vs : List CVal} → CVal.AllOf w fs vs → o + (encodeAll w o fs vs).length = ends w o fs
  | [], _, _, _ => by rw [encodeAll, ends]; rfl
  | f :: fs, o, vs, h => by
    rw [CVal.AllOf] at h
    obtain ⟨u, us, rfl, hu, hall⟩ := h
    have h₁ := encode_length hw f hu
    have h₂ := encodeAll_length hw fs (o := up o (align w f) + size w f) hall
    have h₃ := le_up o (align_width hw f).pos
    rw [encodeAll, ends, List.headD_cons, List.tail_cons]
    simp only [List.length_append, List.length_replicate]
    omega

end

mutual

theorem holds_lt {w : Nat} (hw : Address w) : (t : CType) → {i : Nat} → holds w t i = true →
    i < size w t
  | .one s, i, h => by rw [holds] at h; rw [size]; exact of_decide_eq_true h
  | .array t n, i, h => by
    rw [holds, Bool.and_eq_true] at h; rw [size]; exact of_decide_eq_true h.1
  | .record fs, i, h => by
    rw [holds] at h
    exact Nat.lt_of_lt_of_le (holdsAny_lt hw fs h).2 (size_record hw fs).2.1

theorem holdsAny_lt {w : Nat} (hw : Address w) : (fs : List CType) → {o i : Nat} →
    holdsAny w o fs i = true → o ≤ i ∧ i < ends w o fs
  | [], _, _, h => by rw [holdsAny] at h; cases h
  | f :: fs, o, i, h => by
    rw [holdsAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ := le_up o (align_width hw f).pos
    have h₂ := le_ends hw fs (up o (align w f) + size w f)
    rw [ends]
    rcases h with ⟨h, h'⟩ | h
    · have := holds_lt hw f h'
      omega
    · have := holdsAny_lt hw fs h
      omega

end

/-! ## Reading -/

mutual

/-- **A byte that no field holds is never read**: two runs of bytes that are the same where a scalar
holds them are one value. -/
theorem decode_held {w : Nat} (hw : Address w) : (t : CType) → {bs bs' : List UInt8} →
    (∀ i, holds w t i = true → bs[i]? = bs'[i]?) → decode w t bs = decode w t bs'
  | .one s, bs, bs', h => by
    have ht : bs.take (s.size w) = bs'.take (s.size w) := List.ext_getElem? fun i => by
      rw [List.getElem?_take, List.getElem?_take]
      split
      · rename_i hi; exact h i (by rw [holds]; exact decide_eq_true hi)
      · rfl
    have h0 : bs.headD 0 = bs'.headD 0 := by
      have := h 0 (by rw [holds]; exact decide_eq_true (s.width hw).pos)
      rw [List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.head?_eq_getElem?, this]
    cases s <;> simp only [decode, h0, ht]
  | .array t n, bs, bs', h => by
    rw [decode, decode]
    refine congrArg _ (List.map_congr_left fun j hj => decode_held hw t fun i hi => ?_)
    have hj := List.mem_range.1 hj
    have hlt := holds_lt hw t hi
    have hle : (j + 1) * size w t ≤ n * size w t := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hle
    rw [List.getElem?_drop, List.getElem?_drop]
    refine h _ ?_
    rw [holds, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_comm j, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hlt]
    exact ⟨by rw [Nat.mul_comm (size w t)]; omega, hi⟩
  | .record fs, bs, bs', h => by
    rw [decode, decode]
    exact congrArg _ (decodeAll_held hw fs fun i hi => h i (by rw [holds]; exact hi))

theorem decodeAll_held {w : Nat} (hw : Address w) : (fs : List CType) → {o : Nat} →
    {bs bs' : List UInt8} → (∀ i, holdsAny w o fs i = true → bs[i]? = bs'[i]?) →
    decodeAll w o fs bs = decodeAll w o fs bs'
  | [], _, _, _, _ => by rw [decodeAll, decodeAll]
  | f :: fs, o, bs, bs', h => by
    rw [decodeAll, decodeAll]
    congr 1
    · refine decode_held hw f fun i hi => ?_
      rw [List.getElem?_drop, List.getElem?_drop]
      refine h _ ?_
      rw [holdsAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inl ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hi⟩
    · exact decodeAll_held hw fs fun i hi => h i (by
        rw [holdsAny, Bool.or_eq_true]; exact .inr hi)

end

/-- What follows a value's bytes isn't read. -/
theorem decode_append {w : Nat} (hw : Address w) (t : CType) (bs rest : List UInt8)
    (h : bs.length = size w t) : decode w t (bs ++ rest) = decode w t bs :=
  decode_held hw t fun _ hi => List.getElem?_append_left (by rw [h]; exact holds_lt hw t hi)

/-- The bytes of the elements from `i` on. -/
theorem drop_flatMap {f : CVal → List UInt8} {vs : List CVal} {n : Nat}
    (h : ∀ u ∈ vs, (f u).length = n) (i : Nat) :
    (vs.flatMap f).drop (i * n) = (vs.drop i).flatMap f := by
  induction i generalizing vs with
  | zero => simp
  | succ i ih =>
    cases vs with
    | nil => simp
    | cons u us =>
      rw [List.flatMap_cons, List.drop_succ_cons, ← ih fun x hx => h x (List.mem_cons_of_mem _ hx),
        Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (h u List.mem_cons_self)]

mutual

/-- **The bytes of a value give it back.** -/
theorem decode_encode {w : Nat} (hw : Address w) : (t : CType) → {v : CVal} → CVal.Of w t v →
    decode w t (encode w t v) = v
  | .one s, v, h => by
    cases s with
    | bool =>
      rw [CVal.Of] at h
      obtain ⟨b, rfl⟩ := h
      cases b <;> simp [decode, encode, CVal.isTrue]
    | _ =>
      rw [CVal.Of] at h
      · obtain ⟨n, rfl, hn⟩ := h
        simp only [decode, encode, CVal.toBits]
        rw [List.take_of_length_le (by rw [toBytes_length]; exact Nat.le_refl _),
          ofBytes_toBytes _ _ hn]
      · intro h; cases h
  | .array t n, v, h => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, rfl, hall⟩ := h
    rw [decode, encode, CVal.items]
    refine congrArg _ (List.ext_getElem (by simp) fun i hi hi' => ?_)
    rw [List.getElem_map, List.getElem_range,
      drop_flatMap (fun u hu => encode_length hw t (hall u hu)) i, List.drop_eq_getElem_cons hi',
      List.flatMap_cons, decode_append hw t _ _
        (encode_length hw t (hall _ (List.getElem_mem hi')))]
    exact decode_encode hw t (hall _ (List.getElem_mem hi'))
  | .record fs, v, h => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, hall⟩ := h
    rw [decode, encode, CVal.items]
    exact congrArg _ (decodeAll_encodeAll hw fs [] _ rfl hall)

theorem decodeAll_encodeAll {w : Nat} (hw : Address w) : (fs : List CType) → {o : Nat} →
    {vs : List CVal} → (before after : List UInt8) → before.length = o → CVal.AllOf w fs vs →
    decodeAll w o fs (before ++ (encodeAll w o fs vs ++ after)) = vs
  | [], _, _, _, _, _, h => by rw [CVal.AllOf] at h; rw [decodeAll, h]
  | f :: fs, o, vs, before, after, ho, h => by
    rw [CVal.AllOf] at h
    obtain ⟨u, us, rfl, hu, hall⟩ := h
    have h₁ := encode_length hw f hu
    have h₂ := le_up o (align_width hw f).pos
    have hpre : (before ++ zeros (up o (align w f) - o)).length = up o (align w f) := by
      rw [List.length_append, List.length_replicate]; omega
    rw [decodeAll, encodeAll, List.headD_cons, List.tail_cons]
    simp only [List.append_assoc]
    congr 1
    · rw [← List.append_assoc before, List.drop_left' hpre, decode_append hw f _ _ h₁]
      exact decode_encode hw f hu
    · have := decodeAll_encodeAll hw fs (o := up o (align w f) + size w f)
        (before ++ (zeros (up o (align w f) - o) ++ encode w f u)) after (by
          rw [← List.append_assoc, List.length_append, hpre, h₁]) hall
      simpa only [List.append_assoc] using this

end

/-! ## Padding -/

theorem zeros_get {n i : Nat} (h : i < n) : (zeros n)[i]? = some 0 := by simp [h]

mutual

/-- **A byte that no field holds is written as 0.** -/
theorem encode_padding {w : Nat} (hw : Address w) : (t : CType) → {v : CVal} → CVal.Of w t v →
    {i : Nat} → i < size w t → holds w t i = false → (encode w t v)[i]? = some 0
  | .one s, v, _, i, hi, h => by
    rw [holds] at h; rw [size] at hi
    exact absurd hi (of_decide_eq_false h)
  | .array t n, v, h, i, hi, hh => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, rfl, hall⟩ := h
    rw [size] at hi
    have hpos : 0 < size w t := Nat.pos_of_ne_zero fun h => by rw [h] at hi; omega
    have hdiv : i / size w t < vs.length := (Nat.div_lt_iff_lt_mul hpos).2 hi
    have hmod := Nat.mod_lt i hpos
    have hmem := List.getElem_mem hdiv
    have hsplit : i = i / size w t * size w t + i % size w t := by
      have := Nat.div_add_mod i (size w t); rw [Nat.mul_comm] at this; omega
    rw [holds, decide_eq_true hi, Bool.true_and] at hh
    rw [encode, CVal.items, hsplit, ← List.getElem?_drop,
      drop_flatMap (fun u hu => encode_length hw t (hall u hu)), List.drop_eq_getElem_cons hdiv,
      List.flatMap_cons, List.getElem?_append_left (by
        rw [encode_length hw t (hall _ hmem)]; exact hmod)]
    exact encode_padding hw t (hall _ hmem) hmod hh
  | .record fs, v, h, i, hi, hh => by
    rw [CVal.Of] at h
    obtain ⟨vs, rfl, hall⟩ := h
    rw [holds] at hh
    have hlen := encodeAll_length hw fs (o := 0) hall
    rw [encode, CVal.items]
    by_cases hlt : i < ends w 0 fs
    · rw [List.getElem?_append_left (by omega)]
      have := encodeAll_padding hw fs (o := 0) hall (i := i) (by omega) hlt hh
      simpa using this
    · rw [List.getElem?_append_right (by omega)]
      exact zeros_get (by omega)

theorem encodeAll_padding {w : Nat} (hw : Address w) : (fs : List CType) → {o : Nat} →
    {vs : List CVal} → CVal.AllOf w fs vs → {i : Nat} → o ≤ i → i < ends w o fs →
    holdsAny w o fs i = false → (encodeAll w o fs vs)[i - o]? = some 0
  | [], _, _, _, _, h₁, h₂, _ => by rw [ends] at h₂; omega
  | f :: fs, o, vs, h, i, h₁, h₂, hh => by
    rw [CVal.AllOf] at h
    obtain ⟨u, us, rfl, hu, hall⟩ := h
    rw [ends] at h₂
    rw [holdsAny, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hh
    have hlen := encode_length hw f hu
    have hup := le_up o (align_width hw f).pos
    rw [encodeAll, List.headD_cons, List.tail_cons]
    by_cases ha : i < up o (align w f)
    · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega)]
      exact zeros_get (by omega)
    rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
    by_cases hb : i < up o (align w f) + size w f
    · rw [List.getElem?_append_left (by omega),
        show i - o - (up o (align w f) - o) = i - up o (align w f) by omega]
      exact encode_padding hw f hu (by omega)
        (hh.1.resolve_left fun h => ha (Nat.lt_of_not_le (of_decide_eq_false h)))
    · rw [List.getElem?_append_right (by omega),
        show i - o - (up o (align w f) - o) - (encode w f u).length =
          i - (up o (align w f) + size w f) by omega]
      exact encodeAll_padding hw fs hall (by omega) h₂ hh.2

end

/-! ## Examples -/

/-- `{ a: 1u8, b: 258u16, c: true }`: a byte of 0 before `b`, and one after `c`. -/
example : encode 8 (.record [.one .u8, .one .u16, .one .bool])
    (.parts [.bits 1, .bits 258, .flag true]) = [1, 0, 2, 1, 1, 0] := by decide

/-- A byte that isn't 0 or 1 is read as `true` (c.element-types). -/
example : (decode 8 (.one .bool) [7]).isTrue = true := by decide

end Builds

end Stilt
