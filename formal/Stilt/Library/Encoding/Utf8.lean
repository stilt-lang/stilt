import Stilt.Library.Base

/-!
# UTF-8, with the place where it goes wrong

`from_utf8` reads one sequence after another, by the first bytes and the ranges of the Unicode
Standard's table (std.utf8-errors). `encode` is UTF-8 itself, the bytes of a scalar value.
`sequence` accepts a sequence exactly when it is one of `encode`'s, says `Truncated` exactly
when the bytes that are left could begin one, and `Invalid` otherwise.
-/

namespace Stilt.Library.Encoding

/-- `Utf8Error`. -/
inductive Utf8Error where
  | invalid (offset : Nat)
  | truncated (offset : Nat)
  deriving DecidableEq, Repr

/-- The `if` of `sequence`: the length of the sequence that `first` starts, and the range of its
second byte. -/
def startOf (first i : Nat) : Except Utf8Error (Nat × Nat × Nat) :=
  if first ≥ 194 ∧ first ≤ 223 then .ok (2, 128, 191)
  else if first = 224 then .ok (3, 160, 191)
  else if first = 237 then .ok (3, 128, 159)
  else if first ≥ 225 ∧ first ≤ 239 then .ok (3, 128, 191)
  else if first = 240 then .ok (4, 144, 191)
  else if first = 244 then .ok (4, 128, 143)
  else if first ≥ 241 ∧ first ≤ 243 then .ok (4, 128, 191)
  else .error (.invalid i)

/-- `sequence(bytes, i)`: the length of the sequence that starts at offset `i`. -/
def sequence (bytes : List Nat) (i : Nat) : Except Utf8Error Nat := do
  let first := bytes[i]?.getD 0
  if first < 128 then return 1
  let (n, low, high) ← startOf first i
  for k in List.range' 1 (n - 1) do
    let some next := bytes[i + k]? | throw (.truncated i)
    let (lo, hi) := if k = 1 then (low, high) else (128, 191)
    if next < lo ∨ next > hi then throw (.invalid i)
  return n

/-- `encoding.from_utf8(bytes)`: where it raises. The text that it gives otherwise is
`str.from_utf8_lossy(bytes)`. -/
def fromUtf8 (bytes : List Nat) : Except Utf8Error Unit := do
  let mut i := 0
  for _ in List.range bytes.length do
    if i ≥ bytes.length then break
    i := i + (← sequence bytes i)

/-- A Unicode scalar value. -/
def Scalar (c : Nat) : Prop := c < 0xD800 ∨ 0xE000 ≤ c ∧ c < 0x110000

instance (c : Nat) : Decidable (Scalar c) := by unfold Scalar; infer_instance

/-- The UTF-8 of a scalar value. -/
def encode (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

/-- `encode` is the UTF-8 that a Lean string holds. -/
theorem encode_char (c : Char) : (String.utf8EncodeChar c).map UInt8.toNat = encode c.toNat := by
  have hv := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hv
  have hc : c.toNat = c.val.toNat := rfl
  have ofNat : ∀ n : Nat, n < 256 → (UInt8.ofNat n).toNat = n := fun n hn => by
    rw [UInt8.toNat_ofNat']; omega
  unfold String.utf8EncodeChar encode
  simp only [hc]
  generalize c.val.toNat = v at *
  by_cases h1 : v < 0x80
  · rw [ite_eq_left (c := v ≤ 0x7f) (by omega), ite_eq_left h1]
    simp only [List.map_cons, List.map_nil, ofNat v (by omega)]
  · rw [ite_eq_right (c := v ≤ 0x7f) (by omega), ite_eq_right h1]
    by_cases h2 : v < 0x800
    · rw [ite_eq_left (c := v ≤ 0x7ff) (by omega), ite_eq_left h2]
      simp only [List.map_cons, List.map_nil]
      rw [ofNat _ (by omega), ofNat _ (by omega)]
      simp only [List.cons.injEq, and_true]; omega
    · rw [ite_eq_right (c := v ≤ 0x7ff) (by omega), ite_eq_right h2]
      by_cases h3 : v < 0x10000
      · rw [ite_eq_left (c := v ≤ 0xffff) (by omega), ite_eq_left h3]
        simp only [List.map_cons, List.map_nil]
        rw [ofNat _ (by omega), ofNat _ (by omega), ofNat _ (by omega)]
        simp only [List.cons.injEq, and_true]; omega
      · rw [ite_eq_right (c := v ≤ 0xffff) (by omega), ite_eq_right h3]
        simp only [List.map_cons, List.map_nil]
        rw [ofNat _ (by omega), ofNat _ (by omega), ofNat _ (by omega), ofNat _ (by omega)]
        simp only [List.cons.injEq, and_true]; omega

/-! ## The table -/

/-- A row of the table: a first byte, the length of its sequence and the range of its second
byte. Every later byte is from 128 to 191. -/
def Row (first n low high : Nat) : Prop :=
  194 ≤ first ∧ first ≤ 223 ∧ n = 2 ∧ low = 128 ∧ high = 191 ∨
  first = 224 ∧ n = 3 ∧ low = 160 ∧ high = 191 ∨
  first = 237 ∧ n = 3 ∧ low = 128 ∧ high = 159 ∨
  225 ≤ first ∧ first ≤ 239 ∧ first ≠ 237 ∧ n = 3 ∧ low = 128 ∧ high = 191 ∨
  first = 240 ∧ n = 4 ∧ low = 144 ∧ high = 191 ∨
  first = 244 ∧ n = 4 ∧ low = 128 ∧ high = 143 ∨
  241 ≤ first ∧ first ≤ 243 ∧ n = 4 ∧ low = 128 ∧ high = 191

/-- The bytes after the first, each in its range. -/
def Tail (low high : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => low ≤ x ∧ x ≤ high ∧ Tail 128 191 xs

/-- A sequence of the table is the UTF-8 of a scalar value. -/
theorem encode_of_row {first n low high : Nat} {tail : List Nat} (h : Row first n low high)
    (hl : tail.length = n - 1) (ht : Tail low high tail) :
    ∃ c, Scalar c ∧ encode c = first :: tail := by
  have two : n = 2 ∨ n = 3 ∨ n = 4 := by unfold Row at h; omega
  rcases two with rfl | rfl | rfl
  · match tail, hl, ht with
    | [x], _, ⟨h1, h2, _⟩ =>
      unfold Row at h
      refine ⟨(first - 192) * 64 + (x - 128), by unfold Scalar; omega, ?_⟩
      unfold encode
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.cons.injEq, and_true]; omega
  · match tail, hl, ht with
    | [x, y], _, ⟨h1, h2, h3, h4, _⟩ =>
      unfold Row at h
      refine ⟨(first - 224) * 4096 + (x - 128) * 64 + (y - 128), by unfold Scalar; omega, ?_⟩
      unfold encode
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.cons.injEq, and_true]; omega
  · match tail, hl, ht with
    | [x, y, z], _, ⟨h1, h2, h3, h4, h5, h6, _⟩ =>
      unfold Row at h
      refine ⟨(first - 240) * 262144 + (x - 128) * 4096 + (y - 128) * 64 + (z - 128),
        by unfold Scalar; omega, ?_⟩
      unfold encode
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [List.cons.injEq, and_true]; omega

/-- The UTF-8 of a scalar value from 128 up is a sequence of the table. -/
theorem row_of_encode {c : Nat} (h : Scalar c) (hc : 128 ≤ c) :
    ∃ first n low high tail, Row first n low high ∧ tail.length = n - 1 ∧
      Tail low high tail ∧ encode c = first :: tail := by
  unfold Scalar at h
  unfold encode
  rw [ite_eq_right (by omega)]
  split
  · refine ⟨_, 2, 128, 191, _, ?_, ?_, ?_, rfl⟩
    · unfold Row; omega
    · rfl
    · simp only [Tail, and_true]; omega
  · split
    · refine ⟨_, 3, if c / 4096 = 0 then 160 else 128, if c / 4096 = 13 then 159 else 191, _, ?_,
        ?_, ?_, rfl⟩
      · unfold Row; split <;> split <;> omega
      · rfl
      · simp only [Tail, and_true]; split <;> split <;> omega
    · refine ⟨_, 4, if c / 262144 = 0 then 144 else 128, if c / 262144 = 4 then 143 else 191, _, ?_,
        ?_, ?_, rfl⟩
      · unfold Row; split <;> split <;> omega
      · rfl
      · simp only [Tail, and_true]; split <;> split <;> omega

/-! ## One sequence -/

/-- The turns of `sequence`'s loop, on the bytes after the first. -/
def follow (i : Nat) : Nat → Nat → Nat → List Nat → Except Utf8Error Unit
  | _, _, 0, _ => .ok ()
  | _, _, _ + 1, [] => .error (.truncated i)
  | low, high, k + 1, x :: xs =>
    if x < low ∨ x > high then .error (.invalid i) else follow i 128 191 k xs

theorem follow_loop {bytes : List Nat} {i low high : Nat}
    {b : Nat → PUnit → Except Utf8Error (ForInStep PUnit)}
    (h : ∀ k, b k ⟨⟩ = match bytes[i + k]? with
      | none => .error (.truncated i)
      | some next =>
        if next < (if k = 1 then low else 128) ∨ next > (if k = 1 then high else 191) then
          .error (.invalid i)
        else .ok (.yield ⟨⟩)) (n k : Nat) (hk : 1 ≤ k) :
    forIn (List.range' k n) ⟨⟩ b =
      (follow i (if k = 1 then low else 128) (if k = 1 then high else 191) n (bytes.drop (i + k))).map
        fun _ => ⟨⟩ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, h]
    cases hd : bytes.drop (i + k) with
    | nil =>
      have : bytes[i + k]? = none := by
        rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.1 hd
      rw [this]; rfl
    | cons x xs =>
      have hx : bytes[i + k]? = some x := by
        have := List.getElem?_drop (xs := bytes) (i := i + k) (j := 0)
        rw [hd] at this; simpa using this.symm
      have ht : bytes.drop (i + (k + 1)) = xs := by
        rw [← Nat.add_assoc, ← List.tail_drop, hd]; rfl
      rw [hx]
      simp only [follow]
      have := ih (k + 1) (by omega)
      rw [ht, ite_eq_right (show k + 1 ≠ 1 by omega), ite_eq_right (show k + 1 ≠ 1 by omega)] at this
      generalize (if k = 1 then low else 128) = lo
      generalize (if k = 1 then high else 191) = hi
      by_cases hc : x < lo ∨ x > hi
      · rw [ite_eq_left hc, ite_eq_left hc]; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]; exact this

theorem sequence_row {bytes rest : List Nat} {i first n low high : Nat}
    (hb : bytes.drop i = first :: rest) (h : Row first n low high) :
    sequence bytes i = (follow i low high (n - 1) rest).map fun _ => n := by
  have h0 : bytes[i]? = some first := by
    have := List.getElem?_drop (xs := bytes) (i := i) (j := 0)
    rw [hb] at this; simpa using this.symm
  have h1 : bytes.drop (i + 1) = rest := by rw [← List.tail_drop, hb]; rfl
  have big : ¬ first < 128 := by unfold Row at h; omega
  have row : startOf first i = .ok (n, low, high) := by
    unfold startOf
    rcases h with ⟨h1, h2, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨h1, h2, h3, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨h1, h2, rfl, rfl, rfl⟩
    · rw [ite_eq_left ⟨h1, h2⟩]
    · rfl
    · rfl
    · by_cases e : first = 224
      · unfold Row at *; omega
      · rw [ite_eq_right (by omega), ite_eq_right e, ite_eq_right h3, ite_eq_left ⟨h1, h2⟩]
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨h1, h2⟩]
  let body : Nat → PUnit → Except Utf8Error (ForInStep PUnit) := fun k _ => match bytes[i + k]? with
    | none => .error (.truncated i)
    | some next =>
      if next < (if k = 1 then low else 128) ∨ next > (if k = 1 then high else 191) then
        .error (.invalid i)
      else .ok (.yield ⟨⟩)
  have run : sequence bytes i =
      (forIn (List.range' 1 (n - 1)) PUnit.unit body >>= fun _ => Except.ok n) := by
    simp only [sequence, h0, Option.getD_some, big, ↓reduceIte, row]
    show (forIn (List.range' 1 (n - 1)) PUnit.unit _ >>= fun _ => Except.ok n) = _
    congr 1; congr 1; funext k s
    simp only [body]
    cases bytes[i + k]? with
    | none => rfl
    | some next => by_cases hk : k = 1 <;> simp only [hk, ↓reduceIte] <;> split <;> rfl
  rw [run, follow_loop (low := low) (high := high) (i := i) (bytes := bytes) (fun _ => rfl)
    (n - 1) 1 (Nat.le_refl 1), h1]
  simp only [↓reduceIte]
  cases follow i low high (n - 1) rest <;> rfl

theorem follow_ok {i low high n : Nat} {rest : List Nat} :
    follow i low high n rest = .ok () ↔ n ≤ rest.length ∧ Tail low high (rest.take n) := by
  fun_induction follow i low high n rest with
  | case1 => simp [Tail]
  | case2 => simp
  | case3 low high k x xs h => simp [Tail]; omega
  | case4 low high k x xs h ih =>
    rw [ih]; simp [Tail, show low ≤ x by omega, show x ≤ high by omega]

theorem follow_truncated {i j low high n : Nat} {rest : List Nat} :
    follow i low high n rest = .error (.truncated j) ↔ j = i ∧ rest.length < n ∧ Tail low high rest := by
  fun_induction follow i low high n rest with
  | case1 => simp
  | case2 => simp [Tail, eq_comm]
  | case3 low high k x xs h => simp [Tail]; omega
  | case4 low high k x xs h ih =>
    rw [ih]; simp [Tail, show low ≤ x by omega, show x ≤ high by omega]

theorem follow_invalid {i j low high n : Nat} {rest : List Nat}
    (h : follow i low high n rest = .error (.invalid j)) : j = i := by
  fun_induction follow i low high n rest with
  | case1 => cases h
  | case2 => cases h
  | case3 => cases h; rfl
  | case4 low high k x xs _ ih => exact ih h

/-- What begins a tail is completed to a whole one. -/
theorem tail_extend {low high n : Nat} (hr : low ≤ high) {rest : List Nat} (h : Tail low high rest)
    (hl : rest.length < n) :
    ∃ more, more ≠ [] ∧ (rest ++ more).length = n ∧ Tail low high (rest ++ more) := by
  induction rest generalizing low high n with
  | nil =>
    refine ⟨low :: List.replicate (n - 1) 128, by simp, by simp at hl ⊢; omega, ?_⟩
    have : ∀ k, Tail 128 191 (List.replicate k 128) := by
      intro k
      induction k with
      | zero => trivial
      | succ k ih => exact ⟨by omega, by omega, ih⟩
    exact ⟨Nat.le_refl _, hr, this _⟩
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨more, h4, h5, h6⟩ := ih (n := n - 1) (by omega) h3 (by simp at hl; omega)
    exact ⟨more, h4, by simp at hl h5 ⊢; omega, h1, h2, h6⟩

theorem tail_prefix {low high : Nat} {a b : List Nat} (h : Tail low high (a ++ b)) :
    Tail low high a := by
  induction a generalizing low high with
  | nil => trivial
  | cons x a ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem row_unique {first n low high n' low' high' : Nat} (h : Row first n low high)
    (h' : Row first n' low' high') : n = n' ∧ low = low' ∧ high = high' := by
  unfold Row at h h'; omega

/-- A first byte that no row and no ASCII character has. -/
theorem sequence_other {bytes rest : List Nat} {i first : Nat} (hb : bytes.drop i = first :: rest)
    (h : 128 ≤ first) (hn : ∀ n low high, ¬ Row first n low high) :
    sequence bytes i = .error (.invalid i) := by
  have h0 : bytes[i]? = some first := by
    have := List.getElem?_drop (xs := bytes) (i := i) (j := 0)
    rw [hb] at this; simpa using this.symm
  have hf : first < 194 ∨ 244 < first := by
    rcases Nat.lt_or_ge first 194 with h1 | h1
    · exact .inl h1
    · rcases Nat.lt_or_ge 244 first with h2 | h2
      · exact .inr h2
      · exfalso
        by_cases a : first ≤ 223
        · exact hn 2 128 191 (.inl ⟨h1, a, rfl, rfl, rfl⟩)
        · by_cases b : first = 224
          · exact hn 3 160 191 (.inr (.inl ⟨b, rfl, rfl, rfl⟩))
          · by_cases c : first = 237
            · exact hn 3 128 159 (.inr (.inr (.inl ⟨c, rfl, rfl, rfl⟩)))
            · by_cases d : first ≤ 239
              · exact hn 3 128 191 (.inr (.inr (.inr (.inl ⟨by omega, d, c, rfl, rfl, rfl⟩))))
              · by_cases e : first = 240
                · exact hn 4 144 191 (.inr (.inr (.inr (.inr (.inl ⟨e, rfl, rfl, rfl⟩)))))
                · by_cases f : first = 244
                  · exact hn 4 128 143 (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, rfl, rfl, rfl⟩))))))
                  · exact hn 4 128 191 (.inr (.inr (.inr (.inr (.inr (.inr
                      ⟨by omega, by omega, rfl, rfl, rfl⟩))))))
  have big : ¬ first < 128 := by omega
  have row : startOf first i = .error (.invalid i) := by
    unfold startOf
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  simp only [sequence, h0, Option.getD_some, big, ↓reduceIte, row]; rfl

theorem sequence_ascii {bytes rest : List Nat} {i first : Nat} (hb : bytes.drop i = first :: rest)
    (h : first < 128) : sequence bytes i = .ok 1 := by
  have h0 : bytes[i]? = some first := by
    have := List.getElem?_drop (xs := bytes) (i := i) (j := 0)
    rw [hb] at this; simpa using this.symm
  simp only [sequence, h0, Option.getD_some, h, ↓reduceIte]; rfl

end Stilt.Library.Encoding
