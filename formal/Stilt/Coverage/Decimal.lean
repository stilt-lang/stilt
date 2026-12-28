import Stilt.Ops

/-!
# Integers as decimal text

`str.to_T()` reads the strings of the form `-?[0-9]+`, the `-` for a signed type only, whose value
the type holds, and no others (numbers.parsing). An integer prints in decimal, with a leading `-`
when it is negative (numbers.printing-integers), and what it prints reads back as itself.
-/

namespace Stilt.Coverage

variable {k : IntTy}

/-- The value of a string of decimal digits, the first the most significant. -/
def digitsOf : List Char → Nat
  | [] => 0
  | c :: cs => (c.toNat - '0'.toNat) * 10 ^ cs.length + digitsOf cs

theorem foldl_digits : ∀ (cs : List Char) (n : Nat),
    cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) n = n * 10 ^ cs.length + digitsOf cs
  | [], n => by simp [digitsOf]
  | c :: cs, n => by
    rw [List.foldl_cons, foldl_digits cs, digitsOf, List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.add_assoc]
    congr 1
    rw [Nat.mul_comm 10 n, Nat.mul_assoc, Nat.mul_comm 10]

/-- **The strings that parse as an integer of a type** (numbers.parsing): one or more decimal
digits, with a `-` before them only for a signed type, whose value the type holds. -/
inductive Numeral (k : IntTy) : List Char → Int → Prop
  | digits {cs : List Char} : cs ≠ [] → (∀ c ∈ cs, c.isDigit = true) → k.Contains (digitsOf cs) →
      Numeral k cs (digitsOf cs)
  | negative {cs : List Char} : k.signed = true → cs ≠ [] → (∀ c ∈ cs, c.isDigit = true) →
      k.Contains (-(digitsOf cs : Int)) → Numeral k ('-' :: cs) (-(digitsOf cs : Int))

/-- **`s.to_T()` is `Some` of what `s` reads as, and `None` when it reads as nothing**
(numbers.parsing). -/
theorem parse_iff (s : String) (n : Int) : k.parse s = some n ↔ Numeral k s.toList n := by
  have value : ∀ cs : List Char, cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0 = digitsOf cs :=
    fun cs => by rw [foldl_digits]; simp
  have ok : ∀ cs : List Char, (cs.isEmpty || !cs.all Char.isDigit) = false ↔
      cs ≠ [] ∧ ∀ c ∈ cs, c.isDigit = true := by
    intro cs; cases cs <;> simp
  unfold IntTy.parse
  generalize s.toList = cs
  simp only [value]
  split
  · rename_i cs
    constructor
    · intro h
      cases hs : k.signed
      · simp [hs] at h
      · simp only [hs, ↓reduceIte] at h
        cases hd : (cs.isEmpty || !cs.all Char.isDigit)
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.map_eq_map, Option.map_some,
            Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at h
          obtain ⟨rfl, hc⟩ := h
          exact .negative hs ((ok cs).1 hd).1 ((ok cs).1 hd).2 hc
        · simp [hd] at h
    · intro h
      cases h with
      | digits _ h _ => exact absurd (h '-' List.mem_cons_self) (by decide)
      | negative hs h0 hd hc => simp [hs, (ok cs).2 ⟨h0, hd⟩, hc]
  · rename_i hm
    constructor
    · intro h
      cases hd : (cs.isEmpty || !cs.all Char.isDigit)
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.map_eq_map, Option.map_some,
          Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at h
        obtain ⟨rfl, hc⟩ := h
        exact .digits ((ok cs).1 hd).1 ((ok cs).1 hd).2 hc
      · simp [hd] at h
    · intro h
      cases h with
      | digits h0 hd hc => simp [(ok cs).2 ⟨h0, hd⟩, hc]
      | negative => exact absurd rfl (hm _)

/-- A string reads as one integer. -/
theorem Numeral.unique {cs : List Char} {m n : Int} (h : Numeral k cs m) (h' : Numeral k cs n) : m = n := by
  have := (parse_iff (String.ofList cs) m).2 (by simpa using h)
  have := (parse_iff (String.ofList cs) n).2 (by simpa using h')
  simp_all

/-- What a natural number prints as: decimal digits, whose value is the number. -/
theorem digits_repr (n : Nat) : n.repr.toList ≠ [] ∧ (∀ c ∈ n.repr.toList, c.isDigit = true) ∧
    digitsOf n.repr.toList = n := by
  rw [Nat.toList_repr]
  refine ⟨Nat.toDigits_ne_nil, fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc, ?_⟩
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by decide) (by decide)
  rw [Nat.ofDigitChars, foldl_digits] at this
  simpa using this

/-- **An integer prints as its magnitude in decimal, after a `-` when it is negative**
(numbers.printing-integers). -/
theorem shown_int (n : Int) : (toString n).toList = (if n < 0 then ['-'] else []) ++ n.natAbs.repr.toList := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    show ("-" ++ (n + 1).repr).toList = _
    rw [String.toList_append, ite_eq_left (Int.negSucc_lt_zero n)]
    rfl

/-- No number but zero prints with a zero first. -/
theorem shown_canonical (n : Nat) (h : n.repr.toList.head? = some '0') : n = 0 := by
  rw [Nat.toList_repr] at h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 10
    · have : ∀ n < 10, (Nat.toDigits 10 n).head? = some '0' → n = 0 := by decide
      exact this n hn h
    · rw [Nat.toDigits_of_base_le (by decide) (by omega), List.head?_append,
        List.head?_eq_some_head (Nat.toDigits_ne_nil (b := 10) (n := n / 10)), Option.some_or,
        ← List.head?_eq_some_head] at h
      have := ih (n / 10) (by omega) h
      omega

/-- **What an integer prints reads back as the integer**, at every type that holds it
(numbers.parsing, numbers.printing-integers). -/
theorem parse_shown {n : Int} (h : k.Contains n) : k.parse (toString n) = some n := by
  obtain ⟨h0, hd, hv⟩ := digits_repr n.natAbs
  rw [parse_iff, shown_int]
  by_cases hn : n < 0
  · have hs : k.signed = true := by
      cases hs : k.signed
      · have := h.1; simp only [IntTy.min, hs, Bool.false_eq_true, ↓reduceIte] at this; omega
      · rfl
    have he : n = -(digitsOf n.natAbs.repr.toList : Int) := by rw [hv]; omega
    simp only [hn, ↓reduceIte, List.cons_append, List.nil_append]
    conv => rhs; rw [he]
    exact .negative hs h0 hd (he ▸ h)
  · have he : n = (digitsOf n.natAbs.repr.toList : Int) := by rw [hv]; omega
    simp only [hn, ↓reduceIte, List.nil_append]
    conv => rhs; rw [he]
    exact .digits h0 hd (he ▸ h)

/-- Leading zeros and `-0` read; `+`, `_`, spaces, a radix prefix and an empty string don't. -/
example : IntTy.i8.parse "007" = some 7 ∧ IntTy.i8.parse "-0" = some 0 ∧ IntTy.i8.parse "-128" = some (-128) ∧
    IntTy.i8.parse "128" = none ∧ IntTy.u8.parse "-0" = none ∧ IntTy.i8.parse "+1" = none ∧
    IntTy.i8.parse "1_0" = none ∧ IntTy.i8.parse " 1" = none ∧ IntTy.i8.parse "0x1" = none ∧
    IntTy.i8.parse "" = none ∧ IntTy.i8.parse "-" = none ∧ IntTy.i8.parse "--1" = none := by
  decide

end Stilt.Coverage
