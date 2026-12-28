import Stilt.Coverage.FloatForm
import Stilt.Coverage.Shortest

/-!
# A float's text reads back as the float

`notation_form` proves that what numbers.float-notation writes for `0.d × 10^k`, in fixed notation
and in scientific, is of the grammar of numbers.parsing and stands for exactly that number.
`text_reads_back` puts it together with the digits: the text of a finite float that isn't zero
parses as a decimal whose nearest float is the one printed (numbers.printing-floats).
-/

namespace Stilt.Coverage

theorem digitsOf_append : ∀ xs ys : List Char, digitsOf (xs ++ ys) = digitsOf xs * 10 ^ ys.length + digitsOf ys
  | [], ys => by simp [digitsOf]
  | c :: xs, ys => by
    simp only [List.cons_append, digitsOf, digitsOf_append xs ys, List.length_append, Nat.pow_add, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.add_assoc]

theorem digitsOf_zeros (n : Nat) : digitsOf (List.replicate n '0') = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, digitsOf, ih]

/-- The digits of a number without its last zeros, and how many it has. -/
theorem strip_zeros (cs : List Char) : ∃ z, cs = (cs.reverse.dropWhile (· = '0')).reverse ++ List.replicate z '0' := by
  have key : ∀ l : List Char, ∃ z, l = List.replicate z '0' ++ l.dropWhile (· = '0') := by
    intro l
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons c l ih =>
      obtain ⟨z, hz⟩ := ih
      by_cases hc : c = '0'
      · subst hc
        refine ⟨z + 1, ?_⟩
        rw [List.replicate_succ, List.dropWhile_cons_of_pos (by decide), List.cons_append, ← hz]
      · exact ⟨0, by rw [List.dropWhile_cons_of_neg (by simpa using hc)]; rfl⟩
  obtain ⟨z, hz⟩ := key cs.reverse
  refine ⟨z, ?_⟩
  have := congrArg List.reverse hz
  rwa [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this

/-- The value of a number's digits, `n` of them, with its last zeros written or not. -/
theorem dec_shift (c z : Nat) (p : Int) : dec (c * 10 ^ z) p = dec c (p + z) := by
  rw [dec, dec, Rat.natCast_mul, Rat.natCast_pow, show ((10 : Nat) : Rat) = 10 from rfl, Rat.zpow_add (by decide),
    Rat.zpow_natCast]
  grind

theorem digits_of_int (x : Int) : ∃ exp, (toString x).toList = exp ∧ Exponent ('e' :: exp) x := by
  obtain ⟨h0, hd, hv⟩ := digits_repr x.natAbs
  refine ⟨_, rfl, ?_⟩
  rw [shown_int]
  by_cases hn : x < 0
  · have he : x = -(digitsOf x.natAbs.repr.toList : Int) := by rw [hv]; omega
    simp only [hn, ↓reduceIte, List.cons_append, List.nil_append]
    conv => rhs; rw [he]
    exact .minus (.inl rfl) ⟨h0, hd⟩
  · have he : x = (digitsOf x.natAbs.repr.toList : Int) := by rw [hv]; omega
    simp only [hn, ↓reduceIte, List.nil_append]
    conv => rhs; rw [he]
    exact .bare (.inl rfl) ⟨h0, hd⟩

theorem zeros_digits (n : Nat) : ∀ c ∈ List.replicate n '0', c.isDigit = true := fun c hc => by
  rw [List.eq_of_mem_replicate hc]; decide

/-- **What is written for `0.d × 10^k` is of the grammar, and stands for that number**
(numbers.float-notation, numbers.parsing), where `d` has `n` digits. -/
theorem notation_form {d n : Nat} (k : Int) (neg : Bool) (hd : 0 < d) (hn : d.repr.toList.length = n) :
    ∃ c q, FloatForm ((if neg then ['-'] else []) ++ (floatNotation d k).toList) neg c q ∧
      dec c q = dec d (k - n) := by
  obtain ⟨h0, hdig, hv⟩ := digits_repr d
  obtain ⟨z, hz⟩ := strip_zeros d.repr.toList
  unfold floatNotation
  simp only [String.toList_ofList]
  rw [show (toString d) = d.repr from rfl]
  generalize (d.repr.toList.reverse.dropWhile (· = '0')).reverse = ds at *
  have hlen : ds.length + z = n := by rw [← hn, hz]; simp
  have hval : digitsOf ds * 10 ^ z = d := by
    rw [hz, digitsOf_append, digitsOf_zeros] at hv; simpa using hv
  have hds : Digits ds := by
    constructor
    · rintro rfl; simp [digitsOf] at hval; omega
    · intro c hc; exact hdig c (by rw [hz]; exact List.mem_append_left _ hc)
  have hpos : 0 < ds.length := List.length_pos_iff.2 hds.1
  have value : ∀ q : Int, q = k - ds.length → dec (digitsOf ds) q = dec d (k - n) := by
    rintro q rfl
    rw [← hval, dec_shift]
    congr 1
    omega
  by_cases hfix : -4 < k ∧ k ≤ 16
  · by_cases hk : k ≤ 0
    · simp only [hfix, hk, and_self, ↓reduceIte]
      -- `0.`, zeros, then the digits.
      refine ⟨digitsOf (['0'] ++ (List.replicate (-k).toNat '0' ++ ds)), 0 - (List.replicate (-k).toNat '0' ++ ds).length, ?_, ?_⟩
      · have := FloatForm.mk (neg := neg) (whole := ['0']) (exp := []) ⟨by simp, by decide⟩
          (.digits (ds := List.replicate (-k).toNat '0' ++ ds) ⟨by simp [hds.1], fun c hc =>
            (List.mem_append.1 hc).elim (zeros_digits _ c) (hds.2 c)⟩) .none
        simpa using this
      · rw [digitsOf_append, digitsOf_append, digitsOf_zeros]
        simp only [digitsOf, Nat.zero_mul, Nat.zero_add, List.length_append, List.length_replicate]
        rw [show ('0'.toNat - '0'.toNat) * 10 ^ ([] : List Char).length + 0 = 0 from rfl, Nat.zero_mul, Nat.zero_add]
        exact value _ (by omega)
    · by_cases hle : ds.length ≤ k.toNat
      · simp only [hfix, hk, hle, and_self, ↓reduceIte]
        -- The digits, zeros up to the point, then `.0`.
        refine ⟨digitsOf (ds ++ List.replicate (k.toNat - ds.length) '0' ++ ['0']), 0 - ((1 : Nat) : Int), ?_, ?_⟩
        · have := FloatForm.mk (neg := neg) (whole := ds ++ List.replicate (k.toNat - ds.length) '0') (exp := [])
            ⟨by simp [hds.1], fun c hc => (List.mem_append.1 hc).elim (hds.2 c) (zeros_digits _ c)⟩
            (.digits (ds := ['0']) ⟨by simp, by decide⟩) .none
          simpa using this
        · rw [digitsOf_append, digitsOf_append, digitsOf_zeros, Nat.add_zero, List.length_replicate]
          rw [show digitsOf ['0'] = 0 from rfl, Nat.add_zero, dec_shift, dec_shift]
          exact value _ (by simp; omega)
      · simp only [hfix, hk, hle, and_self, ↓reduceIte]
        -- The digits with the point among them.
        have hsplit := List.take_append_drop k.toNat ds
        refine ⟨digitsOf (ds.take k.toNat ++ ds.drop k.toNat), 0 - (ds.drop k.toNat).length, ?_, ?_⟩
        · have := FloatForm.mk (neg := neg) (whole := ds.take k.toNat) (exp := [])
            ⟨by rw [Ne, List.take_eq_nil_iff]; simp only [hds.1, or_false]; omega,
              fun c hc => hds.2 c (List.mem_of_mem_take hc)⟩
            (.digits (ds := ds.drop k.toNat) ⟨by rw [Ne, List.drop_eq_nil_iff]; omega,
              fun c hc => hds.2 c (List.mem_of_mem_drop hc)⟩) .none
          simpa using this
        · rw [hsplit]
          exact value _ (by rw [List.length_drop]; omega)
  · simp only [hfix, ↓reduceIte]
    -- Scientific notation.
    obtain ⟨a, r, rfl⟩ : ∃ a r, ds = a :: r := by
      cases ds with
      | nil => exact absurd rfl hds.1
      | cons a r => exact ⟨a, r, rfl⟩
    obtain ⟨exp, hexp, he⟩ := digits_of_int (k - 1)
    have hone : Digits [a] := ⟨by simp, fun c hc => hds.2 c (by simp_all)⟩
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, hexp]
    refine ⟨digitsOf (a :: r), (k - 1) - r.length, ?_, value _ (by simp; omega)⟩
    cases r with
    | nil => simpa using FloatForm.mk (neg := neg) hone .none he
    | cons b r =>
      have := FloatForm.mk (neg := neg) hone
        (.digits (ds := b :: r) ⟨by simp, fun c hc => hds.2 c (List.mem_cons_of_mem _ hc)⟩) he
      simpa using this

end Stilt.Coverage
