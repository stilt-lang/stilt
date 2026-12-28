import Stilt.Lexical.Numbers

/-!
# The scanner finds the longest number literal

`number` gives the longest number literal that a text begins with: what it takes is
one (`number_isNumber`), and no longer prefix of the text is (`number_max`).
-/

namespace Stilt.Lexical

theorem not_digit_underscore : Char.isDigit '_' = false := by decide

/-- No base has `_` among its digits. -/
theorem baseOf_underscore {p : Char} {d : Char → Bool} (h : baseOf p = some d) :
    d '_' = false := by
  unfold baseOf at h
  repeat' split at h
  all_goals first | (cases h; decide) | cases h

/-- Neither `.` nor a digit names a base, nor do `e` and `E`. -/
theorem baseOf_ne {p : Char} {d : Char → Bool} (h : baseOf p = some d) :
    p ≠ '.' ∧ p ≠ 'e' ∧ p ≠ 'E' ∧ p.isDigit = false ∧ p ≠ '_' := by
  unfold baseOf at h
  repeat' split at h
  all_goals first | (subst_vars; decide) | cases h

theorem Decimal.head_digit {w : Text} (h : Decimal w) : ∃ c v, w = c :: v ∧ c.isDigit := by
  rcases h with rfl | ⟨h, _⟩
  · exact ⟨_, _, rfl, by decide⟩
  · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
    exact ⟨c, v, rfl, h.head⟩

theorem Decimal.length_pos {w : Text} (h : Decimal w) : 0 < w.length := by
  obtain ⟨c, v, rfl, _⟩ := h.head_digit
  simp

/-- What follows a literal's integer part, if it is no digit and no `_`. -/
theorem decimal_append {w r : Text} (hw : Decimal w)
    (hr : startsWith (fun c => c.isDigit || c == '_') r = false) :
    decimal (w ++ r) = w.length := by
  rcases hw with rfl | ⟨hw, h0⟩
  · rfl
  · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hw.ne_nil
    have : c ≠ '0' := by simpa using h0
    have := digits_append not_digit_underscore hw hr
    simp only [List.cons_append] at this ⊢
    unfold decimal
    split
    · simp_all
    · exact this

theorem decimal_max {cs w : Text} (hw : Decimal w) (hp : w <+: cs) :
    w.length ≤ decimal cs := by
  obtain ⟨r, rfl⟩ := hp
  rcases hw with rfl | ⟨hw, h0⟩
  · exact Nat.le_refl _
  · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hw.ne_nil
    have : c ≠ '0' := by simpa using h0
    have := digits_max not_digit_underscore hw ⟨r, rfl⟩
    simp only [List.cons_append] at this ⊢
    unfold decimal
    split
    · simp_all
    · exact this

theorem decimal_take {cs : Text} (h : startsWith Char.isDigit cs) :
    Decimal (cs.take (decimal cs)) := by
  unfold decimal
  split
  · exact .inl rfl
  · rename_i h0
    cases cs with
    | nil => simp at h
    | cons c cs =>
      have hpos : 0 < digits Char.isDigit (c :: cs) :=
        digits_max (cs := c :: cs) not_digit_underscore (.one h) ⟨cs, rfl⟩
      refine .inr ⟨digits_take _ _ hpos, ?_⟩
      have hc : c ≠ '0' := fun e => h0 cs (by rw [e])
      cases hn : digits Char.isDigit (c :: cs) with
      | zero => omega
      | succ n => simpa using hc

theorem decimal_le (cs : Text) : decimal cs ≤ cs.length := by
  unfold decimal
  split
  · simp
  · exact digits_le _ _

theorem plain_append {w r : Text} (hw : ∀ c ∈ w, c.isDigit)
    (hr : startsWith Char.isDigit r = false) : plain (w ++ r) = w.length := by
  rw [plain, takeWhile_run hw hr]

theorem plain_max {cs w : Text} (hw : ∀ c ∈ w, c.isDigit) (hp : w <+: cs) :
    w.length ≤ plain cs := by
  obtain ⟨r, rfl⟩ := hp
  rw [plain, List.takeWhile_append_of_pos hw]
  simp

theorem plain_take {cs : Text} (h : 0 < plain cs) : Plain (cs.take (plain cs)) := by
  have : cs.take (plain cs) = cs.takeWhile Char.isDigit := by
    conv => lhs; rw [plain]; arg 2; rw [← List.takeWhile_append_dropWhile (p := Char.isDigit) (l := cs)]
    exact List.take_left
  rw [this]
  exact ⟨List.length_pos_iff.1 h, fun c hc => mem_takeWhile hc⟩

theorem plain_le (cs : Text) : plain cs ≤ cs.length := (List.takeWhile_sublist _).length_le

/-- The scanner finds a fraction exactly where one begins. -/
theorem fraction_take {cs : Text} (h : 0 < fraction cs) :
    ∃ f, Digits Char.isDigit f ∧ cs.take (fraction cs) = '.' :: f := by
  unfold fraction at h ⊢
  split at h
  · rename_i cs
    cases hn : digits Char.isDigit cs with
    | zero => simp [hn] at h
    | succ n =>
      have := digits_take Char.isDigit cs (by omega)
      rw [hn] at this
      exact ⟨_, this, by simp⟩
  · simp at h

theorem fraction_max {f r : Text} (hf : Digits Char.isDigit f) :
    f.length + 1 ≤ fraction ('.' :: (f ++ r)) := by
  have := digits_max not_digit_underscore hf (List.prefix_append f r)
  have := hf.length_pos
  unfold fraction
  split
  · rename_i heq
    cases heq
    split <;> omega
  · simp_all

theorem fraction_append {f r : Text} (hf : Digits Char.isDigit f)
    (hr : startsWith (fun c => c.isDigit || c == '_') r = false) :
    fraction ('.' :: (f ++ r)) = f.length + 1 := by
  have h := digits_append not_digit_underscore hf hr
  have := hf.length_pos
  unfold fraction
  split
  · rename_i heq
    cases heq
    rw [h]
    split <;> omega
  · simp_all

theorem fraction_le (cs : Text) : fraction cs ≤ cs.length := by
  unfold fraction
  split
  · have := digits_le Char.isDigit ‹_›
    split
    · omega
    · simp only [List.length_cons]
      omega
  · omega

theorem exponent_take {cs : Text} (h : 0 < exponent cs) :
    Exponent (cs.take (exponent cs)) := by
  unfold exponent at h ⊢
  split at h
  · rename_i m s cs
    by_cases hm : m = 'e' ∨ m = 'E'
    · simp only [hm, ite_true] at h ⊢
      by_cases hs : s = '+' ∨ s = '-'
      · simp only [hs, ite_true] at h ⊢
        cases hn : plain cs with
        | zero => simp [hn] at h
        | succ n =>
          have := plain_take (cs := cs) (by omega)
          rw [hn] at this
          simpa using Exponent.signed hm hs this
      · simp only [hs, ite_false] at h ⊢
        cases hn : plain (s :: cs) with
        | zero => simp [hn] at h
        | succ n =>
          have := plain_take (cs := s :: cs) (by omega)
          rw [hn] at this
          simpa using Exponent.plain hm this
    · simp [hm] at h
  · simp at h

theorem exponent_max {e cs : Text} (he : Exponent e) (hp : e <+: cs) :
    e.length ≤ exponent cs := by
  obtain ⟨r, rfl⟩ := hp
  cases he with
  | @plain m w hm hw =>
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hw.1
    have hc : c.isDigit := hw.2 c (by simp)
    have hs : ¬ (c = '+' ∨ c = '-') := by rintro (rfl | rfl) <;> simp at hc
    have := plain_max hw.2 (List.prefix_append (c :: v) r)
    simp only [List.cons_append, exponent, hm, ite_true, hs, ite_false,
      List.length_cons] at this ⊢
    split <;> omega
  | @signed m s w hm hs hw =>
    have := plain_max hw.2 (List.prefix_append w r)
    have := List.length_pos_iff.2 hw.1
    simp only [List.cons_append, exponent, hm, ite_true, hs, List.length_cons] at this ⊢
    split <;> omega

theorem exponent_le (cs : Text) : exponent cs ≤ cs.length := by
  unfold exponent
  split
  · rename_i m s cs
    have h₁ := plain_le cs
    have h₂ := plain_le (s :: cs)
    simp only [List.length_cons] at h₂ ⊢
    repeat' split
    all_goals omega
  · omega

/-- An exponent begins with a letter, so it continues no run of digits. -/
theorem Exponent.head {e : Text} (h : Exponent e) (r : Text) :
    ∃ m v, e ++ r = m :: v ∧ (m = 'e' ∨ m = 'E') := by
  cases h with
  | plain hm _ => exact ⟨_, _, rfl, hm⟩
  | signed hm _ _ => exact ⟨_, _, rfl, hm⟩

theorem startsWith_exponent {e r : Text} (h : Exponent e) :
    startsWith (fun c => c.isDigit || c == '_') (e ++ r) = false := by
  obtain ⟨m, v, hv, hm⟩ := h.head r
  rw [hv]
  rcases hm with rfl | rfl <;> rfl

theorem fraction_exponent {e r : Text} (h : Exponent e) : fraction (e ++ r) = 0 := by
  obtain ⟨m, v, hv, hm⟩ := h.head r
  rw [hv]
  rcases hm with rfl | rfl <;> rfl

theorem take_add_take (cs : Text) (m n : Nat) :
    cs.take (m + n) = cs.take m ++ (cs.drop m).take n := by
  rw [List.take_add]

/-- What the scanner takes is a literal of the kind it gives, when it takes a digit after a
base's prefix. -/
theorem number_isNumber {cs : Text} (h : startsWith Char.isDigit cs)
    (hb : ¬ ((basePrefix cs).isSome ∧ (number cs).2 = 2)) :
    IsNumber (number cs).1 (cs.take (number cs).2) := by
  unfold number at hb ⊢
  split at hb
  · rename_i d hd
    have : 0 < digits d (cs.drop 2) := by
      simp only [hd, Option.isSome_some, true_and] at hb
      omega
    unfold basePrefix at hd
    split at hd
    · rename_i p cs
      exact .based hd (digits_take d cs this)
    · cases hd
  · have hi := decimal_take h
    simp only
    rw [take_add_take, take_add_take]
    by_cases hf : 0 < fraction (cs.drop (decimal cs))
    · obtain ⟨f, hf', hft⟩ := fraction_take hf
      rw [hft, ite_eq_right (by omega)]
      by_cases he : 0 < exponent (cs.drop (decimal cs + fraction (cs.drop (decimal cs))))
      · simpa using IsNumber.both hi hf' (exponent_take he)
      · have : exponent (cs.drop (decimal cs + fraction (cs.drop (decimal cs)))) = 0 := by omega
        simpa [this] using IsNumber.fraction hi hf'
    · have hf0 : fraction (cs.drop (decimal cs)) = 0 := by omega
      by_cases he : 0 < exponent (cs.drop (decimal cs + fraction (cs.drop (decimal cs))))
      · rw [ite_eq_right (by omega)]
        have := exponent_take he
        simp only [hf0, List.take_zero, List.append_nil, Nat.add_zero] at this ⊢
        exact .exponent hi this
      · have : exponent (cs.drop (decimal cs + fraction (cs.drop (decimal cs)))) = 0 := by omega
        rw [this, hf0]
        simpa using IsNumber.decimal hi

theorem number_le (cs : Text) (h : startsWith Char.isDigit cs) : (number cs).2 ≤ cs.length := by
  unfold number
  split
  · rename_i d hd
    unfold basePrefix at hd
    split at hd
    · simpa using digits_le d _
    · cases hd
  · have h₁ := decimal_le cs
    have h₂ := fraction_le (cs.drop (decimal cs))
    have h₃ := exponent_le (cs.drop (decimal cs + fraction (cs.drop (decimal cs))))
    simp only [List.length_drop] at h₂ h₃ ⊢
    omega

/-- No longer prefix of the text is a number literal of either kind. -/
theorem number_max {cs w : Text} {k : NumberKind} (hw : IsNumber k w) (hp : w <+: cs) :
    w.length ≤ (number cs).2 := by
  unfold number
  split
  · rename_i d hd
    unfold basePrefix at hd
    split at hd
    case h_2 => cases hd
    rename_i p cs
    obtain ⟨hdot, he, hE, hdig, hund⟩ := baseOf_ne hd
    have short : ∀ {i r : Text}, Decimal i → i ++ r = '0' :: p :: cs → i = ['0'] := by
      intro i r hi h
      rcases hi with rfl | ⟨hi, h0⟩
      · rfl
      · obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hi.ne_nil
        simp_all
    obtain ⟨r, hr⟩ := hp
    cases hw with
    | decimal hi => simp [short hi hr]
    | @based q d' w hq hw =>
      simp only [List.cons_append, List.cons.injEq, true_and] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hd] at hq
      cases hq
      simpa using digits_max (baseOf_underscore hd) hw (List.prefix_append w r)
    | fraction hi hf =>
      rw [List.append_assoc] at hr
      cases short hi hr
      simp at hr
      exact absurd hr.1.symm hdot
    | @exponent i e hi he' =>
      rw [List.append_assoc] at hr
      cases short hi hr
      obtain ⟨m, v, hv, hm⟩ := he'.head r
      rw [hv] at hr
      simp at hr
      rcases hm with rfl | rfl
      · exact absurd hr.1.symm he
      · exact absurd hr.1.symm hE
    | both hi hf he =>
      rw [List.append_assoc] at hr
      cases short hi hr
      simp at hr
      exact absurd hr.1.symm hdot
  · rename_i hb
    simp only
    cases hw with
    | decimal hi =>
      have := decimal_max hi hp
      omega
    | based hq hw =>
      obtain ⟨r, rfl⟩ := hp
      simp [basePrefix, hq] at hb
    | @fraction i f hi hf =>
      obtain ⟨r, rfl⟩ := hp
      have h₁ : decimal (i ++ '.' :: f ++ r) = i.length := by
        rw [List.append_assoc]
        exact decimal_append hi (by simp)
      have h₂ := fraction_max (r := r) hf
      rw [h₁]
      simp only [List.append_assoc, List.drop_left, List.cons_append, List.length_append,
        List.length_cons] at h₂ ⊢
      omega
    | @exponent i e hi he =>
      obtain ⟨r, rfl⟩ := hp
      have h₁ : decimal (i ++ e ++ r) = i.length := by
        rw [List.append_assoc]
        exact decimal_append hi (startsWith_exponent he)
      have h₂ := exponent_max he (List.prefix_append e r)
      rw [h₁, List.append_assoc, List.drop_left, fraction_exponent he, Nat.add_zero, List.drop_left]
      simp only [List.length_append]
      omega
    | @both i f e hi hf he =>
      obtain ⟨r, rfl⟩ := hp
      have h₁ : decimal (i ++ '.' :: (f ++ e) ++ r) = i.length := by
        rw [List.append_assoc]
        exact decimal_append hi (by simp)
      have h₂ : fraction ('.' :: (f ++ (e ++ r))) = f.length + 1 :=
        fraction_append hf (startsWith_exponent he)
      have h₃ := exponent_max he (List.prefix_append e r)
      rw [h₁]
      simp only [List.append_assoc, List.drop_left, List.cons_append]
      rw [h₂]
      have : (i ++ '.' :: (f ++ (e ++ r))).drop (i.length + (f.length + 1)) = e ++ r := by
        rw [← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_left]
      rw [this]
      simp only [List.length_append, List.length_cons]
      omega

end Stilt.Lexical
