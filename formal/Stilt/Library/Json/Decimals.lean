import Stilt.Library.Json.Rounding
import Stilt.Library.Json.Grammar

/-!
# The decimal that a text stands for

`decimalOf` reads a text of the grammar of numbers.parsing as a sign and a number `c × 10^q`, and
nothing else (`decimalOf_iff`). Every number of JSON's grammar is one (`Number.form`), and what a
finite float prints as is a number of JSON's (`text_number`), so JSON has a number for each.
-/

namespace Stilt.Library.Json

open Coverage (FloatForm digitsOf)

/-- The characters of a text whose bytes are ASCII. -/
def asChars (w : List Nat) : List Char := w.map Char.ofNat

/-- The bytes of ASCII text. -/
def asBytes (cs : List Char) : List Nat := cs.map Char.toNat

theorem asChars_asBytes (cs : List Char) : asChars (asBytes cs) = cs := by
  unfold asChars asBytes
  rw [List.map_map]
  conv => rhs; rw [← List.map_id cs]
  exact List.map_congr_left fun c _ => by simp [Char.ofNat_toNat]

/-- The exponent that follows the digits of a number, 0 when there is none. -/
def exponentValue : List Char → Option Int
  | [] => some 0
  | c :: r =>
    if c = 'e' ∨ c = 'E' then
      let p := Coverage.exponentSign r
      if p.2 = [] ∨ ¬ p.2.all Char.isDigit then none
      else some (if p.1 then -(digitsOf p.2 : Int) else digitsOf p.2)
    else none

/-- The sign and the number `c × 10^q` that a text stands for. -/
def decimalOf (cs : List Char) : Option (Bool × Nat × Int) :=
  let s := Coverage.signOf cs
  let whole := s.2.takeWhile Char.isDigit
  let d := Coverage.dotOf (s.2.drop whole.length)
  if whole = [] ∨ d.2.2 ∧ d.1 = [] then none
  else (exponentValue d.2.1).map fun x => (s.1, digitsOf (whole ++ d.1), x - d.1.length)

theorem exponentValue_iff {cs : List Char} {x : Int} :
    exponentValue cs = some x ↔ Coverage.Exponent cs x := by
  constructor
  · intro h
    cases cs with
    | nil => cases h; exact .none
    | cons c r =>
      simp only [exponentValue] at h
      split at h
      · rename_i hc
        split at h
        · cases h
        rename_i hd
        have hd : Coverage.Digits (Coverage.exponentSign r).2 := by
          simp only [not_or, Decidable.not_not, List.all_eq_true] at hd
          exact hd
        rcases Coverage.exponentSign_cases r with ⟨t, rfl⟩ | ⟨t, rfl⟩ | hr
        · cases h; exact .minus hc hd
        · cases h; exact .plus hc hd
        · rw [hr] at hd h; cases h; exact .bare hc hd
      · cases h
  · intro h
    have hall : ∀ {ds : List Char}, Coverage.Digits ds → ¬ (ds = [] ∨ ¬ ds.all Char.isDigit) :=
      fun hd => by simp only [not_or, Decidable.not_not, List.all_eq_true]; exact hd
    cases h with
    | none => rfl
    | bare hc hd =>
      rename_i c ds
      have hbare : Coverage.exponentSign ds = (false, ds) := by
        rcases Coverage.exponentSign_cases ds with ⟨t, rfl⟩ | ⟨t, rfl⟩ | h
        · exact absurd (hd.2 '-' List.mem_cons_self) (by decide)
        · exact absurd (hd.2 '+' List.mem_cons_self) (by decide)
        · exact h
      simp only [exponentValue, ite_eq_left hc, hbare, ite_eq_right (hall hd)]
      rfl
    | plus hc hd | minus hc hd =>
      simp only [exponentValue, ite_eq_left hc, Coverage.exponentSign, ite_eq_right (hall hd)]
      rfl

theorem sign_split (cs : List Char) :
    cs = (if (Coverage.signOf cs).1 then ['-'] else []) ++ (Coverage.signOf cs).2 := by
  unfold Coverage.signOf; split <;> rfl

/-- **A text stands for one decimal at most, and `decimalOf` finds it** (numbers.parsing). -/
theorem decimalOf_iff {cs : List Char} {neg : Bool} {c : Nat} {q : Int} :
    decimalOf cs = some (neg, c, q) ↔ FloatForm cs neg c q := by
  constructor
  · intro h
    simp only [decimalOf] at h
    split at h
    · cases h
    rename_i hne
    obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 h
    have hx := exponentValue_iff.1 hx
    have hs := sign_split cs
    generalize Coverage.signOf cs = s at *
    obtain ⟨hw, hd⟩ := Coverage.takeWhile_split s.2
    simp only [not_or] at hne
    generalize s.2.takeWhile Char.isDigit = whole at *
    generalize s.2.drop whole.length = rest at *
    have hwhole : Coverage.Digits whole := ⟨hne.1, hd⟩
    by_cases hdot : ∃ r, rest = '.' :: r
    · obtain ⟨r, rfl⟩ := hdot
      simp only [Coverage.dotOf] at hne hx h
      obtain ⟨hr, hdr⟩ := Coverage.takeWhile_split r
      have := FloatForm.mk (neg := s.1) hwhole (.digits ⟨by simpa using hne.2, hdr⟩) hx
      rw [List.cons_append, hr, hw, ← hs] at this
      cases h; exact this
    · have hd' : Coverage.dotOf rest = ([], rest, false) := Coverage.dotOf_other (by
        intro c hc h; subst h
        cases rest with
        | nil => exact nomatch hc
        | cons a r => cases hc; exact hdot ⟨r, rfl⟩)
      rw [hd'] at hx h
      have := FloatForm.mk (neg := s.1) hwhole .none hx
      rw [List.nil_append, hw, ← hs] at this
      cases h; exact this
  · intro h
    cases h with
    | mk hw hf he =>
      rename_i whole frac ds exp x
      have hsign : Coverage.signOf ((if neg then ['-'] else []) ++ (whole ++ (frac ++ exp))) =
          (neg, whole ++ (frac ++ exp)) := by
        cases neg with
        | true => rfl
        | false =>
          rcases whole with _ | ⟨a, whole⟩
          · exact absurd rfl hw.1
          · unfold Coverage.signOf
            split
            · rename_i h
              simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
                List.cons.injEq] at h
              exact absurd (hw.2 a List.mem_cons_self) (by rw [h.1]; decide)
            · rfl
      have hexp := Coverage.exponent_head he
      simp only [decimalOf, hsign]
      cases hf with
      | none =>
        have hdot : ∀ c ∈ exp.head?, c ≠ '.' := by
          intro c hc h; subst h
          cases he with
          | none => exact nomatch hc
          | bare h _ | plus h _ | minus h _ =>
            cases hc; exact h.elim (by decide) (by decide)
        simp only [List.nil_append, Coverage.takeWhile_digits hw.2 hexp, List.drop_left,
          Coverage.dotOf_other hdot, hw.1, exponentValue_iff.2 he]
        simp
      | digits hd =>
        have hdot : ∀ c ∈ ('.' :: ds ++ exp).head?, c.isDigit = false := by
          intro c hc; cases hc; decide
        simp only [Coverage.takeWhile_digits hw.2 hdot, List.drop_left]
        simp only [Coverage.dotOf, List.cons_append, Coverage.takeWhile_digits hd.2 hexp,
          List.drop_left, hw.1, hd.1, exponentValue_iff.2 he]
        simp

/-! ## The numbers of JSON -/

theorem ofNat_digit {b : Nat} (h : isDigit b = true) : (Char.ofNat b).isDigit = true := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have : b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨
      b = 57 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Digits.chars {w : List Nat} (h : Digits w) : Coverage.Digits (asChars w) :=
  ⟨by simpa [asChars] using h.1, fun c hc => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact ofNat_digit (h.2 b hb)⟩

/-- **Every number of JSON is a text that `str.to_f64` reads** (std.json-reading, numbers.parsing):
its grammar is that of a float, but for zeros before the first digit. -/
theorem Number.form {w : List Nat} (h : Number w) : ∃ neg c q, FloatForm (asChars w) neg c q := by
  obtain ⟨sign, whole, frac, exp, hs, hw, hf, he, rfl⟩ := h
  have hw : Coverage.Digits (asChars whole) := by
    rcases hw with rfl | ⟨hw, _⟩
    · exact ⟨by decide, by decide⟩
    · exact hw.chars
  obtain ⟨ds, hf⟩ : ∃ ds, Coverage.Fraction (asChars frac) ds := by
    rcases hf with rfl | ⟨ds, hd, rfl⟩
    · exact ⟨[], .none⟩
    · exact ⟨_, .digits hd.chars⟩
  obtain ⟨x, he⟩ : ∃ x, Coverage.Exponent (asChars exp) x := by
    rcases he with rfl | ⟨e, sg, ds, he, hsg, hd, rfl⟩
    · exact ⟨0, .none⟩
    · have hc : Char.ofNat e = 'e' ∨ Char.ofNat e = 'E' := he.imp (fun h => by subst h; decide)
        fun h => by subst h; decide
      rcases hsg with rfl | rfl | rfl
      · exact ⟨_, .bare hc hd.chars⟩
      · exact ⟨_, .plus hc hd.chars⟩
      · exact ⟨_, .minus hc hd.chars⟩
  rcases hs with rfl | rfl
  · have := FloatForm.mk (neg := false) hw hf he
    exact ⟨_, _, _, by simpa [asChars] using this⟩
  · have := FloatForm.mk (neg := true) hw hf he
    exact ⟨_, _, _, by simpa [asChars] using this⟩

theorem toNat_digit {c : Char} (h : c.isDigit = true) : isDigit c.toNat = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
  exact h

theorem digits_bytes {cs : List Char} (h : Coverage.Digits cs) : Digits (asBytes cs) :=
  ⟨by simpa [asBytes] using h.1, fun b hb => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact toNat_digit (h.2 c hc)⟩

/-- A text of a float's grammar is a number of JSON's when its first digit isn't a 0 that another
digit follows. -/
theorem form_number {cs : List Char} {neg : Bool} {c : Nat} {q : Int}
    (h : FloatForm ((if neg then ['-'] else []) ++ cs) neg c q)
    (h0 : ∀ r, cs = '0' :: r → ∀ d ∈ r.head?, d.isDigit = false) :
    Number (asBytes ((if neg then ['-'] else []) ++ cs)) := by
  generalize ht : (if neg then ['-'] else []) ++ cs = t at h
  cases h with
  | mk hw hf he =>
    rename_i whole frac ds exp x
    have hcs : cs = whole ++ (frac ++ exp) := List.append_cancel_left ht
    refine ⟨asBytes (if neg then ['-'] else []), asBytes whole, asBytes frac, asBytes exp,
      ?_, ?_, ?_, ?_, by simp [asBytes]⟩
    · cases neg
      · exact .inl rfl
      · exact .inr rfl
    · cases whole with
      | nil => exact absurd rfl hw.1
      | cons a r =>
        by_cases ha : a = '0'
        · subst ha
          cases r with
          | nil => exact .inl rfl
          | cons b r =>
            have := h0 _ hcs b rfl
            rw [hw.2 b (by simp)] at this; cases this
        · refine .inr ⟨digits_bytes hw, ?_⟩
          simp only [asBytes, List.map_cons, List.head?_cons, ne_eq, Option.some.injEq]
          intro he
          exact ha (Char.toNat_inj.1 he)
    · cases hf with
      | none => exact .inl rfl
      | digits hd => exact .inr ⟨_, digits_bytes hd, rfl⟩
    · cases he with
      | none => exact .inl rfl
      | bare hc hd =>
        exact .inr ⟨_, [], _, hc.imp (congrArg Char.toNat) (congrArg Char.toNat), .inl rfl,
          digits_bytes hd, rfl⟩
      | plus hc hd =>
        exact .inr ⟨_, [43], _, hc.imp (congrArg Char.toNat) (congrArg Char.toNat),
          .inr (.inl rfl), digits_bytes hd, rfl⟩
      | minus hc hd =>
        exact .inr ⟨_, [45], _, hc.imp (congrArg Char.toNat) (congrArg Char.toNat),
          .inr (.inr rfl), digits_bytes hd, rfl⟩

end Stilt.Library.Json
