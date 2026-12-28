import Stilt.Coverage.Decimal

/-!
# The strings that parse as a float

`FloatForm` is the grammar `-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?`, with the decimal `c × 10^q` that
a string of it stands for, and `float_parse_iff` proves that `str.to_f32()` and `str.to_f64()` read
exactly its strings, each as its decimal rounded to the type, and give `None` when that isn't
finite (numbers.parsing). The rounding itself is Lean's, which the model takes for IEEE 754's.
-/

namespace Stilt.Coverage

/-- One or more decimal digits. -/
def Digits (cs : List Char) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, c.isDigit = true

/-- `(\.[0-9]+)?`, and its digits. -/
inductive Fraction : List Char → List Char → Prop
  | none : Fraction [] []
  | digits {ds : List Char} : Digits ds → Fraction ('.' :: ds) ds

/-- `([eE][+-]?[0-9]+)?`, and the exponent it stands for. -/
inductive Exponent : List Char → Int → Prop
  | none : Exponent [] 0
  | bare {c : Char} {ds : List Char} : c = 'e' ∨ c = 'E' → Digits ds → Exponent (c :: ds) (digitsOf ds)
  | plus {c : Char} {ds : List Char} : c = 'e' ∨ c = 'E' → Digits ds → Exponent (c :: '+' :: ds) (digitsOf ds)
  | minus {c : Char} {ds : List Char} : c = 'e' ∨ c = 'E' → Digits ds →
      Exponent (c :: '-' :: ds) (-(digitsOf ds : Int))

/-- **The grammar of a float** (numbers.parsing): the string stands for `c × 10^q`, negated when
`neg`. -/
inductive FloatForm : List Char → Bool → Nat → Int → Prop
  | mk {neg : Bool} {whole frac ds exp : List Char} {x : Int} : Digits whole → Fraction frac ds → Exponent exp x →
      FloatForm ((if neg then ['-'] else []) ++ (whole ++ (frac ++ exp))) neg (digitsOf (whole ++ ds)) (x - ds.length)

theorem digitsValue_eq (cs : List Char) : FloatVal.digitsValue cs = digitsOf cs := by
  rw [FloatVal.digitsValue, foldl_digits]; simp

/-- The digits after a point, what follows them, and whether there is a point. -/
def dotOf : List Char → List Char × List Char × Bool
  | '.' :: r => (r.takeWhile Char.isDigit, r.drop (r.takeWhile Char.isDigit).length, true)
  | r => ([], r, false)

/-- An exponent's sign, and what follows it. -/
def exponentSign : List Char → Bool × List Char
  | '-' :: t => (true, t)
  | '+' :: t => (false, t)
  | t => (false, t)

/-- What an exponent stands for, given to `finish`. -/
def exponentOf (finish : Int → Option FloatVal) : List Char → Option FloatVal
  | [] => finish 0
  | c :: r =>
    if c != 'e' && c != 'E' then none else
    let (neg, ds) := exponentSign r
    if ds.isEmpty || !ds.all Char.isDigit then none
    else finish (if neg then -(FloatVal.digitsValue ds : Int) else FloatVal.digitsValue ds)

/-- What `FloatVal.parse` does after the sign. -/
def unsigned (k : FloatTy) (neg : Bool) (cs : List Char) : Option FloatVal :=
  let whole := cs.takeWhile Char.isDigit
  let (frac, rest, dotted) := dotOf (cs.drop whole.length)
  if whole.isEmpty || (dotted && frac.isEmpty) then none else
  exponentOf (fun x => FloatVal.ofDecimal k neg (FloatVal.digitsValue (whole ++ frac)) (x - frac.length)) rest

/-- A string's sign, and what follows it. -/
def signOf : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | cs => (false, cs)

theorem parse_unsigned (k : FloatTy) (s : String) :
    FloatVal.parse k s = unsigned k (signOf s.toList).1 (signOf s.toList).2 := by
  have : signOf s.toList = match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs) := by unfold signOf; rfl
  rw [this]
  rfl

/-- The digits a string starts with, and what follows them. -/
theorem takeWhile_digits {ds rest : List Char} (hd : ∀ c ∈ ds, c.isDigit = true)
    (hr : ∀ c ∈ rest.head?, c.isDigit = false) : (ds ++ rest).takeWhile Char.isDigit = ds := by
  rw [List.takeWhile_append_of_pos hd]
  cases rest with
  | nil => simp
  | cons c r => rw [List.takeWhile_cons_of_neg (by simp [hr c rfl])]; simp

theorem takeWhile_split (cs : List Char) :
    cs.takeWhile Char.isDigit ++ cs.drop (cs.takeWhile Char.isDigit).length = cs ∧
      ∀ c ∈ cs.takeWhile Char.isDigit, c.isDigit = true := by
  refine ⟨?_, fun c hc => List.all_eq_true.1 List.all_takeWhile c hc⟩
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : c.isDigit
    · simp [List.takeWhile_cons_of_neg, h]
    · simp [List.takeWhile_cons_of_pos, h, ih]

theorem exponent_head {exp : List Char} {x : Int} (h : Exponent exp x) : ∀ c ∈ exp.head?, c.isDigit = false := by
  cases h with
  | none => nofun
  | bare h _ | plus h _ | minus h _ => rcases h with rfl | rfl <;> (intro c hc; cases hc; decide)

theorem not_empty {ds : List Char} (h : Digits ds) : ds.isEmpty = false := by
  cases ds with
  | nil => exact absurd rfl h.1
  | cons _ _ => rfl

theorem dotOf_other {cs : List Char} (h : ∀ c ∈ cs.head?, c ≠ '.') : dotOf cs = ([], cs, false) := by
  unfold dotOf
  split
  · exact absurd rfl (h '.' rfl)
  · rfl

/-- An exponent starts with `-`, with `+`, or with neither. -/
theorem exponentSign_cases (r : List Char) :
    (∃ t, r = '-' :: t) ∨ (∃ t, r = '+' :: t) ∨ exponentSign r = (false, r) := by
  unfold exponentSign
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr rfl)

theorem exponentOf_of {exp : List Char} {x : Int} (he : Exponent exp x) (finish : Int → Option FloatVal) :
    exponentOf finish exp = finish x := by
  have hne : ∀ {c : Char}, c = 'e' ∨ c = 'E' → (c != 'e' && c != 'E') = false := by
    rintro c (rfl | rfl) <;> decide
  have hall : ∀ {ds : List Char}, Digits ds → ds.all Char.isDigit = true := fun hd => List.all_eq_true.2 hd.2
  cases he with
  | none => rfl
  | bare hc hd =>
    rename_i c ds
    have hbare : exponentSign ds = (false, ds) := by
      rcases exponentSign_cases ds with ⟨t, rfl⟩ | ⟨t, rfl⟩ | h
      · exact absurd (hd.2 '-' List.mem_cons_self) (by decide)
      · exact absurd (hd.2 '+' List.mem_cons_self) (by decide)
      · exact h
    simp only [exponentOf, hne hc, hbare, not_empty hd, hall hd, digitsValue_eq]
    simp
  | plus hc hd | minus hc hd =>
    simp only [exponentOf, exponentSign, hne hc, not_empty hd, hall hd, digitsValue_eq]
    simp

/-- What `exponentOf` reads is an exponent of the grammar. -/
theorem exponentOf_some {exp : List Char} {finish : Int → Option FloatVal} {v : FloatVal}
    (h : exponentOf finish exp = some v) : ∃ x, Exponent exp x ∧ finish x = some v := by
  cases exp with
  | nil => exact ⟨0, .none, h⟩
  | cons c r =>
    simp only [exponentOf] at h
    split at h
    · exact nomatch h
    rename_i hc
    have hc : c = 'e' ∨ c = 'E' := by simp at hc; by_cases h : c = 'e' <;> simp_all
    split at h
    · exact nomatch h
    rename_i hd
    have hd : Digits (exponentSign r).2 := by
      cases hr : (exponentSign r).2 <;> simp_all [Digits]
    rw [digitsValue_eq] at h
    rcases exponentSign_cases r with ⟨t, rfl⟩ | ⟨t, rfl⟩ | hr
    · exact ⟨_, .minus hc hd, h⟩
    · exact ⟨_, .plus hc hd, h⟩
    · rw [hr] at hd h
      exact ⟨_, .bare hc hd, h⟩

/-- After the sign, the strings of the grammar parse as their decimals. -/
theorem unsigned_of (k : FloatTy) (neg : Bool) {whole frac ds exp : List Char} {x : Int} (hw : Digits whole)
    (hf : Fraction frac ds) (he : Exponent exp x) : unsigned k neg (whole ++ (frac ++ exp)) =
      FloatVal.ofDecimal k neg (digitsOf (whole ++ ds)) (x - ds.length) := by
  have hexp := exponent_head he
  cases hf with
  | none =>
    have hdot : ∀ c ∈ exp.head?, c ≠ '.' := by
      intro c hc h; subst h
      cases he with
      | none => exact nomatch hc
      | bare h _ | plus h _ | minus h _ => cases hc; exact h.elim (by decide) (by decide)
    simp only [unsigned, List.nil_append, takeWhile_digits hw.2 hexp, List.drop_left, dotOf_other hdot, not_empty hw,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, exponentOf_of he, digitsValue_eq]
  | digits hd =>
    have hdot : ∀ c ∈ ('.' :: ds ++ exp).head?, c.isDigit = false := by
      intro c hc; cases hc; decide
    simp only [unsigned, takeWhile_digits hw.2 hdot, List.drop_left]
    simp only [dotOf, List.cons_append, takeWhile_digits hd.2 hexp, List.drop_left, not_empty hw, not_empty hd,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, exponentOf_of he, digitsValue_eq]

/-- What parses after the sign is of the grammar. -/
theorem unsigned_some {k : FloatTy} {neg : Bool} {cs : List Char} {v : FloatVal} (h : unsigned k neg cs = some v) :
    ∃ whole frac ds exp x, cs = whole ++ (frac ++ exp) ∧ Digits whole ∧ Fraction frac ds ∧ Exponent exp x ∧
      FloatVal.ofDecimal k neg (digitsOf (whole ++ ds)) (x - ds.length) = some v := by
  obtain ⟨hs, hd⟩ := takeWhile_split cs
  simp only [unsigned] at h
  split at h
  · exact nomatch h
  rename_i hne
  obtain ⟨x, hx, hv⟩ := exponentOf_some h
  rw [digitsValue_eq] at hv
  generalize cs.takeWhile Char.isDigit = whole at *
  generalize cs.drop whole.length = rest at *
  have hw : Digits whole := ⟨by rintro rfl; simp at hne, hd⟩
  by_cases hdot : ∃ r, rest = '.' :: r
  · obtain ⟨r, rfl⟩ := hdot
    simp only [dotOf] at hne hx hv
    obtain ⟨hr, hdr⟩ := takeWhile_split r
    refine ⟨whole, _, _, _, x, ?_, hw, .digits ⟨?_, hdr⟩, hx, hv⟩
    · rw [List.cons_append, hr, hs]
    · intro h0; simp [h0] at hne
  · have hd' : dotOf rest = ([], rest, false) := dotOf_other (by
      intro c hc h; subst h
      cases rest with
      | nil => exact nomatch hc
      | cons a r => cases hc; exact hdot ⟨r, rfl⟩)
    rw [hd'] at hx hv
    exact ⟨whole, [], [], rest, x, hs.symm, hw, .none, hx, hv⟩

/-- **`s.to_f32()` and `s.to_f64()` read the strings of the grammar, each as its decimal rounded to
the type, and no others** (numbers.parsing). -/
theorem float_parse_iff (k : FloatTy) (s : String) (v : FloatVal) : FloatVal.parse k s = some v ↔
    ∃ neg c q, FloatForm s.toList neg c q ∧ FloatVal.ofDecimal k neg c q = some v := by
  rw [parse_unsigned]
  generalize s.toList = cs
  constructor
  · intro h
    obtain ⟨whole, frac, ds, exp, x, hcs, hw, hf, he, hv⟩ := unsigned_some h
    refine ⟨_, _, _, ?_, hv⟩
    have hsign : cs = (if (signOf cs).1 then ['-'] else []) ++ (signOf cs).2 := by
      unfold signOf; split <;> rfl
    have := FloatForm.mk (neg := (signOf cs).1) hw hf he
    rwa [← hcs, ← hsign] at this
  · rintro ⟨neg, c, q, h, hv⟩
    cases h with
    | mk hw hf he =>
      rename_i whole frac ds exp x
      have hsign : signOf ((if neg then ['-'] else []) ++ (whole ++ (frac ++ exp))) = (neg, whole ++ (frac ++ exp)) := by
        cases neg with
        | true => rfl
        | false =>
          rcases whole with _ | ⟨a, whole⟩
          · exact absurd rfl hw.1
          · unfold signOf
            split
            · rename_i h
              simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.cons.injEq] at h
              exact absurd (hw.2 a List.mem_cons_self) (by rw [h.1]; decide)
            · rfl
      rw [hsign]
      exact (unsigned_of k neg hw hf he).trans hv

end Stilt.Coverage
