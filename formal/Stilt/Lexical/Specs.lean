import Stilt.Lexical.Chars

/-!
# Format specs

The grammar of lexical.format-specs, `[[fill]align][width][.precision][kind]`, as
the text that each spec is written with, and a reader of it.
-/

namespace Stilt.Lexical

inductive Align where
  | left | center | right
  deriving DecidableEq, Repr

inductive SpecKind where
  | hex | upperHex | octal | binary | exponent
  deriving DecidableEq, Repr

/-- A format spec. A fill comes only with an alignment. -/
structure Spec where
  align : Option (Option Char × Align) := none
  width : Option Nat := none
  precision : Option Nat := none
  kind : Option SpecKind := none
  deriving DecidableEq, Repr

namespace Align

def char : Align → Char
  | left => '<' | center => '^' | right => '>'

def ofChar? (c : Char) : Option Align :=
  if c = '<' then some left else if c = '^' then some center else if c = '>' then some right
  else none

theorem ofChar?_char (a : Align) : ofChar? a.char = some a := by cases a <;> rfl

theorem ofChar?_eq_some {c : Char} {a : Align} : ofChar? c = some a ↔ c = a.char := by
  constructor
  · intro h
    unfold ofChar? at h
    repeat' split at h
    all_goals simp_all
    all_goals subst_vars; rfl
  · rintro rfl
    exact ofChar?_char a

end Align

namespace SpecKind

def char : SpecKind → Char
  | hex => 'x' | upperHex => 'X' | octal => 'o' | binary => 'b' | exponent => 'e'

def ofChar? (c : Char) : Option SpecKind :=
  if c = 'x' then some hex else if c = 'X' then some upperHex else if c = 'o' then some octal
  else if c = 'b' then some binary else if c = 'e' then some exponent else none

theorem ofChar?_char (k : SpecKind) : ofChar? k.char = some k := by cases k <;> rfl

theorem ofChar?_eq_some {c : Char} {k : SpecKind} : ofChar? c = some k ↔ c = k.char := by
  constructor
  · intro h
    unfold ofChar? at h
    repeat' split at h
    all_goals simp_all
    all_goals subst_vars; rfl
  · rintro rfl
    exact ofChar?_char k

end SpecKind

namespace Spec

/-- The largest width and the largest precision. -/
def limit : Nat := 65535

/-- `[[fill]align]`. -/
def alignText : Option (Option Char × Align) → Text
  | none => []
  | some (none, a) => [a.char]
  | some (some f, a) => [f, a.char]

/-- `[width]`, in decimal with no leading zero, as `Nat.toDigits` writes a number. -/
def widthText : Option Nat → Text
  | none => []
  | some n => Nat.toDigits 10 n

/-- `[.precision]`, whose number is written as the width is. -/
def precisionText : Option Nat → Text
  | none => []
  | some n => '.' :: Nat.toDigits 10 n

/-- `[kind]`. -/
def kindText : Option SpecKind → Text
  | none => []
  | some k => [k.char]

/-- What the width, the precision and the kind of a spec are written with. -/
def tail (s : Spec) : Text := widthText s.width ++ (precisionText s.precision ++ kindText s.kind)

/-- How a spec is written: `[[fill]align][width][.precision][kind]`. -/
def text (s : Spec) : Text := alignText s.align ++ s.tail

/-- What a spec's parts may be: a fill is no brace, and a width and a precision are at most
65535. -/
structure Valid (s : Spec) : Prop where
  fill : ∀ f a, s.align = some (some f, a) → f ≠ '{' ∧ f ≠ '}'
  width : ∀ n, s.width = some n → n ≤ limit
  precision : ∀ n, s.precision = some n → n ≤ limit

/-! ## The reader -/

/-- The alignment that a text begins with, and the text after it. -/
def readAlign : Text → Option (Option Char × Align) × Text
  | [] => (none, [])
  | [c] => match Align.ofChar? c with
    | some a => (some (none, a), [])
    | none => (none, [c])
  | c :: d :: cs =>
    match Align.ofChar? d with
    | some a => if c = '{' ∨ c = '}' then (none, c :: d :: cs) else (some (some c, a), cs)
    | none => match Align.ofChar? c with
      | some a => (some (none, a), d :: cs)
      | none => (none, c :: d :: cs)

/-- The number that a text begins with, if it begins with a digit, and the text after it. A
number that `Nat.toDigits` doesn't write has a leading zero. -/
def readNat (cs : Text) : Option (Option Nat × Text) :=
  let w := cs.takeWhile Char.isDigit
  let n := Nat.ofDigitChars 10 w 0
  if w = [] then some (none, cs)
  else if w = Nat.toDigits 10 n ∧ n ≤ limit then some (some n, cs.dropWhile Char.isDigit)
  else none

/-- The precision that a text begins with, if it begins with `.`, and the text after it. -/
def readPrecision : Text → Option (Option Nat × Text)
  | '.' :: cs => match readNat cs with
    | some (some n, cs) => some (some n, cs)
    | _ => none
  | cs => some (none, cs)

/-- The kind that a text is, if it isn't empty. -/
def readKind : Text → Option (Option SpecKind)
  | [] => some none
  | [c] => (SpecKind.ofChar? c).map some
  | _ => none

/-- The spec that a text writes. -/
def read (w : Text) : Option Spec := do
  let (align, w) := readAlign w
  let (width, w) ← readNat w
  let (precision, w) ← readPrecision w
  let kind ← readKind w
  return { align, width, precision, kind }

/-! ## The reader agrees with the grammar -/

theorem digit_not_align {c : Char} (h : c.isDigit) : Align.ofChar? c = none := by
  cases e : Align.ofChar? c with
  | none => rfl
  | some a =>
    rw [Align.ofChar?_eq_some] at e
    subst e
    cases a <;> simp [Align.char] at h

theorem ofDigitChars_toDigits (n : Nat) : Nat.ofDigitChars 10 (Nat.toDigits 10 n) 0 = n := by
  simp

theorem readAlign_none {cs : Text} (h : ∀ c ∈ cs, Align.ofChar? c = none) :
    readAlign cs = (none, cs) := by
  match cs with
  | [] => rfl
  | [c] => simp [readAlign, h c]
  | c :: d :: cs => simp [readAlign, h c, h d]

theorem startsWith_kindText (k : Option SpecKind) :
    startsWith Char.isDigit (kindText k) = false := by
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

theorem startsWith_precisionText (p : Option Nat) (k : Option SpecKind) :
    startsWith Char.isDigit (precisionText p ++ kindText k) = false := by
  cases p with
  | none => exact startsWith_kindText k
  | some n => rfl

theorem readNat_text {n : Option Nat} {r : Text} (hn : ∀ m, n = some m → m ≤ limit)
    (hr : startsWith Char.isDigit r = false) : readNat (widthText n ++ r) = some (n, r) := by
  cases n with
  | none =>
    have : r.takeWhile Char.isDigit = [] := takeWhile_run (w := []) (by simp) hr
    simp [readNat, widthText, this]
  | some n =>
    have hd : ∀ c ∈ Nat.toDigits 10 n, c.isDigit :=
      fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp [readNat, widthText, takeWhile_run hd hr, dropWhile_run hd hr, hn n rfl,
      Nat.toDigits_ne_nil]

theorem readPrecision_text {n : Option Nat} (k : Option SpecKind)
    (hn : ∀ m, n = some m → m ≤ limit) :
    readPrecision (precisionText n ++ kindText k) = some (n, kindText k) := by
  cases n with
  | none =>
    rcases k with _ | k
    · rfl
    · cases k <;> rfl
  | some n =>
    have := readNat_text (n := some n) hn (startsWith_kindText k)
    simp only [widthText] at this
    simp [precisionText, readPrecision, this]

theorem readKind_text (k : Option SpecKind) : readKind (kindText k) = some k := by
  cases k with
  | none => rfl
  | some k => simp [kindText, readKind, SpecKind.ofChar?_char]

theorem readNat_sound {cs r : Text} {n : Option Nat} (h : readNat cs = some (n, r)) :
    cs = widthText n ++ r ∧ ∀ m, n = some m → m ≤ limit := by
  unfold readNat at h
  simp only at h
  split at h
  · cases h
    simp [widthText]
  · split at h
    · rename_i hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · simp only [widthText]
        rw [← hw.1, List.takeWhile_append_dropWhile]
      · intro m hm
        cases hm
        exact hw.2
    · cases h

theorem readPrecision_sound {cs r : Text} {n : Option Nat}
    (h : readPrecision cs = some (n, r)) :
    cs = precisionText n ++ r ∧ ∀ m, n = some m → m ≤ limit := by
  unfold readPrecision at h
  split at h
  · rename_i cs
    cases hr : readNat cs with
    | none => simp [hr] at h
    | some q =>
      obtain ⟨m, v⟩ := q
      cases m with
      | none => simp [hr] at h
      | some m =>
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := readNat_sound hr
        refine ⟨?_, this.2⟩
        rw [this.1]
        rfl
  · cases h
    simp [precisionText]

theorem readKind_sound {cs : Text} {k : Option SpecKind} (h : readKind cs = some k) :
    cs = kindText k := by
  unfold readKind at h
  split at h
  · cases h
    rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    simp [kindText, SpecKind.ofChar?_eq_some.1 hj]
  · cases h

theorem readAlign_sound {cs r : Text} {a : Option (Option Char × Align)}
    (h : readAlign cs = (a, r)) :
    cs = alignText a ++ r ∧ ∀ f b, a = some (some f, b) → f ≠ '{' ∧ f ≠ '}' := by
  match cs, h with
  | [], h =>
    cases h
    simp [alignText]
  | [c], h =>
    simp only [readAlign] at h
    split at h
    · rename_i ha
      cases h
      simp [alignText, Align.ofChar?_eq_some.1 ha]
    · cases h
      simp [alignText]
  | c :: d :: cs, h =>
    simp only [readAlign] at h
    split at h
    · rename_i ha
      split at h
      · cases h
        simp [alignText]
      · rename_i hc
        cases h
        simp only [not_or] at hc
        refine ⟨by simp [alignText, Align.ofChar?_eq_some.1 ha], ?_⟩
        intro f b hf
        cases hf
        exact hc
    · split at h
      · rename_i ha
        cases h
        simp [alignText, Align.ofChar?_eq_some.1 ha]
      · cases h
        simp [alignText]

theorem tail_no_align (s : Spec) : ∀ c ∈ s.tail, Align.ofChar? c = none := by
  intro c hc
  simp only [tail, List.mem_append] at hc
  have digits : ∀ n, c ∈ Nat.toDigits 10 n → Align.ofChar? c = none := fun n h =>
    digit_not_align (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)
  rcases hc with hc | hc | hc
  · cases hw : s.width with
    | none => simp [hw, widthText] at hc
    | some n => exact digits n (by simpa [hw, widthText] using hc)
  · cases hp : s.precision with
    | none => simp [hp, precisionText] at hc
    | some n =>
      simp only [hp, precisionText, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact digits n hc
  · cases hk : s.kind with
    | none => simp [hk, kindText] at hc
    | some k =>
      simp only [hk, kindText, List.mem_singleton] at hc
      subst hc
      cases k <;> decide

theorem readAlign_text {s : Spec} (h : s.Valid) : readAlign s.text = (s.align, s.tail) := by
  have ht := tail_no_align s
  unfold text
  rcases hal : s.align with _ | ⟨_ | f, a⟩
  · exact readAlign_none ht
  · simp only [alignText, List.cons_append, List.nil_append]
    cases hc : s.tail with
    | nil => simp [readAlign, Align.ofChar?_char]
    | cons d v =>
      have : Align.ofChar? d = none := ht d (by simp [hc])
      simp [readAlign, this, Align.ofChar?_char]
  · have := h.fill f a hal
    simp [alignText, readAlign, Align.ofChar?_char, this]

/-- The reader reads each spec from the text that writes it, and reads nothing else. So a text
writes at most one spec, and `05`, `.2f`, `+5` and `65536` write none (lexical.format-specs). -/
theorem read_eq_some {w : Text} {s : Spec} : read w = some s ↔ s.Valid ∧ s.text = w := by
  constructor
  · intro h
    simp only [read, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.exists] at h
    obtain ⟨wd, r₁, h₁, p, r₂, h₂, k, h₃, rfl⟩ := h
    have ha := readAlign_sound (Prod.eta (readAlign w)).symm
    have hw := readNat_sound h₁
    have hp := readPrecision_sound h₂
    have hk := readKind_sound h₃
    refine ⟨⟨fun f a e => ha.2 f a e, fun n e => hw.2 n e, fun n e => hp.2 n e⟩, ?_⟩
    rw [hw.1, hp.1, hk] at ha
    exact ha.1.symm
  · rintro ⟨h, rfl⟩
    have hw := readNat_text h.width (startsWith_precisionText s.precision s.kind)
    simp [read, readAlign_text h, tail, hw, readPrecision_text s.kind h.precision, readKind_text]

/-- `{x:0>5}`, `{42:}`, `{x:<<}` and `{x:*^12.3e}` have specs; `{x:05}`, `{x:.2f}`, `{n:+5}`,
`{n:#x}` and `{n:65536}` have none (lexical.format-specs). -/
example : read (text% "0>5") = some { align := some (some '0', .right), width := some 5 }
    ∧ read [] = some {} ∧ read (text% "<<") = some { align := some (some '<', .left) }
    ∧ read (text% "*^12.3e") = some ⟨some (some '*', .center), some 12, some 3, some .exponent⟩
    ∧ read (text% "0") = some { width := some 0 }
    ∧ [text% "05", text% ".2f", text% "+5", text% "#x", text% "65536", text% ".", text% ".01",
      text% "{>3", text% "}>3"].map read = List.replicate 9 none := by decide +kernel

end Spec

end Stilt.Lexical
