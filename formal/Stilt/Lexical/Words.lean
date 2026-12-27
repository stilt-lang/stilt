import Stilt.Lexical.Chars

/-!
# Identifiers and keywords

A word is a maximal run of `[A-Za-z0-9_]` that a letter or `_` begins. It is the
wildcard, a keyword, an identifier of one of the two cases, or an error.
-/

namespace Stilt.Lexical

/-- The words that no identifier spells: the keywords of lexical.keywords, then those of
lexical.reserved-words. -/
inductive Keyword where
  | const | fn | impl | «module» | pub | test | trait | type | use
  | inout | «let» | var
  | «break» | «continue» | «else» | «for» | «if» | «in» | loop | «match» | «return» | «while»
  | assert | «catch» | raise | «try»
  | false | self | Self | true
  | async | await | comptime | effect | extern | handler | «macro» | quote | resume
  | «syntax» | «unsafe» | when | «where» | «with» | yield
  deriving DecidableEq, Repr, Inhabited

namespace Keyword

/-- How a keyword is written. -/
def text : Keyword → Text
  | const => text% "const" | fn => text% "fn" | impl => text% "impl" | «module» => text% "module"
  | pub => text% "pub" | test => text% "test" | trait => text% "trait" | type => text% "type"
  | use => text% "use" | inout => text% "inout" | «let» => text% "let" | var => text% "var"
  | «break» => text% "break" | «continue» => text% "continue" | «else» => text% "else"
  | «for» => text% "for" | «if» => text% "if" | «in» => text% "in" | loop => text% "loop"
  | «match» => text% "match" | «return» => text% "return" | «while» => text% "while"
  | assert => text% "assert" | «catch» => text% "catch" | raise => text% "raise"
  | «try» => text% "try" | false => text% "false" | self => text% "self" | Self => text% "Self"
  | true => text% "true" | async => text% "async" | await => text% "await"
  | comptime => text% "comptime" | effect => text% "effect" | extern => text% "extern"
  | handler => text% "handler" | «macro» => text% "macro" | quote => text% "quote"
  | resume => text% "resume" | «syntax» => text% "syntax" | «unsafe» => text% "unsafe"
  | when => text% "when" | «where» => text% "where" | «with» => text% "with"
  | yield => text% "yield"

/-- The keywords of lexical.keywords: those of core's own forms. -/
def core : List Keyword :=
  [const, fn, impl, «module», pub, test, trait, type, use, inout, «let», var, «break», «continue»,
    «else», «for», «if», «in», loop, «match», «return», «while», assert, «catch», raise, «try»,
    false, self, Self, true]

/-- The keywords of lexical.reserved-words: those whose forms belong to every tier. -/
def reserved : List Keyword :=
  [async, await, comptime, effect, extern, handler, «macro», quote, resume, «syntax», «unsafe»,
    when, «where», «with», yield]

/-- Every keyword. -/
def all : List Keyword := core ++ reserved

/-- The keyword that a word spells. -/
def ofText? (w : Text) : Option Keyword := all.find? (·.text == w)

theorem mem_all (k : Keyword) : k ∈ all := by cases k <;> decide

theorem ofText?_text (k : Keyword) : ofText? k.text = some k := by cases k <;> decide

theorem ofText?_eq_some {w : Text} {k : Keyword} : ofText? w = some k ↔ w = k.text := by
  constructor
  · intro h
    have := List.find?_some h
    exact (by simpa using this : k.text = w).symm
  · rintro rfl
    exact ofText?_text k

theorem ofText?_eq_none {w : Text} : ofText? w = none ↔ ∀ k : Keyword, w ≠ k.text := by
  constructor
  · rintro h k rfl
    simp [ofText?_text] at h
  · intro h
    cases e : ofText? w with
    | none => rfl
    | some k => exact absurd (ofText?_eq_some.1 e) (h k)

/-- No two keywords are spelled alike. -/
theorem text_injective {j k : Keyword} (h : j.text = k.text) : j = k := by
  have := ofText?_text j
  rw [h, ofText?_text] at this
  exact (Option.some.inj this).symm

end Keyword

/-- An identifier's form, `[A-Za-z_][A-Za-z0-9_]*`. -/
def IsWord (w : Text) : Prop :=
  ∃ c cs, w = c :: cs ∧ isWordStart c ∧ ∀ d ∈ cs, isWordChar d

/-- What a word is to the lexer. -/
inductive Word where
  /-- `_` alone. -/
  | wildcard
  | keyword (k : Keyword)
  /-- An identifier whose first letter is uppercase. -/
  | upper
  /-- An identifier whose first letter is lowercase. -/
  | lower
  /-- An identifier with no letter, which is E0003. -/
  | noLetter
  deriving DecidableEq, Repr

/-- What the lexer reads a word as. -/
def Word.of (w : Text) : Word :=
  if w = ['_'] then .wildcard
  else match Keyword.ofText? w with
    | some k => .keyword k
    | none => match w.find? Char.isAlpha with
      | none => .noLetter
      | some c => if c.isUpper then .upper else .lower

/-- `w` holds only `_` and digits before `c`, its first letter. -/
def FirstLetter (w : Text) (c : Char) : Prop :=
  ∃ pre post, w = pre ++ c :: post ∧ c.isAlpha ∧ ∀ d ∈ pre, d.isAlpha = false

theorem firstLetter_iff {w : Text} {c : Char} :
    w.find? Char.isAlpha = some c ↔ FirstLetter w c := by
  simp only [List.find?_eq_some_iff_append, FirstLetter]
  constructor
  · rintro ⟨h, pre, post, rfl, hp⟩
    exact ⟨pre, post, rfl, h, fun d hd => by simpa using hp d hd⟩
  · rintro ⟨pre, post, rfl, h, hp⟩
    exact ⟨h, pre, post, rfl, fun d hd => by simp [hp d hd]⟩

theorem FirstLetter.unique {w : Text} {c d : Char} (hc : FirstLetter w c)
    (hd : FirstLetter w d) : c = d := by
  have h := firstLetter_iff.2 hc
  rw [firstLetter_iff.2 hd] at h
  exact (Option.some.inj h).symm

/-- A letter is of exactly one case. -/
theorem isLower_of_alpha {c : Char} (h : c.isAlpha) : c.isUpper = false ↔ c.isLower := by
  simp only [Char.isAlpha, Bool.or_eq_true] at h
  constructor
  · intro hu
    simpa [hu] using h
  · intro hl
    simp only [Char.isUpper, Char.isLower, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
      decide_eq_false_iff_not] at *
    intro hu
    exact absurd (UInt32.le_trans hl.1 hu.2) (by decide)

/-- `_` alone is the wildcard, and nothing else is (lexical.wildcard). -/
theorem Word.of_wildcard {w : Text} : Word.of w = .wildcard ↔ w = ['_'] := by
  unfold Word.of
  repeat' split
  all_goals simp_all

/-- A word is a keyword exactly when it is one of the words of lexical.keywords and
lexical.reserved-words, whatever module holds it: no other word is reserved. -/
theorem Word.of_keyword {w : Text} {k : Keyword} : Word.of w = .keyword k ↔ w = k.text := by
  unfold Word.of
  split
  · subst w
    cases k <;> decide
  · split
    · rename_i j h
      rw [Keyword.ofText?_eq_some] at h
      subst h
      constructor
      · intro h
        cases h
        rfl
      · intro h
        rw [Keyword.text_injective h]
    · rename_i h
      have := Keyword.ofText?_eq_none.1 h k
      repeat' split
      all_goals simp [this]

/-- A name is an uppercase identifier exactly when its first letter is uppercase and it is no
keyword (lexical.case). -/
theorem Word.of_upper {w : Text} :
    Word.of w = .upper ↔ (∃ c, FirstLetter w c ∧ c.isUpper) ∧ ∀ k : Keyword, w ≠ k.text := by
  unfold Word.of
  split
  · subst w
    simp only [reduceCtorEq, false_iff, not_and]
    rintro ⟨c, hc, _⟩
    have := firstLetter_iff.2 hc
    simp [List.find?] at this
  · split
    · rename_i j h
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hk
      exact hk j (Keyword.ofText?_eq_some.1 h)
    · rename_i h
      simp only [Keyword.ofText?_eq_none.1 h, ne_eq, not_false_eq_true, implies_true, and_true]
      split
      · rename_i hn
        simp only [reduceCtorEq, false_iff]
        rintro ⟨c, hc, _⟩
        simp [firstLetter_iff.2 hc] at hn
      · rename_i c hc
        have hc := firstLetter_iff.1 hc
        constructor
        · intro hu
          split at hu
          · exact ⟨c, hc, ‹_›⟩
          · cases hu
        · rintro ⟨d, hd, hu⟩
          rw [hc.unique hd, ite_eq_left hu]

/-- A name is a lowercase identifier exactly when its first letter is lowercase and it is no
keyword (lexical.case). -/
theorem Word.of_lower {w : Text} :
    Word.of w = .lower ↔ (∃ c, FirstLetter w c ∧ c.isLower) ∧ ∀ k : Keyword, w ≠ k.text := by
  unfold Word.of
  split
  · subst w
    simp only [reduceCtorEq, false_iff, not_and]
    rintro ⟨c, hc, _⟩
    have := firstLetter_iff.2 hc
    simp [List.find?] at this
  · split
    · rename_i j h
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hk
      exact hk j (Keyword.ofText?_eq_some.1 h)
    · rename_i h
      simp only [Keyword.ofText?_eq_none.1 h, ne_eq, not_false_eq_true, implies_true, and_true]
      split
      · rename_i hn
        simp only [reduceCtorEq, false_iff]
        rintro ⟨c, hc, _⟩
        simp [firstLetter_iff.2 hc] at hn
      · rename_i c hc
        have hc := firstLetter_iff.1 hc
        have ha : c.isAlpha := by obtain ⟨_, _, _, h, _⟩ := hc; exact h
        constructor
        · intro hu
          split at hu
          · cases hu
          · exact ⟨c, hc, (isLower_of_alpha ha).1 (by simpa using ‹¬c.isUpper = true›)⟩
        · rintro ⟨d, hd, hl⟩
          cases hc.unique hd
          rw [ite_eq_right (by simp [(isLower_of_alpha ha).2 hl])]

/-- A word is E0003 exactly when it has no letter and isn't the wildcard: `__` and `_1`
(lexical.case). -/
theorem Word.of_noLetter {w : Text} :
    Word.of w = .noLetter ↔ (∀ c ∈ w, c.isAlpha = false) ∧ w ≠ ['_'] := by
  unfold Word.of
  split
  · simp_all
  · split
    · rename_i j h
      rw [Keyword.ofText?_eq_some] at h
      subst h
      simp only [reduceCtorEq, false_iff, not_and]
      intro h
      cases j <;> simp [Keyword.text] at h
    · split
      · rename_i hn
        simp only [List.find?_eq_none] at hn
        simp_all
      · rename_i c hc
        obtain ⟨pre, post, rfl, ha, _⟩ := firstLetter_iff.1 hc
        constructor
        · intro h
          split at h <;> cases h
        · rintro ⟨h, _⟩
          simp [h c (by simp)] at ha

/-- The contextual keywords of lexical.contextual-keywords, which the lexer reads as
identifiers. -/
inductive Contextual where
  | because | io | escaping | without
  | panic | overflow | alloc | div | copy
  | fs | net | clock | env | console | rand | spawn | exec | locks
  | «meta» | pattern | field
  deriving DecidableEq, Repr, Inhabited

namespace Contextual

/-- How a contextual keyword is written. -/
def text : Contextual → Text
  | because => text% "because" | io => text% "io" | escaping => text% "escaping"
  | without => text% "without" | panic => text% "panic" | overflow => text% "overflow"
  | alloc => text% "alloc" | div => text% "div" | copy => text% "copy" | fs => text% "fs"
  | net => text% "net" | clock => text% "clock" | env => text% "env"
  | console => text% "console" | rand => text% "rand" | spawn => text% "spawn"
  | exec => text% "exec" | locks => text% "locks" | «meta» => text% "meta"
  | pattern => text% "pattern" | field => text% "field"

def all : List Contextual :=
  [because, io, escaping, without, panic, overflow, alloc, div, copy, fs, net, clock, env, console,
    rand, spawn, exec, locks, «meta», pattern, field]

/-- The contextual keyword that a word spells. -/
def ofText? (w : Text) : Option Contextual := all.find? (·.text == w)

theorem ofText?_text (k : Contextual) : ofText? k.text = some k := by cases k <;> decide

theorem ofText?_eq_some {w : Text} {k : Contextual} : ofText? w = some k ↔ w = k.text := by
  constructor
  · intro h
    exact (by simpa using List.find?_some h : k.text = w).symm
  · rintro rfl
    exact ofText?_text k

/-- Whether a contextual keyword is a limit of a `without` clause. -/
def isLimit : Contextual → Bool
  | panic | overflow | alloc | div | copy | fs | net | clock | env | console | rand | spawn | exec
  | locks => true
  | _ => false

/-- To the lexer, a contextual keyword is a lowercase identifier like any other
(lexical.contextual-keywords). -/
theorem isIdentifier (k : Contextual) : Word.of k.text = .lower := by cases k <;> decide

end Contextual

/-- The primitive type names. -/
def primitives : List Text :=
  [text% "bool", text% "i8", text% "i16", text% "i32", text% "i64", text% "u8", text% "u16",
    text% "u32", text% "u64", text% "f32", text% "f64", text% "str"]

/-- The primitive type names are lowercase identifiers to the lexer
(lexical.primitive-type-names). -/
theorem primitives_are_identifiers : ∀ w ∈ primitives, Word.of w = .lower := by decide

/-- The words that other languages reserve are identifiers (lexical.reserved-words). -/
example : [text% "as", text% "dyn", text% "move", text% "mut", text% "ref", text% "static"].map
    Word.of = List.replicate 6 .lower := by decide

/-- The case of a name is that of its first letter, after any underscores (lexical.case). -/
example : Word.of (text% "_Parse") = .upper ∧ Word.of (text% "__x1") = .lower
    ∧ Word.of (text% "_1") = .noLetter ∧ Word.of (text% "__") = .noLetter
    ∧ Word.of (text% "Self") = .keyword .Self := by decide

end Stilt.Lexical
