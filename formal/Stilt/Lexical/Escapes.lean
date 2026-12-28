import Stilt.Lexical.Chars

/-!
# The text of a string literal

What the characters between a string literal's quotes, or between a quote and an
interpolation, stand for, and a scanner that finds where they end.
-/

namespace Stilt.Lexical

/-- What `\` and one character stand for: `\n`, `\t`, `\r`, `\0`, `\\`, `\"` and `\{`. -/
def simpleEscape (c : Char) : Option Char :=
  if c = 'n' then some '\n' else if c = 't' then some '\t' else if c = 'r' then some '\r'
  else if c = '0' then some '\x00' else if c = '\\' then some '\\' else if c = '"' then some '"'
  else if c = '{' then some '{' else none

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c then c.toNat - 87 else c.toNat - 55

/-- The number that hexadecimal digits write. -/
def hexValue (w : Text) : Nat := w.foldl (fun n c => 16 * n + hexDigit c) 0

/-- The digits of `\u{…}`: 1 to 6 hexadecimal digits that name a Unicode scalar value. -/
structure UnicodeDigits (w : Text) : Prop where
  nonempty : w ≠ []
  atMostSix : w.length ≤ 6
  hex : ∀ c ∈ w, isHex c
  scalar : (hexValue w).isValidChar

/-- `Escape w c`: the text `w` is an escape that stands for `c`. -/
inductive Escape : Text → Char → Prop where
  | simple {e c : Char} : simpleEscape e = some c → Escape ['\\', e] c
  | unicode {w : Text} : UnicodeDigits w →
      Escape ('\\' :: 'u' :: '{' :: (w ++ ['}'])) (Char.ofNat (hexValue w))

/-- `Body w t`: the text `w`, inside a string literal, stands for `t`. A character stands for
itself, except `"`, `{`, `\` and a newline, and an escape for its character. A lone `}` is a
character like any other. -/
inductive Body : Text → Text → Prop where
  | nil : Body [] []
  | char {c : Char} {w t : Text} : c ≠ '"' → c ≠ '{' → c ≠ '\\' → c ≠ '\n' → Body w t →
      Body (c :: w) (c :: t)
  | escape {e : Text} {c : Char} {w t : Text} : Escape e c → Body w t → Body (e ++ w) (c :: t)

/-- What ends a string's text. -/
inductive Stop where
  /-- The closing quote. -/
  | quote
  /-- The `{` of an interpolation. -/
  | brace
  /-- `{{`, which is an invalid escape. -/
  | doubleBrace
  /-- A `\` that begins no escape. -/
  | badEscape
  /-- The end of the line, or of the file. -/
  | endOfLine
  deriving DecidableEq, Repr

/-- `StopsAt s r`: the text `r` begins with what `s` says ends a string's text. -/
def StopsAt : Stop → Text → Prop
  | .quote, r => ∃ v, r = '"' :: v
  | .brace, r => ∃ v, r = '{' :: v ∧ v.head? ≠ some '{'
  | .doubleBrace, r => ∃ v, r = '{' :: '{' :: v
  | .badEscape, r => ∃ v, r = '\\' :: v ∧ ∀ e c, Escape e c → ¬ e <+: r
  | .endOfLine, r => r = [] ∨ ∃ v, r = '\n' :: v

/-! ## The scanner -/

/-- The escape that a text begins with: its character, and its length. -/
def readEscape : Text → Option (Char × Nat)
  | '\\' :: 'u' :: '{' :: cs =>
    let n := (cs.takeWhile isHex).length
    let w := cs.take n
    if (cs.drop n).head? = some '}' ∧ 0 < n ∧ n ≤ 6 ∧ (hexValue w).isValidChar then
      some (Char.ofNat (hexValue w), n + 4)
    else none
  | '\\' :: e :: _ => (simpleEscape e).map (·, 2)
  | _ => none

/-- A string's text: what it stands for, its length, and what ends it. -/
structure Scan where
  text : Text
  length : Nat
  stop : Stop
  deriving DecidableEq, Repr

/-- The scan of `c` followed by what `s` scanned, where `t` is what `c` stands for. -/
def Scan.after (s : Scan) (t : Text) : Scan := ⟨t ++ s.text, s.length + 1, s.stop⟩

/-- Reads a string's text up to what ends it, after `skip` characters of an escape. -/
def scan : (skip : Nat) → Text → Scan
  | _, [] => ⟨[], 0, .endOfLine⟩
  | k + 1, _ :: cs => (scan k cs).after []
  | 0, c :: cs =>
    if c = '"' then ⟨[], 0, .quote⟩
    else if c = '\n' then ⟨[], 0, .endOfLine⟩
    else if c = '{' then ⟨[], 0, if cs.head? = some '{' then .doubleBrace else .brace⟩
    else if c = '\\' then
      match readEscape (c :: cs) with
      | none => ⟨[], 0, .badEscape⟩
      | some (d, n) => (scan (n - 1) cs).after [d]
    else (scan 0 cs).after [c]

/-! ## The scanner agrees with the grammar -/

theorem not_hex_brace : isHex '}' = false := by decide

theorem simpleEscape_u : simpleEscape 'u' = none := by decide

/-- An escape is read whole, whatever follows it. -/
theorem readEscape_append {e : Text} {c : Char} (h : Escape e c) (r : Text) :
    readEscape (e ++ r) = some (c, e.length) := by
  cases h with
  | @simple e c h =>
    have : e ≠ 'u' := by
      rintro rfl
      simp [simpleEscape_u] at h
    simp only [List.cons_append, List.nil_append]
    unfold readEscape
    split
    · simp_all
    · simp_all
    · simp_all
  | @unicode w h =>
    have ht : (w ++ '}' :: r).takeWhile isHex = w := takeWhile_run h.hex (by simp [not_hex_brace])
    have hpos := List.length_pos_iff.2 h.nonempty
    simp [readEscape, ht, hpos, h.atMostSix, h.scalar]

theorem readEscape_sound {cs : Text} {c : Char} {n : Nat} (h : readEscape cs = some (c, n)) :
    ∃ e r, cs = e ++ r ∧ e.length = n ∧ Escape e c := by
  unfold readEscape at h
  split at h
  · rename_i cs
    simp only at h
    split at h
    · rename_i hc
      obtain ⟨hb, h0, h6, hv⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hd : cs.drop (cs.takeWhile isHex).length with
      | nil => simp [hd] at hb
      | cons b r =>
        simp only [hd, List.head?_cons, Option.some.injEq] at hb
        subst hb
        have ht : cs.take (cs.takeWhile isHex).length = cs.takeWhile isHex := by
          conv => lhs; arg 2; rw [← List.takeWhile_append_dropWhile (p := isHex) (l := cs)]
          exact List.take_left
        refine ⟨'\\' :: 'u' :: '{' :: (cs.takeWhile isHex ++ ['}']), r, ?_, by simp, ?_⟩
        · have := List.take_append_drop (cs.takeWhile isHex).length cs
          rw [ht, hd] at this
          simp [this]
        · rw [ht] at hv ⊢
          exact .unicode ⟨List.length_pos_iff.1 h0, h6, fun c hc => mem_takeWhile hc, hv⟩
    · cases h
  · rename_i e r _
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨d, hd, rfl, rfl⟩ := h
    exact ⟨['\\', e], r, rfl, rfl, .simple hd⟩
  · cases h

/-- An escape stands for one character: no text begins with two. -/
theorem Escape.unique {e e' r r' : Text} {c c' : Char} (h : Escape e c) (h' : Escape e' c')
    (hr : e ++ r = e' ++ r') : e = e' ∧ c = c' := by
  have h₁ := readEscape_append h r
  rw [hr, readEscape_append h' r'] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  exact ⟨List.append_inj_left hr h₁.2.symm, h₁.1.symm⟩

theorem Escape.head {e : Text} {c : Char} (h : Escape e c) :
    ∃ x v, e = '\\' :: x :: v := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem scan_skip (w r : Text) :
    scan w.length (w ++ r) = ⟨(scan 0 r).text, (scan 0 r).length + w.length, (scan 0 r).stop⟩ := by
  induction w with
  | nil => cases r <;> simp [scan]
  | cons c w ih => simp [scan, ih, Scan.after]; omega

/-- A string's text is read whole, up to what ends it. -/
theorem scan_append {w t r : Text} {s : Stop} (hw : Body w t) (hs : StopsAt s r) :
    scan 0 (w ++ r) = ⟨t, w.length, s⟩ := by
  induction hw with
  | nil =>
    cases s with
    | quote => obtain ⟨v, rfl⟩ := hs; simp [scan]
    | brace => obtain ⟨v, rfl, hv⟩ := hs; simp [scan, hv]
    | doubleBrace => obtain ⟨v, rfl⟩ := hs; simp [scan]
    | badEscape =>
      obtain ⟨v, rfl, hv⟩ := hs
      have : readEscape ('\\' :: v) = none := by
        cases h : readEscape ('\\' :: v) with
        | none => rfl
        | some p =>
          obtain ⟨e, r, hr, _, he⟩ := readEscape_sound h
          exact absurd ⟨r, hr.symm⟩ (hv e _ he)
      simp [scan, this]
    | endOfLine =>
      rcases hs with rfl | ⟨v, rfl⟩ <;> simp [scan]
  | char h₁ h₂ h₃ h₄ _ ih => simp [scan, h₁, h₂, h₃, h₄, ih, Scan.after]
  | @escape e c w t he _ ih =>
    have hr := readEscape_append he (w ++ r)
    obtain ⟨x, v, rfl⟩ := he.head
    simp only [List.append_assoc, List.cons_append] at hr ⊢
    have hs := scan_skip (x :: v) (w ++ r)
    simp only [List.cons_append, ih, List.length_cons] at hs
    simp only [scan, hr, List.length_cons, Nat.add_sub_cancel, hs, Scan.after]
    simp
    omega

/-- Every text has a longest part that is a string's text, and something ends it. -/
theorem scan_exists (cs : Text) :
    ∃ w t s r, cs = w ++ r ∧ Body w t ∧ StopsAt s r := by
  induction h : cs.length using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    subst h
    cases cs with
    | nil => exact ⟨[], [], .endOfLine, [], rfl, .nil, .inl rfl⟩
    | cons c cs =>
      by_cases h₁ : c = '"'
      · exact ⟨[], [], .quote, _, rfl, .nil, cs, by rw [h₁]⟩
      by_cases h₂ : c = '{'
      · subst h₂
        by_cases hd : cs.head? = some '{'
        · cases cs with
          | nil => simp at hd
          | cons d cs =>
            simp only [List.head?_cons, Option.some.injEq] at hd
            exact ⟨[], [], .doubleBrace, _, rfl, .nil, cs, by rw [hd]⟩
        · exact ⟨[], [], .brace, _, rfl, .nil, cs, rfl, hd⟩
      by_cases h₄ : c = '\n'
      · exact ⟨[], [], .endOfLine, _, rfl, .nil, .inr ⟨cs, by rw [h₄]⟩⟩
      by_cases h₃ : c = '\\'
      · subst h₃
        by_cases he : ∃ e d, Escape e d ∧ e <+: '\\' :: cs
        · obtain ⟨e, d, he, r, hr⟩ := he
          have hlt : r.length < ('\\' :: cs).length := by
            obtain ⟨x, v, rfl⟩ := he.head
            rw [← hr]
            simp
            omega
          obtain ⟨w, t, s, r', rfl, hw, hs⟩ := ih _ hlt r rfl
          exact ⟨e ++ w, d :: t, s, r', by rw [List.append_assoc, hr], .escape he hw, hs⟩
        · exact ⟨[], [], .badEscape, _, rfl, .nil, cs, rfl, fun e d h hp => he ⟨e, d, h, hp⟩⟩
      · obtain ⟨w, t, s, r, rfl, hw, hs⟩ := ih cs.length (by simp) cs rfl
        exact ⟨c :: w, c :: t, s, r, rfl, .char h₁ h₂ h₃ h₄ hw, hs⟩

/-- What the scanner reads is a string's text, and what it stands for. -/
theorem scan_spec (cs : Text) :
    ∃ w r, cs = w ++ r ∧ w.length = (scan 0 cs).length ∧ Body w (scan 0 cs).text
      ∧ StopsAt (scan 0 cs).stop r := by
  obtain ⟨w, t, s, r, rfl, hw, hs⟩ := scan_exists cs
  rw [scan_append hw hs]
  exact ⟨w, r, rfl, rfl, hw, hs⟩

/-- A string's text has one end and one meaning. -/
theorem Body.unique {w w' t t' r r' : Text} {s s' : Stop} (hw : Body w t) (hw' : Body w' t')
    (hs : StopsAt s r) (hs' : StopsAt s' r') (h : w ++ r = w' ++ r') :
    w = w' ∧ t = t' ∧ s = s' ∧ r = r' := by
  have e := scan_append hw hs
  rw [h, scan_append hw' hs'] at e
  simp only [Scan.mk.injEq] at e
  have := List.append_inj h e.2.1.symm
  exact ⟨this.1, e.1.symm, e.2.2.symm, this.2⟩

/-! ## Every text can be written -/

/-- How a character is written in a string literal. -/
def writeChar (c : Char) : Text :=
  if c = '"' then ['\\', '"'] else if c = '{' then ['\\', '{'] else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n'] else [c]

/-- How a text is written in a string literal. -/
def writeText (t : Text) : Text := t.flatMap writeChar

/-- Every text is what some string literal's text stands for: the escapes leave nothing out. -/
theorem writeText_body (t : Text) : Body (writeText t) t := by
  induction t with
  | nil => exact .nil
  | cons c t ih =>
    simp only [writeText, List.flatMap_cons] at ih ⊢
    unfold writeChar
    split
    · subst_vars; exact .escape (.simple rfl) ih
    · split
      · subst_vars; exact .escape (.simple rfl) ih
      · split
        · subst_vars; exact .escape (.simple rfl) ih
        · split
          · subst_vars; exact .escape (.simple rfl) ih
          · exact .char ‹_› ‹_› ‹_› ‹_› ih

end Stilt.Lexical
