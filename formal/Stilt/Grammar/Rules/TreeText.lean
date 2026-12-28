import Stilt.Grammar.Rules.TreeLists

/-!
# The tree form as a text

A tree is written as a list in parentheses, and its text says which tree it is: two trees whose
words have no space, parenthesis or quote are the same when their texts are.
-/

namespace Stilt.Grammar.Sx

open Stilt.Lexical

/-! ## Strings -/

/-- What `escape` writes as something else than the character itself. -/
def special : List Char := '"' :: '\\' :: (List.range 0x20 ++ [0x7F]).map Char.ofNat

theorem escape_plain {c : Char} (h : c ∉ special) : escape c = [c] := by
  have hn : ¬(c.toNat < 0x20 ∨ c.toNat = 0x7F) := by
    intro hc
    refine h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c.toNat, ?_, ?_⟩)))
    · simpa using hc
    · exact Char.ofNat_toNat c
  have hs : ∀ d ∈ special, c ≠ d := fun d hd e => h (e ▸ hd)
  unfold escape
  rw [ite_eq_right (hs _ (by decide +kernel)), ite_eq_right (hs _ (by decide +kernel)),
    ite_eq_right (hs _ (by decide +kernel)), ite_eq_right (hs _ (by decide +kernel)),
    ite_eq_right (hs _ (by decide +kernel)), ite_eq_right (hs _ (by decide +kernel)),
    ite_eq_right hn]

/-- No escape begins another, and each begins with a backslash. -/
theorem escape_special : ∀ c ∈ special, (escape c).head? = some '\\' ∧
    ∀ d ∈ special, (escape c).isPrefixOf (escape d) = true → c = d := by decide +kernel

/-- An escaped character and what follows it are read in one way. -/
theorem escape_inj {c d : Char} {r s : Text} (h : escape c ++ r = escape d ++ s) :
    c = d ∧ r = s := by
  have same (h' : c = d) : c = d ∧ r = s := by
    subst h'
    exact ⟨rfl, List.append_cancel_left h⟩
  by_cases hc : c ∈ special <;> by_cases hd : d ∈ special
  · rcases List.prefix_or_prefix_of_prefix (List.prefix_append (escape c) r)
      (h ▸ List.prefix_append (escape d) s) with hp | hp
    · exact same ((escape_special c hc).2 d hd (List.isPrefixOf_iff_prefix.2 hp))
    · exact same ((escape_special d hd).2 c hc (List.isPrefixOf_iff_prefix.2 hp)).symm
  · have := (escape_special c hc).1
    rw [escape_plain hd] at h
    cases he : escape c with
    | nil => rw [he] at this; simp at this
    | cons e es =>
      rw [he] at this h
      simp only [List.head?_cons, Option.some.injEq] at this
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ this ▸ by decide +kernel) hd
  · have := (escape_special d hd).1
    rw [escape_plain hc] at h
    cases he : escape d with
    | nil => rw [he] at this; simp at this
    | cons e es =>
      rw [he] at this h
      simp only [List.head?_cons, Option.some.injEq] at this
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ this ▸ by decide +kernel) hc
  · rw [escape_plain hc, escape_plain hd] at h
    simpa using h

/-- No escaped character begins with a quote. -/
theorem escape_no_quote (c : Char) : (escape c).head? ≠ some '"' ∧ escape c ≠ [] := by
  by_cases hc : c ∈ special
  · have := (escape_special c hc).1
    exact ⟨by rw [this]; decide, fun h => by rw [h] at this; simp at this⟩
  · rw [escape_plain hc]
    refine ⟨fun h => hc ?_, by simp⟩
    simp only [List.head?_cons, Option.some.injEq] at h
    exact h ▸ by decide +kernel

/-- A quoted string and what follows it are read in one way. -/
theorem quoted_inj {w v : Text} {r s : Text}
    (h : w.flatMap escape ++ '"' :: r = v.flatMap escape ++ '"' :: s) : w = v ∧ r = s := by
  have no (c : Char) (w r s : Text) (h : '"' :: s = escape c ++ (w.flatMap escape ++ '"' :: r)) :
      False := by
    obtain ⟨h₁, h₂⟩ := escape_no_quote c
    cases he : escape c with
    | nil => exact h₂ he
    | cons e es => rw [he] at h h₁; simp at h h₁; exact h₁ h.1.symm
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simpa using h
    | cons d v => exact (no d v s r (by simpa using h)).elim
  | cons c w ih =>
    cases v with
    | nil => exact (no c w r s (by simpa using h.symm)).elim
    | cons d v =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h₁⟩ := escape_inj h
      obtain ⟨rfl, h₂⟩ := ih h₁
      exact ⟨rfl, h₂⟩

/-! ## Trees -/

/-- A character that ends a word of the tree form. -/
def ends (c : Char) : Bool := c = ' ' || c = '(' || c = ')' || c = '"'

/-- A tree whose atoms are words with nothing that ends one, or quoted strings. -/
inductive Clean : Sx → Prop where
  | word {w : Text} : w ≠ [] → (∀ c ∈ w, ends c = false) → Clean (.atom w)
  | str (w : Text) : Clean (.str w)
  | list {xs : List Sx} : (∀ x ∈ xs, Clean x) → Clean (.list xs)

/-- What may follow a tree: nothing, a space or a closing parenthesis. -/
def Stops (r : Text) : Prop := ∀ c ∈ r.head?, c = ' ' ∨ c = ')'

/-- The trees after the first of a list. -/
def writeTail (xs : List Sx) : Text := xs.flatMap (' ' :: write ·)

theorem writeAll_cons (x : Sx) (xs : List Sx) : writeAll (x :: xs) = write x ++ writeTail xs := by
  induction xs generalizing x with
  | nil => simp [writeAll, writeTail]
  | cons y ys ih =>
    rw [writeAll, ih]
    · simp [writeTail]
    · simp

theorem word_inj {w v r s : Text} (hw : ∀ c ∈ w, ends c = false) (hv : ∀ c ∈ v, ends c = false)
    (hr : Stops r) (hs : Stops s) (h : w ++ r = v ++ s) : w = v ∧ r = s := by
  have cut (w r : Text) (hw : ∀ c ∈ w, ends c = false) (hr : Stops r) :
      (w ++ r).takeWhile (!ends ·) = w := by
    rw [List.takeWhile_append_of_pos (by simpa using hw)]
    cases r with
    | nil => simp
    | cons c r => rcases hr c rfl with rfl | rfl <;> simp [ends]
  have : w = v := by rw [← cut w r hw hr, ← cut v s hv hs, h]
  subst this
  exact ⟨rfl, List.append_cancel_left h⟩

/-- A word doesn't begin with what ends one. -/
theorem word_start {c : Char} {w r t : Text} (hne : w ≠ []) (hw : ∀ c ∈ w, ends c = false)
    (hc : ends c = true) : w ++ r ≠ c :: t := by
  intro h
  cases w with
  | nil => exact hne rfl
  | cons d w =>
    have := hw d List.mem_cons_self
    rw [(List.cons.inj h).1, hc] at this
    exact Bool.noConfusion this

theorem Clean.start {x : Sx} (h : Clean x) (r t : Text) : write x ++ r ≠ ')' :: t := by
  cases h with
  | word hne hw => exact word_start hne hw rfl
  | str w => simp [Sx.str, write]
  | list _ => simp [write]

theorem stops_tail (xs : List Sx) (r : Text) : Stops (writeTail xs ++ ')' :: r) := by
  cases xs <;> simp [Stops, writeTail]

/-- The trees of a list are read in one way, when each of them is. -/
theorem tail_inj {xs ys : List Sx} {r s : Text}
    (ih : ∀ x ∈ xs, ∀ {y : Sx}, Clean y → ∀ {r s : Text}, Stops r → Stops s →
      write x ++ r = write y ++ s → x = y ∧ r = s) (hy : ∀ y ∈ ys, Clean y)
    (h : writeTail xs ++ ')' :: r = writeTail ys ++ ')' :: s) : xs = ys ∧ r = s := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa [writeTail] using h
    | cons y ys => simp [writeTail] at h
  | cons x xs hi =>
    cases ys with
    | nil => simp [writeTail] at h
    | cons y ys =>
      have h : write x ++ (writeTail xs ++ ')' :: r) = write y ++ (writeTail ys ++ ')' :: s) := by
        simpa [writeTail] using h
      obtain ⟨rfl, h₁⟩ := ih x List.mem_cons_self (hy y List.mem_cons_self) (stops_tail _ _)
        (stops_tail _ _) h
      obtain ⟨rfl, h₂⟩ := hi (fun z hz => ih z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h₁
      exact ⟨rfl, h₂⟩

/-- A tree and what follows it are read in one way. -/
theorem Clean.inj {x : Sx} (hx : Clean x) {y : Sx} (hy : Clean y) {r s : Text} (hr : Stops r)
    (hs : Stops s) (h : write x ++ r = write y ++ s) : x = y ∧ r = s := by
  induction hx generalizing y r s with
  | word hne hw =>
    cases hy with
    | word _ hv =>
      obtain ⟨rfl, h₁⟩ := word_inj hw hv hr hs h
      exact ⟨rfl, h₁⟩
    | str v => exact (word_start hne hw rfl h).elim
    | list _ => exact (word_start hne hw rfl h).elim
  | str w =>
    cases hy with
    | word hne hv => exact (word_start hne hv rfl h.symm).elim
    | str v =>
      obtain ⟨rfl, h₁⟩ := quoted_inj (w := w) (v := v) (r := r) (s := s)
        (by simpa [Sx.str, write] using h)
      exact ⟨rfl, h₁⟩
    | list _ => simp [Sx.str, write] at h
  | @list xs hx ih =>
    cases hy with
    | word hne hv => exact (word_start hne hv rfl h.symm).elim
    | str v => simp [Sx.str, write] at h
    | @list ys hy =>
      have h : writeAll xs ++ ')' :: r = writeAll ys ++ ')' :: s := by simpa [write] using h
      cases xs with
      | nil =>
        cases ys with
        | nil => simpa [writeAll] using h
        | cons y ys =>
          rw [writeAll_cons, List.append_assoc] at h
          exact ((hy y List.mem_cons_self).start _ _ h.symm).elim
      | cons x xs =>
        cases ys with
        | nil =>
          rw [writeAll_cons, List.append_assoc] at h
          exact ((hx x List.mem_cons_self).start _ _ h).elim
        | cons y ys =>
          rw [writeAll_cons, writeAll_cons, List.append_assoc, List.append_assoc] at h
          obtain ⟨rfl, h₁⟩ := ih x List.mem_cons_self (hy y List.mem_cons_self) (stops_tail _ _)
            (stops_tail _ _) h
          obtain ⟨rfl, h₂⟩ := tail_inj (fun z hz => ih z (List.mem_cons_of_mem _ hz))
            (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h₁
          exact ⟨rfl, h₂⟩

/-- **The text of a tree says which tree it is.** A node is a list in parentheses with a single
space between two elements, a string is quoted and escaped, and so no two trees are written alike
(syntax.tree-form.conventions).

Missing from syntax.tree-form.conventions: that the words of a program's tree have nothing that ends
one. -/
theorem write_inj {x y : Sx} (hx : Clean x) (hy : Clean y) (h : write x = write y) : x = y :=
  (hx.inj hy (r := []) (s := []) (by simp [Stops]) (by simp [Stops]) (by simpa using h)).1

end Stilt.Grammar.Sx
