import Stilt.Format.Ink

/-!
# Where each line of a formatted file begins

`render_indented` says that each line of what `render` writes is empty or begins with two spaces
for each level it is in, and then something other than a blank. It holds of tokens that are on one
line: the groups of a macro's use and a string that needs lines of its own are written as the source
has them (macros.formatting).
-/

namespace Stilt.Format

open Stilt.Lexical

/-- Whether a character stands at the start of a line's text: no blank, and no end of line. -/
def solid (c : Char) : Bool := c ≠ ' ' && c ≠ '\t' && c ≠ '\n'

/-- A text that begins a line well: with nothing, with the end of the line, or with an indentation
of whole levels before something solid. -/
def Starts (w : Text) : Prop :=
  w = [] ∨ (∃ r, w = '\n' :: r) ∨ ∃ n c r, w = indent n ++ c :: r ∧ solid c = true

/-- Each line of a text after its first begins well. -/
def Indented (w : Text) : Prop := ∀ a b, w = a ++ '\n' :: b → Starts b

/-- A text of one line that begins with something solid. -/
def OneLine (w : Text) : Prop := '\n' ∉ w ∧ ∃ c r, w = c :: r ∧ solid c = true

/-- The comments of a gap are each on one line, as those that the lexer reads. -/
def Trivia.OneLine (t : Trivia) : Prop :=
  (∀ w, t.trailing = some w → Format.OneLine w) ∧ ∀ w, .comment w ∈ t.lines → Format.OneLine w

theorem indented_nil : Indented [] := fun a b h => by cases a <;> cases h

theorem Indented.after {u v : Text} (hu : '\n' ∉ u) (hv : Indented v) : Indented (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons c u ih =>
    intro a b h
    cases a with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hu
    | cons d a =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih (fun hm => hu (.tail _ hm)) a b h.2

theorem Indented.newline {v : Text} (hs : Starts v) (hv : Indented v) : Indented ('\n' :: v) := by
  intro a b h
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, true_and] at h
    exact h ▸ hs
  | cons d a =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact hv a b h.2

theorem not_mem_indent (n : Nat) : '\n' ∉ indent n := by
  intro h
  exact absurd (List.eq_of_mem_replicate h) (by decide)

theorem starts_indent {n : Nat} {w v : Text} (h : OneLine w) : Starts (indent n ++ (w ++ v)) := by
  obtain ⟨_, c, r, rfl, hc⟩ := h
  exact .inr (.inr ⟨n, c, r ++ v, rfl, hc⟩)

/-- Lines without code, before a text that begins a line well. -/
theorem starts_lines (level : Nat) {ls : List Line} {v : Text}
    (hl : ∀ w, .comment w ∈ ls → OneLine w) (hs : Starts v) (hv : Indented v) :
    let w := (ls.flatMap fun
      | .blank => ['\n']
      | .comment w => indent level ++ w ++ ['\n']) ++ v
    Starts w ∧ Indented w := by
  induction ls with
  | nil => exact ⟨hs, hv⟩
  | cons l ls ih =>
    have ih := ih fun w h => hl w (.tail _ h)
    cases l with
    | blank => exact ⟨.inr (.inl ⟨_, rfl⟩), .newline ih.1 ih.2⟩
    | comment w =>
      have hw := hl w (.head _)
      rw [List.flatMap_cons, show ∀ a b c d : Text, a ++ b ++ ['\n'] ++ c ++ d
        = a ++ (b ++ '\n' :: (c ++ d)) by simp]
      exact ⟨starts_indent hw, .after (not_mem_indent _) (.after hw.1 (.newline ih.1 ih.2))⟩

theorem starts_gapLines (level : Nat) (opens closes : Bool) {ls : List Line} {v : Text}
    (hl : ∀ w, .comment w ∈ ls → OneLine w) (hs : Starts v) (hv : Indented v) :
    let w := gapLines level opens closes ls ++ v
    Starts w ∧ Indented w := by
  unfold gapLines
  have front : ∀ (b : Bool) {l : Line} {ks : List Line},
      l ∈ (if b then ks.tail else ks) → l ∈ ks := by
    intro b l ks h
    split at h
    · exact List.mem_of_mem_tail h
    · exact h
  have back : ∀ (b : Bool) {l : Line} {ks : List Line},
      l ∈ (if b then ks.dropLast else ks) → l ∈ ks := by
    intro b l ks h
    split at h
    · exact List.dropLast_subset _ h
    · exact h
  exact starts_lines level (fun w h => hl w (front _ (back _ h))) hs hv

theorem not_mem_ending {t : Trivia} (h : t.OneLine) : '\n' ∉ ending t := by
  unfold ending
  cases ht : t.trailing with
  | none => simp
  | some w =>
    simp only [Option.map_some, Option.getD_some, List.mem_cons, not_or]
    exact ⟨by decide, (h.1 w ht).1⟩

theorem all_oneLine {t : Trivia} (h : t.OneLine) : ∀ w, .comment w ∈ t.all → OneLine w := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · cases ht : t.trailing with
    | none => simp [ht] at hw
    | some v =>
      simp only [ht, Option.map_some, Option.toList_some, List.mem_singleton, Line.comment.injEq]
        at hw
      exact hw ▸ h.1 v ht
  · exact h.2 w hw

/-- What stands before a token and the token, with what follows them. -/
theorem indented_gapOf {after : Option Role} {here : Bool} {s : Pos} {i : Item} {v : Text}
    (ht : i.token.trivia.OneLine) (hw : OneLine i.token.text) (hv : Indented v) :
    Indented ((gapOf after here s i).1 ++ (i.token.text ++ v))
      ∧ (after = none → Starts ((gapOf after here s i).1 ++ (i.token.text ++ v))) := by
  have own := Indented.after hw.1 hv
  have first : Starts (i.token.text ++ v) := by
    have := starts_indent (n := 0) (v := v) hw
    simpa [indent] using this
  unfold gapOf
  split
  · have := starts_gapLines 0 true false (all_oneLine ht) first own
    exact ⟨this.2, fun _ => this.1⟩
  · refine ⟨?_, fun h => by cases h⟩
    split
    · unfold lineBreak
      simp only [List.append_assoc, List.cons_append]
      have := fun a b c => starts_gapLines a b c ht.2 (starts_indent (n := s.levelOf i) (v := v) hw)
        (.after (not_mem_indent _) own)
      exact .after (not_mem_ending ht) (.newline (this ..).1 (this ..).2)
    · split
      · exact Indented.after (u := [' ']) (by decide) own
      · exact own

/-- **Indentation is two spaces for each level** (syntax.format.indentation): each line of a
formatted file is empty, or begins with twice as many spaces as the level it is in, before the text
of a token or of a comment. So no column depends on what other lines hold. The first line of a file
does too, since no file begins with a comma that may be left out.

Missing from syntax.format.indentation: the lines of a macro's group and of a string that needs
lines of its own, which are written as they are. -/
theorem render_indented {last : Trivia} (hl : last.OneLine) :
    ∀ (is : List Item) (after : Option Role) (s : Pos),
      (∀ i ∈ is, i.token.trivia.OneLine ∧ OneLine i.token.text) →
        Indented (render last after s is)
          ∧ (after = none → (∀ i, is.head? = some i → i.token.mayGo = false) →
            Starts (render last after s is)) := by
  intro is
  induction is with
  | nil =>
    intro after s _
    unfold render fileEnd
    split
    · have := starts_gapLines 0 true true (all_oneLine hl) (.inl rfl) indented_nil
      simp only [List.append_nil] at this
      exact ⟨this.2, fun _ _ => this.1⟩
    · have := starts_gapLines 0 false true hl.2 (.inl rfl) indented_nil
      simp only [List.append_nil] at this
      exact ⟨.after (not_mem_ending hl) (.newline this.1 this.2), fun h => by cases h⟩
  | cons i is ih =>
    intro after s h
    have hi := h i (.head _)
    have ih := fun r s => ih (some r) s fun j hj => h j (.tail _ hj)
    unfold render
    simp only
    split
    · rename_i hm
      simp only [Bool.and_eq_true] at hm
      exact ⟨(ih _ _).1, fun _ hf => by rw [hf i rfl] at hm; cases hm.1⟩
    · rw [written_one _ _ hi.2.1, List.append_assoc]
      exact ⟨(indented_gapOf hi.1 hi.2 (ih _ _).1).1,
        fun h _ => (indented_gapOf hi.1 hi.2 (ih _ _).1).2 h⟩

end Stilt.Format
