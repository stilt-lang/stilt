import Stilt.Format.Render

/-!
# Laying out changes no token and no comment

`ink` is what a token says: its text, or nothing when it only separates. `render_woven` says that,
whatever fits and wherever the lines break, a formatted row holds the text of each of its tokens and
of its comments, in order, each written once, and nothing else but blanks, line breaks, commas and
semicolons.
-/

namespace Stilt.Format

open Stilt.Lexical

/-- The characters that a formatter may add or take away between two tokens: blanks, line breaks,
commas and semicolons. -/
def isLoose (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = ',' || c = ';'

def Loose (w : Text) : Prop := ∀ c ∈ w, isLoose c = true

instance (w : Text) : Decidable (Loose w) := inferInstanceAs (Decidable (∀ c ∈ w, _))

theorem loose_nil : Loose [] := by decide

/-- What a token's text says. A `>>` may close two lists of type arguments, so it is its two halves.
-/
def ink (w : Text) : List Text :=
  if w.all isLoose then [] else if w = ['>', '>'] then [['>'], ['>']] else [w]

/-- A token's text as `render` writes it: its lines after the first, which only a macro's group or a
string has, are indented with the code. -/
def Rewritten (w v : Text) : Prop := v = w ∨ ∃ n m, v = written n (placed m w)

/-- `Woven ws out`: the text `out` holds the texts `ws` in order, with only loose characters before,
between and after them. -/
inductive Woven : List Text → Text → Prop where
  | done {g : Text} : Loose g → Woven [] g
  | next {g w v r : Text} {ws : List Text} :
      Loose g → Rewritten w v → Woven ws r → Woven (w :: ws) (g ++ (v ++ r))

theorem Loose.append {u v : Text} (hu : Loose u) (hv : Loose v) : Loose (u ++ v) := by
  intro c h
  rcases List.mem_append.1 h with h | h
  · exact hu c h
  · exact hv c h

theorem loose_indent (n : Nat) : Loose (indent n) := by
  intro c h
  rw [List.eq_of_mem_replicate h]
  rfl

theorem Woven.gap {g r : Text} {ws : List Text} (hg : Loose g) (h : Woven ws r) :
    Woven ws (g ++ r) := by
  cases h with
  | done h => exact .done (hg.append h)
  | next h hw hr => rw [← List.append_assoc]; exact .next (hg.append h) hw hr

theorem Woven.append {us vs : List Text} {u v : Text} (hu : Woven us u) (hv : Woven vs v) :
    Woven (us ++ vs) (u ++ v) := by
  induction hu with
  | done h => exact hv.gap h
  | next h hw _ ih => rw [List.append_assoc, List.append_assoc]; exact .next h hw ih

theorem woven_one {w v : Text} (h : Rewritten w v) : Woven [w] v := by
  have := Woven.next loose_nil h (.done loose_nil)
  simpa using this

/-! ## The lines of a token's text -/

theorem splitLines_one {w : Text} (h : '\n' ∉ w) : splitLines w = [w] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c ≠ '\n' := fun hc => h (hc ▸ .head _)
    unfold splitLines
    split
    · rename_i h'; cases h'
    · rename_i h'; cases h'; exact absurd rfl hc
    · rename_i h'
      cases h'
      rw [ih fun hm => h (.tail _ hm)]

/-- A token's text on one line is written as it is. -/
theorem written_one (level inner : Nat) {w : Text} (h : '\n' ∉ w) :
    written level (placed inner w) = w := by
  unfold placed
  rw [splitLines_one h]
  split <;> simp_all [written]

theorem mem_splitLines {w l : Text} {c : Char} (hl : l ∈ splitLines w) (hc : c ∈ l) : c ∈ w := by
  fun_induction splitLines w generalizing l with
  | case1 => simp_all
  | case2 w ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · cases hc
    · exact .tail _ (ih hl hc)
  | case3 d w _ k ls h ih =>
    rw [h] at ih
    rcases List.mem_cons.1 hl with rfl | hl
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact .head _
      · exact .tail _ (ih (.head _) hc)
    · exact .tail _ (ih (.tail _ hl) hc)
  | case4 d w _ h ih => simp_all

theorem mem_placed {m : Nat} {w l : Text} {c : Char} (hl : l ∈ placed m w) (hc : c ∈ l) :
    c ∈ w := by
  unfold placed at hl
  split at hl
  · rename_i k ls h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact mem_splitLines (h ▸ .head _) hc
    · split at hl
      · exact mem_splitLines (h ▸ .tail _ hl) hc
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
        exact mem_splitLines (h ▸ .tail _ hk) (List.dropWhile_subset _ hc)
  · cases hl

/-- A separator is written as separators. -/
theorem loose_written {n m : Nat} {w : Text} (h : Loose w) : Loose (written n (placed m w)) := by
  have hp : ∀ l ∈ placed m w, Loose l := fun l hl c hc => h c (mem_placed hl hc)
  generalize placed m w = ls at hp
  cases ls with
  | nil => exact fun _ h => by cases h
  | cons l ls =>
    refine (hp l (.head _)).append fun c hc => ?_
    obtain ⟨k, hk, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · split at hc
      · cases hc
      · exact (loose_indent n).append (hp k (.tail _ hk)) c hc

theorem woven_written (n m : Nat) (w : Text) : Woven (ink w) (written n (placed m w)) := by
  unfold ink
  split
  · rename_i h
    exact .done (loose_written (List.all_eq_true.1 h))
  · split
    · rename_i h
      rw [written_one _ _ (by rw [h]; decide), h]
      exact .append (u := ['>']) (woven_one (.inl rfl)) (woven_one (.inl rfl))
    · exact woven_one (.inr ⟨n, m, rfl⟩)

/-! ## Comments -/

/-- The comments alone on their lines. -/
def linesInk (ls : List Line) : List Text :=
  ls.flatMap fun
    | .blank => []
    | .comment w => [w]

theorem woven_gapLines (n : Nat) (opens closes : Bool) (ls : List Line) :
    Woven (linesInk ls) (gapLines n opens closes ls) := by
  have all : ∀ ls : List Line, Woven (linesInk ls) (ls.flatMap fun
      | .blank => ['\n']
      | .comment w => indent n ++ w ++ ['\n']) := by
    intro ls
    induction ls with
    | nil => exact .done loose_nil
    | cons l ls ih =>
      refine .append ?_ ih
      cases l with
      | blank => exact .done (g := ['\n']) (by decide)
      | comment w =>
        exact .append (us := [w]) (.gap (loose_indent n) (woven_one (.inl rfl)))
          (.done (g := ['\n']) (by decide))
  have first : ∀ (b : Bool) (ls : List Line),
      linesInk (if b && ls.head? = some .blank then ls.tail else ls) = linesInk ls := by
    intro b ls
    cases ls with
    | nil => cases b <;> rfl
    | cons l ls => cases b <;> cases l <;> simp [linesInk]
  have last : ∀ (b : Bool) (ls : List Line),
      linesInk (if b && ls.getLast? = some .blank then ls.dropLast else ls) = linesInk ls := by
    intro b ls
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h.2
      simp [linesInk]
    · rfl
  unfold gapLines
  have := all (if (closes && (if (opens && ls.head? = some .blank) then ls.tail else ls).getLast?
    = some .blank) then (if (opens && ls.head? = some .blank) then ls.tail else ls).dropLast
    else (if (opens && ls.head? = some .blank) then ls.tail else ls))
  rw [last, first] at this
  exact this

/-- The comments of a gap. -/
def Trivia.ink (t : Trivia) : List Text := t.trailing.toList ++ linesInk t.lines

@[simp] theorem Trivia.ink_empty : ({} : Trivia).ink = [] := rfl

theorem woven_ending (t : Trivia) : Woven t.trailing.toList (ending t) := by
  cases h : t.trailing with
  | none => simpa [ending, h] using Woven.done loose_nil
  | some w => simpa [ending, h] using Woven.gap (g := [' ']) (by decide) (woven_one (.inl rfl))

theorem ink_all (t : Trivia) : linesInk t.all = t.ink := by
  cases h : t.trailing <;> simp [Trivia.all, Trivia.ink, h, linesInk]

theorem woven_lineBreak (s : Pos) (r : Role) (i : Item) :
    Woven i.token.trivia.ink (lineBreak s r i) := by
  have := (woven_ending i.token.trivia).append (Woven.gap (g := ['\n']) (by decide)
    ((woven_gapLines (if i.token.role = .closes then s.inside else s.levelOf i)
      (r = .opens || r = .body) (i.token.role = .closes) i.token.trivia.lines).append
      (.done (loose_indent (s.levelOf i)))))
  simpa [Trivia.ink, lineBreak] using this

theorem Trivia.ink_none {t : Trivia} (h : t.comments = false) : t.ink = [] := by
  simp only [comments, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, List.any_eq_false] at h
  simp only [Trivia.ink, h.1, Option.toList_none, linesInk, List.nil_append]
  refine List.flatMap_eq_nil_iff.2 fun l hl => ?_
  have := h.2 l hl
  cases l <;> simp_all

/-! ## Rows -/

/-- What a token says, and the comments before it. -/
def Token.ink (t : Token) : List Text := t.trivia.ink ++ Format.ink t.text

/-- A comma that may be left out says nothing. -/
theorem Token.ink_mayGo {t : Token} (h : t.mayGo = true) : t.ink = [] := by
  simp only [mayGo, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rw [Token.ink, Trivia.ink_none h.2, h.1.2]
  rfl

/-- What stands before a token holds its comments, for a line breaks where there is one. -/
theorem woven_gapOf {after : Option Role} {here : Bool} {s : Pos} {i : Item}
    (hh : i.token.trivia.comments = true → here = true) :
    Woven i.token.trivia.ink (gapOf after here s i).1 := by
  cases after with
  | none => rw [← ink_all]; exact woven_gapLines ..
  | some r =>
    cases here with
    | true => exact woven_lineBreak ..
    | false =>
      have : i.token.trivia.comments = false := by
        cases h : i.token.trivia.comments
        · rfl
        · exact absurd (hh h) (by simp)
      rw [Trivia.ink_none this]
      simp only [gapOf]
      split
      · simp at *
      · split
        · exact .done (g := [' ']) (by decide)
        · exact .done loose_nil

theorem breaks_comments {s : Pos} {i : Item} {is : List Item}
    (h : i.token.trivia.comments = true) : breaks s i is = true := by simp [breaks, h]

/-- **Laying out writes each token and each comment once, in order, and nothing else but blanks,
line breaks, commas and semicolons** (syntax.format.comments), wherever the lines break. -/
theorem render_woven {last : Trivia} : ∀ {is : List Item} {after : Option Role} {s : Pos},
    Woven (is.flatMap (·.token.ink) ++ last.ink) (render last after s is) := by
  intro is
  induction is with
  | nil =>
    intro after s
    cases after with
    | none => simpa [render, fileEnd, ink_all] using woven_gapLines 0 true true last.all
    | some r =>
      simp only [List.flatMap_nil, List.nil_append, render, fileEnd, Trivia.ink]
      exact .append (woven_ending last)
        (.gap (g := ['\n']) (by decide) (woven_gapLines 0 false true last.lines))
  | cons i is ih =>
    intro after s
    simp only [render]
    split
    · rename_i ho
      simp only [Bool.and_eq_true] at ho
      rw [List.flatMap_cons, Token.ink_mayGo ho.1, List.nil_append]
      exact ih
    · rw [List.flatMap_cons, Token.ink, List.append_assoc]
      refine .append (.append (woven_gapOf ?_) (woven_written ..)) ih
      intro h
      split <;> exact breaks_comments h

end Stilt.Format
