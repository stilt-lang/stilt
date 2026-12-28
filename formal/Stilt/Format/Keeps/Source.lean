import Stilt.Format.Keeps.Walk
import Stilt.Grammar.RoundTrip

/-!
# Formatting keeps every token and every comment

`format_keeps` compares a source text with its canonical text: each token and each comment of the
source is in the canonical text, as the source writes it and in the same order, and nothing else is
but blanks, line breaks, commas and semicolons. The edits of `Edited` are the only exceptions.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## The marks of a source -/

@[simp] theorem piecesInk_nil : piecesInk [] = [] := rfl

@[simp] theorem piecesInk_append (ps qs : List Piece) :
    piecesInk (ps ++ qs) = piecesInk ps ++ piecesInk qs := by simp [piecesInk]

theorem piecesInk_cons (p : Piece) (ps : List Piece) :
    piecesInk (p :: ps) = piecesInk [p] ++ piecesInk ps := piecesInk_append [p] ps

/-- The trivia between two tokens has the comments of the pieces between them. -/
def Between.Good (b : Between) : Prop := b.trivia.ink = piecesInk b.pieces

theorem Trivia.ink_line (t : Trivia) (l : Line) :
    Trivia.ink { t with lines := t.lines ++ [l] } = t.ink ++ linesInk [l] := by
  simp [Trivia.ink, linesInk]

theorem Between.pieces_add (b : Between) (p : Piece) : (b.add p).pieces = b.pieces ++ [p] := by
  cases p <;> rfl

theorem Between.Good.add {b : Between} (h : b.Good) {p : Piece} (hs : separates p = true) :
    (b.add p).Good := by
  unfold Between.Good at h ⊢
  rw [Between.pieces_add, piecesInk_append, ← h]
  cases p with
  | blank c => simp [Between.add, piecesInk]
  | newline =>
    simp only [Between.add]
    split
    · rw [Trivia.ink_line]; rfl
    · simp [piecesInk]
  | comment w =>
    simp only [Between.add]
    split
    · rename_i ht
      rw [ht.2]
      simp [Trivia.ink, linesInk, piecesInk]
    · rw [Trivia.ink_line]; rfl
  | token t w =>
    have : w = [';'] := by simpa [separates] using hs
    simp [Between.add, piecesInk, this, show Format.ink [';'] = [] from rfl]

/-- A mark whose comments are those of the pieces before it. -/
def Mark.Good (m : Mark) : Prop := m.trivia.ink = piecesInk m.before

/-- What a mark says, and the comments before it. -/
def Mark.ink (m : Mark) : List Text := m.trivia.ink ++ Format.ink m.text

def marksInk (ms : List Mark) : List Text := ms.flatMap Mark.ink

@[simp] theorem marksInk_nil : marksInk [] = [] := rfl
@[simp] theorem marksInk_cons (m : Mark) (ms : List Mark) :
    marksInk (m :: ms) = m.ink ++ marksInk ms := rfl

theorem marksInk_take_drop (n : Nat) (ms : List Mark) :
    marksInk (ms.take n) ++ marksInk (ms.drop n) = marksInk ms := by
  rw [marksInk, marksInk, ← List.flatMap_append, List.take_append_drop]; rfl

/-- What a piece says that is no separator. A doc comment is a comment that is a mark. -/
theorem piecesInk_mark {p : Piece} (h : separates p = false)
    (hw : ∀ w, p = .comment w → Format.ink p.text = [p.text]) :
    piecesInk [p] = Format.ink p.text := by
  cases p with
  | blank c => cases h
  | newline => cases h
  | comment w => simpa [piecesInk, Piece.text] using (hw w rfl).symm
  | token t w => simp [piecesInk, Piece.text]

theorem ink_comment (w : Text) : ink ('/' :: '/' :: w) = ['/' :: '/' :: w] := by
  simp [ink, isLoose]

/-- The marks of a source and what stands after them say what the source says. -/
theorem marksFrom_ink (ps : List Piece) : ∀ (o : Nat) (b : Between), b.Good →
    (∀ m ∈ (marksFrom o b ps).1, m.Good)
      ∧ marksInk (marksFrom o b ps).1 ++ (marksFrom o b ps).2.trivia.ink
        = b.trivia.ink ++ piecesInk ps := by
  induction ps with
  | nil => exact fun _ _ _ => ⟨by simp [marksFrom], by simp [marksFrom]⟩
  | cons p ps ih =>
    intro o b hb
    unfold marksFrom
    split
    · rename_i hs
      have ha := hb.add hs
      have := ih (o + p.text.length) (b.add p) ha
      refine ⟨this.1, this.2.trans ?_⟩
      have hc : piecesInk (p :: ps) = piecesInk [p] ++ piecesInk ps := piecesInk_cons p ps
      rw [show (b.add p).trivia.ink = _ from ha, Between.pieces_add, piecesInk_append,
        ← show b.trivia.ink = _ from hb, hc, List.append_assoc]
    · rename_i hs
      have := ih (o + p.text.length) {} rfl
      simp only
      refine ⟨fun m hm => ?_, ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact hb
        · exact this.1 m hm
      · rw [marksInk_cons, List.append_assoc, this.2, piecesInk_cons p,
          piecesInk_mark (by simpa using hs) fun w h => by rw [h]; exact ink_comment w]
        simp [Mark.ink]

/-! ## Words -/

theorem Mark.ink_word (m : Mark) (t : Tok) (n : Option Mark) : (m.word t n).ink = m.ink := rfl

/-- The pieces of some marks, each with those before it. -/
def runOf (ms : List Mark) : List Piece :=
  ms.flatMap fun m => m.before ++ [.token .wildcard m.text]

theorem ink_runOf {ms : List Mark} (h : ∀ m ∈ ms, m.Good) : piecesInk (runOf ms) = marksInk ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [runOf, List.flatMap_cons, piecesInk_append, piecesInk_append, ← runOf,
      ih fun m hm => h m (.tail _ hm), ← show m.trivia.ink = _ from h m (.head _)]
    simp [piecesInk, Mark.ink]

theorem edited_groupWord (cs : Text) {ms : List Mark} (h : ∀ m ∈ ms, m.Good) :
    Edited (marksInk ms) (groupWord cs ms).ink := by
  cases ms with
  | nil => exact .refl _
  | cons m ms =>
    rw [marksInk_cons, Mark.ink, List.append_assoc,
      ← ink_runOf fun m hm => h m (.tail _ hm)]
    exact .append (.refl _) (.group ..)

theorem edited_string (m : Mark) {ms : List Mark} (h : ∀ m ∈ ms, m.Good) :
    Edited (m.ink ++ marksInk ms)
      (m.trivia.ink ++ ink (m.text ++ ms.flatMap Mark.full)) := by
  rw [Mark.ink, List.append_assoc, ← ink_runOf h,
    show ms.flatMap Mark.full = (runOf ms).flatMap Piece.text by
      simp [runOf, List.flatMap_assoc, Piece.text]; rfl]
  exact .append (.refl _) (.string ..)

/-- **The words of a tree are the marks that it takes**, whatever the tree. -/
theorem dress_ink (cs : Text) (f : Forest Term Name Seen) : ∀ (skip : Bool) (ms : List Mark),
    (∀ m ∈ ms, m.Good) → (∀ m ∈ (dress cs skip f ms).2, m.Good)
      ∧ Edited (marksInk ms)
          (treeInk (dress cs skip f ms).1 ++ marksInk (dress cs skip f ms).2) := by
  have docs : ∀ (t : Tok) (r : Forest Term Name Word) (ms : List Mark),
      treeInk (ms.foldr (fun m r => .leaf .doc (m.word t none) r) r)
        = marksInk ms ++ treeInk r := by
    intro t r ms
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [treeInk, ih, Mark.ink_word]
  have taken : ∀ {n : Nat} {ms : List Mark}, (∀ m ∈ ms, m.Good) →
      (∀ m ∈ ms.take n, m.Good) ∧ ∀ m ∈ ms.drop n, m.Good := fun h =>
    ⟨fun m hm => h m (List.mem_of_mem_take hm), fun m hm => h m (List.mem_of_mem_drop hm)⟩
  induction f with
  | nil => intro skip ms h; cases skip <;> exact ⟨h, .refl _⟩
  | leaf t u r ih =>
    intro skip ms h
    cases skip with
    | true => exact ih _ ms h
    | false =>
      unfold dress
      split
      · have := ih false _ (taken (n := u.docs.length) h).2
        refine ⟨this.1, ?_⟩
        rw [docs, List.append_assoc, ← marksInk_take_drop u.docs.length ms]
        exact .append (.refl _) this.2
      · split
        · have := ih false ms h
          refine ⟨this.1, ?_⟩
          simp only [treeInk]
          split <;> exact this.2
        · rename_i hs
          have ht : ¬(t = .sep ∨ t = .endOfFile) := fun h => hs (.inr h)
          split
          · exact ⟨h, .refl _⟩
          · rename_i m ms
            have hm := h m (.head _)
            have hms := fun m hm => h m (.tail _ hm)
            split
            · rename_i hf
              have := ih false ({ m with text := ['>'], before := [], trivia := {} } :: ms)
                (fun n hn => by
                  rcases List.mem_cons.1 hn with rfl | hn
                  · rfl
                  · exact hms n hn)
              refine ⟨this.1, ?_⟩
              simp only [treeInk, ht, ite_false, List.append_assoc]
              have he : marksInk (m :: ms) = ({ m with text := ['>'] } : Mark).ink
                  ++ marksInk ({ m with text := ['>'], before := [], trivia := {} } :: ms) := by
                simp only [marksInk_cons, Mark.ink, hf.2, Trivia.ink_empty, List.nil_append,
                  List.append_assoc]
                rfl
              rw [he]
              exact .append (.refl _) this.2
            · split
              · rename_i n _
                have := ih true _ (taken (n := n) hms).2
                refine ⟨this.1, ?_⟩
                simp only [treeInk, List.append_assoc, marksInk_cons]
                rw [← marksInk_take_drop n ms, ← List.append_assoc]
                exact .append (by simpa [Word.ink] using edited_string m (taken hms).1) this.2
              · have := ih false ms hms
                refine ⟨this.1, ?_⟩
                simp only [treeInk, ht, ite_false, List.append_assoc, marksInk_cons,
                  Mark.ink_word]
                exact .append (.refl _) this.2
  | node n k r ihk ihr =>
    intro skip ms h
    cases skip with
    | true => exact ihr _ ms h
    | false =>
      unfold dress
      split
      · have := ihr false _ (taken (n := takesIn k) h).2
        refine ⟨this.1, ?_⟩
        rw [← marksInk_take_drop (takesIn k) ms]
        simp only [treeInk, List.append_assoc]
        exact .append (by simpa using edited_groupWord cs (taken h).1) this.2
      · have hk := ihk false ms h
        have hr := ihr false _ hk.1
        refine ⟨hr.1, hk.2.trans ?_⟩
        simp only [treeInk, List.append_assoc]
        exact .append (.refl _) hr.2

/-! ## A file -/

/-- **Formatting keeps every token and every comment of a file, as it is written and in order**
(syntax.format.comments), and writes nothing else but blanks, line breaks, commas and semicolons
between them. The edits of `Edited` are the only others: a punned value (syntax.format.punning),
parentheses that an expression needs, and the runs of the source that are copied. -/
theorem format_keeps {cs out : Text} (h : format cs = some out) :
    ∃ ws, Edited (piecesInk (lex cs).1) ws ∧ Woven ws out := by
  unfold format at h
  split at h
  · rename_i f hf
    split at h
    · rename_i g hd
      cases h
      have hm := marksFrom_ink (lex cs).1 0 { sameLine := false } rfl
      have := (dress_ink cs f false _ hm.1).2
      rw [show marksFrom 0 { sameLine := false } (lex cs).1 = marksOf cs from rfl] at this hm
      rw [hd] at this
      simp only [marksInk_nil, List.append_nil] at this
      have hi : piecesInk (lex cs).1 = marksInk (marksOf cs).1 ++ (marksOf cs).2.trivia.ink := by
        rw [hm.2]; rfl
      obtain ⟨ws, he, hw⟩ := edited_layOut g (marksOf cs).2.trivia
      exact ⟨ws, hi ▸ (Edited.append this (.refl _)).trans he, hw⟩
    · cases h
  · cases h

end Stilt.Format
