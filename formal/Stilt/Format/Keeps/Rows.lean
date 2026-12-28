import Stilt.Format.Ink
import Stilt.Format.Forms

/-!
# What the shared parts of the walk keep

The ink of a `Doc` is that of its tokens and of the comments before them, and that of a row what
stands in it. Each part of the walk gives a `Doc` with the ink of its row, whatever the row: what no
production has is written on one line.

`Good` says that each other layout of a form has the ink of the form, but for the parentheses that a
statement may need, and `Rows` says it of the forms of a row.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## Ink -/

def Doc.ink (d : Doc) : List Text := d.tokens.flatMap Token.ink

@[simp] theorem Doc.ink_nil : Doc.ink .nil = [] := rfl
@[simp] theorem Doc.ink_gap (b : Break) : Doc.ink (.gap b) = [] := rfl
@[simp] theorem Doc.ink_element : Doc.ink .element = [] := rfl
@[simp] theorem Doc.ink_flat (d : Doc) : Doc.ink (.flat d) = d.ink := rfl
@[simp] theorem Doc.ink_head (d : Doc) : Doc.ink (.head d) = d.ink := rfl
@[simp] theorem Doc.ink_group (o : Bool) (h : Option Nat) (n : Nat) (d : Doc) :
    Doc.ink (.group o h n d) = d.ink := rfl
@[simp] theorem Doc.ink_tok (t : Token) : Doc.ink (.tok t) = t.ink := by simp [ink, tokens]
@[simp] theorem Doc.ink_append (a b : Doc) : Doc.ink (a ++ b) = a.ink ++ b.ink := by
  show (a.tokens ++ b.tokens).flatMap _ = _
  simp [ink]
@[simp] theorem Doc.ink_append' (a b : Doc) : Doc.ink (.append a b) = a.ink ++ b.ink :=
  Doc.ink_append a b

@[simp] theorem Doc.ink_all (ds : List Doc) : (Doc.all ds).ink = ds.flatMap Doc.ink := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simpa [all] using ih

/-- The ink of a word of the source. -/
def Word.ink (w : Word) : List Text := w.trivia.ink ++ Format.ink w.text

@[simp] theorem Word.ink_as (w : Word) (k : Kind) : (w.as k).ink = w.ink := by
  simp [Word.as, Token.ink, Word.ink]
@[simp] theorem Word.ink_asBody (w : Word) : w.asBody.ink = w.ink := by
  simp [Word.asBody, Token.ink, Word.ink]
@[simp] theorem Word.ink_asLast (w : Word) : w.asLast.ink = w.ink := by
  simp [Word.asLast, Token.ink, Word.ink]
@[simp] theorem ink_lastComma : lastComma.ink = [] := rfl

/-- A comma that may be left out has no ink. -/
theorem Word.ink_mayGo {w : Word} (h : w.mayGo = true) : w.ink = [] := by
  simp only [mayGo, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rw [ink, Trivia.ink_none h.2, h.1]
  rfl

def Bit.ink : Bit → List Text
  | .form d => d.ink
  | .tok w _ | .opens w _ | .closes w _ => w.ink
  | .sep _ => []

/-- The ink of a part of a row. -/
def Kid.ink : Kid → List Text
  | .leaf _ w => w.ink
  | .node _ f => f.doc.ink
  | .sep => []

@[simp] theorem Kid.ink_leaf (t : Term) (w : Word) : (Kid.leaf t w).ink = w.ink := rfl
@[simp] theorem Kid.ink_node (n : Name) (f : Form) : (Kid.node n f).ink = f.doc.ink := rfl
@[simp] theorem Kid.ink_sep : Kid.sep.ink = [] := rfl

/-- The ink of a row. -/
def inkOf (ks : List Kid) : List Text := ks.flatMap Kid.ink

@[simp] theorem inkOf_nil : inkOf [] = [] := rfl
@[simp] theorem inkOf_cons (k : Kid) (ks : List Kid) : inkOf (k :: ks) = k.ink ++ inkOf ks := rfl
@[simp] theorem inkOf_append (ks ls : List Kid) : inkOf (ks ++ ls) = inkOf ks ++ inkOf ls := by
  simp [inkOf]

/-! ## Edits -/

/-- What the pieces of a source say: the tokens, and the comments with their `//`. -/
def piecesInk (ps : List Piece) : List Text :=
  ps.flatMap fun
    | .token _ w => ink w
    | .comment w => ['/' :: '/' :: w]
    | .blank _ | .newline => []

/-- `Edited a b`: the texts `b` are the texts `a` but for these edits.

- A value that is written as its field's name isn't repeated (syntax.format.punning).
- An expression gets parentheses.
- A run of the source is one text: a group of a macro's use, whose lines get another indentation, or
  a string, which is copied as it is. -/
inductive Edited : List Text → List Text → Prop where
  | refl (a : List Text) : Edited a a
  | trans {a b c : List Text} : Edited a b → Edited b c → Edited a c
  | append {a a' b b' : List Text} : Edited a a' → Edited b b' → Edited (a ++ b) (a' ++ b')
  | pun (w : Text) : Edited (ink w ++ [':'] :: ink w) (ink w)
  | parens (e : List Text) : Edited e (['('] :: e ++ [[')']])
  | group (w : Text) (base : Nat) (ps : List Piece) :
      Edited (ink w ++ piecesInk ps) (ink (w ++ reindented base false [] ps))
  | string (w : Text) (ps : List Piece) :
      Edited (ink w ++ piecesInk ps) (ink (w ++ ps.flatMap Piece.text))

theorem Edited.of_eq {a b : List Text} (h : a = b) : Edited a b := h ▸ .refl a

theorem Edited.flatMap {α : Type} {f g : α → List Text} : ∀ {as : List α},
    (∀ a ∈ as, Edited (f a) (g a)) → Edited (as.flatMap f) (as.flatMap g)
  | [], _ => .refl []
  | a :: as, h => by
    simp only [List.flatMap_cons]
    exact .append (h a (.head _)) (Edited.flatMap fun b hb => h b (.tail _ hb))

/-! ## Good forms -/

/-- Each other layout of a form keeps what the form does. -/
structure Good (f : Form) : Prop where
  fallback : ∀ d, f.shape.fallback = some d → d.ink = f.doc.ink
  branch : ∀ d, f.shape.branch = some d → d.ink = f.doc.ink
  bare : ∀ d, f.shape.bare = some d → d.ink = f.doc.ink
  bits : ∀ bs, f.shape.bits = some bs → bs.flatMap Bit.ink = f.doc.ink
  wrapped : ∀ d, f.shape.wrapped = some d → Edited f.doc.ink d.ink
  name : ∀ w, f.shape.name = some w → f.doc.ink = w.ink

/-- A form with no other layout is good. -/
theorem good_doc (d : Doc) : Good ⟨d, {}⟩ := by constructor <;> simp

def Kid.Good : Kid → Prop
  | .node _ f => Format.Good f
  | .leaf _ _ | .sep => True

/-- A row whose parts are good. -/
def Rows (ks : List Kid) : Prop := ∀ k ∈ ks, k.Good

@[simp] theorem rows_nil : Rows [] := fun _ h => by cases h
@[simp] theorem rows_cons {k : Kid} {ks : List Kid} : Rows (k :: ks) ↔ k.Good ∧ Rows ks := by
  simp [Rows]
@[simp] theorem rows_append {ks ls : List Kid} : Rows (ks ++ ls) ↔ Rows ks ∧ Rows ls := by
  simp only [Rows, List.mem_append]
  exact ⟨fun h => ⟨fun k hk => h k (.inl hk), fun k hk => h k (.inr hk)⟩,
    fun h k hk => hk.elim (h.1 k) (h.2 k)⟩

/-! ## Rows on one line -/

@[simp] theorem ink_rowAs (kind : Term → Word → Kind) (marks : Bool) (ks : List Kid) :
    (rowAs kind marks ks).ink = inkOf ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | node n f => simp [rowAs, ih]
    | sep => simp [rowAs, ih]
    | leaf t w =>
      simp only [rowAs, Doc.ink_append, ih, inkOf_cons, Kid.ink_leaf]
      congr 1
      split <;> simp

@[simp] theorem ink_row (ks : List Kid) : (row ks).ink = inkOf ks := ink_rowAs ..
@[simp] theorem ink_tightRow (ks : List Kid) : (tightRow ks).ink = inkOf ks := ink_rowAs ..

/-! ## Lists -/

/-- The ink of an element of a list and of its comma. -/
def elementInk (e : List Kid × Option Word) : List Text := inkOf e.1 ++ (e.2.map Word.ink).getD []

theorem ink_elements (ks : List Kid) : (elements ks).flatMap elementInk = inkOf ks := by
  fun_induction elements ks with
  | case1 => rfl
  | case2 w ks ih => simp [elementInk, ih]
  | case3 k ks _ e c es h ih => rw [h] at ih; simpa [elementInk] using ih
  | case4 k ks _ h ih => rw [h] at ih; simp [elementInk, ← ih]

theorem ink_listElements (st : Style) (gap : Break) (restLast : Bool) :
    ∀ (es : List (List Kid × Option Word)) (first : Bool) (n : Nat),
      (listElements st gap restLast first n es).1.ink = es.flatMap elementInk
  | [], _, _ => rfl
  | (e, c) :: es, first, n => by
    have ih := fun n => ink_listElements st gap restLast es false n
    simp only [listElements, Doc.ink_append, Doc.ink_gap, Doc.ink_element, ink_row,
      List.nil_append, ih, List.flatMap_cons, elementInk, List.append_assoc]
    congr 1
    congr 1
    cases c with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.getD_some]
      split
      · simp
      · split
        · rename_i hw
          simp only [Bool.and_eq_true] at hw
          exact (Word.ink_mayGo hw.2).symm
        · simp

/-- **A list keeps its brackets, its elements and what stands between them.** -/
@[simp] theorem ink_listed (st : Style) (o : Word) (inner : List Kid) (c : Word) (n : Nat) :
    ((listed st o inner c).doc n).ink = o.ink ++ (inkOf inner ++ c.ink) := by
  have hes := ink_elements inner
  have broken : ∀ (es : List (List Kid × Option Word)) (a b : Doc), es = elements inner →
      a.ink = o.ink → b.ink = c.ink →
        ((listed.broken st inner c es a b).doc n).ink = o.ink ++ (inkOf inner ++ c.ink) := by
    rintro _ a b rfl ha hb
    simp only [listed.broken, Doc.ink_group, Doc.ink_append, ha, hb, hes, Doc.ink_gap,
      ink_listElements, List.append_nil, List.append_assoc]
    split <;> simp
  unfold listed
  simp only
  split
  · rename_i he
    rw [he] at hes
    simp [← hes]
  · rename_i e comma he
    have one := ink_listElements st .never false (elements inner) true 1
    rw [hes] at one
    rw [he] at hes
    split
    · rename_i hs
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
      simp [← hes, elementInk, hs.1.2]
    · split <;> split <;> first
        | exact broken _ _ _ rfl (by simp) (by simp)
        | simp [one]
  · exact broken _ _ _ rfl (by simp) (by simp)

theorem span_append {α : Type} {p : α → Bool} {l a b : List α} (h : l.span p = (a, b)) :
    l = a ++ b := by
  have loop : ∀ (l acc : List α), List.span.loop p l acc = (a, b) → acc.reverse ++ l = a ++ b := by
    intro l
    induction l with
    | nil => intro acc h; cases h; rfl
    | cons c l ih =>
      intro acc h
      unfold List.span.loop at h
      split at h
      · simpa using ih _ h
      · cases h; rfl
  simpa using loop l [] h

theorem split?_eq {o c : Punct} {ks : List Kid} {s : Split} (h : split? o c ks = some s) :
    ∃ t t', ks = s.before ++ .leaf t s.opens :: (s.inner ++ .leaf t' s.closes :: s.after) := by
  unfold split? at h
  split at h
  rename_i before rest hb
  split at h
  · rename_i t a ks'
    split at h
    rename_i inner rest' hi
    split at h
    · rename_i t' z after
      cases h
      exact ⟨t, t', by rw [span_append hb, span_append hi]⟩
    · cases h
  · cases h

theorem ends?_eq {ks inner : List Kid} {o c : Word} (h : ends? ks = some (o, inner, c)) :
    ∃ t t', ks = .leaf t o :: (inner ++ [.leaf t' c]) := by
  unfold ends? at h
  split at h
  · rename_i t o' ks'
    split at h
    · rename_i t' c' hl
      cases h
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      exact ⟨t, t', by simp⟩
    · cases h
  · cases h

/-! ## Braces -/

@[simp] theorem ink_braces (short grouped : Bool) (o : Doc) (ds : List Doc) (c : Word) :
    (braces short grouped o ds c).ink = o.ink ++ (ds.flatMap Doc.ink ++ c.ink) := by
  unfold braces
  simp only
  split <;> split <;> simp [List.flatMap_map]

theorem ink_forms (ks : List Kid) :
    (forms ks).flatMap (·.doc.ink) = inkOf ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    unfold forms at ih ⊢
    cases k with
    | node n f => simpa using ih
    | sep => simpa using ih
    | leaf t w =>
      by_cases hc : t = .punct .comma ∧ w.mayGo = true
      · simp only [List.filterMap_cons, hc, and_self, ite_true, inkOf_cons, Kid.ink_leaf,
          Word.ink_mayGo hc.2, ih, List.nil_append]
      · simp only [List.filterMap_cons, hc, ite_false, List.flatMap_cons, Word.ink_as, ih,
          inkOf_cons, Kid.ink_leaf]

theorem good_forms {ks : List Kid} (h : Rows ks) : ∀ f ∈ forms ks, Good f := by
  intro f hf
  obtain ⟨k, hk, hkf⟩ := List.mem_filterMap.1 hf
  have := h k hk
  cases k with
  | node n g => cases hkf; exact this
  | sep => cases hkf
  | leaf t w =>
    simp only at hkf
    split at hkf
    · cases hkf
    · cases hkf; exact good_doc _

theorem ink_withMembers (ks : List Kid) : (withMembers ks).ink = inkOf ks := by
  unfold withMembers
  split
  rename_i front rest hs
  obtain rfl := span_append hs
  split
  · rename_i o inner c he
    obtain ⟨t, t', rfl⟩ := ends?_eq he
    simp [ink_forms, List.flatMap_map]
  · simp

end Stilt.Format
