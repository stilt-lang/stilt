import Stilt.Format.Branches

/-!
# The brace after an `else` or a `catch`

`render_stuck` says that tokens with no gap and no comment before them are written on the line of
the token before. The `else` of a fallback that is a block and the `catch` of a `try` with braces
around its arms are such tokens, and so is the `{` after each.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- Nothing breaks the line before a token or in it. -/
def Item.Stuck (i : Item) : Prop :=
  i.brk = .never ∧ i.token.trivia.comments = false ∧ i.token.mayGo = false ∧ '\n' ∉ i.token.text

theorem render_stuck {last : Trivia} {is : List Item} : ∀ (run : List Item) (r : Role) (s : Pos),
    (∀ i ∈ run, i.Stuck) → ∃ (r' : Role) (t : Pos),
      render last (some r) s (run ++ is) = onLine run ++ render last (some r') t is
  | [], r, s, _ => ⟨r, s, rfl⟩
  | i :: run, r, s, h => by
    obtain ⟨hb, hc, hm, hw⟩ := h i (.head _)
    have hs : ∀ (u : Pos) js, breaks u i js = false := by simp [breaks, hb, hc]
    rw [List.cons_append, render.eq_2]
    simp only [hs, hm, Bool.false_and, Bool.false_eq_true, ite_false, ite_self]
    generalize openGroups _ _ i.groups s = s'
    obtain ⟨r', t, he⟩ := render_stuck (last := last) (is := is) run i.token.role
      (((gapOf (some r) false s' i).2.past
        (placed (gapOf (some r) false s' i).2.inner i.token.text)).bracket
          i.token.role).advance.close (fun j hj => h j (.tail _ hj))
    refine ⟨r', t, ?_⟩
    rw [he, written_one _ _ hw]
    show _ = i.onLine ++ onLine run ++ _
    unfold gapOf Item.onLine
    cases i.space <;> simp [hm]

/-- The row of a `Doc` ends with a token, not with a gap. -/
def Doc.Ends (d : Doc) : Prop := ∀ s, (d.items s).2.brk = .never

theorem ends_word {a : Doc} {w : Word} {k : Kind} : (a ++ w.as k).Ends := fun _ => rfl

/-- A word that no comment comes before, and that is no comma. -/
def Word.Plain (w : Word) : Prop := w.trivia.comments = false ∧ '\n' ∉ w.text

/-- After a row that ends with a token, a word is on its line. -/
theorem word_stuck {a : Doc} (ha : a.Ends) {w : Word} (hw : w.Plain) (k : Kind) (s : Pen) :
    ∃ i : Item, ((a ++ w.as k).items s).1 = (a.items s).1 ++ [i] ∧ i.token.text = w.text
      ∧ i.Stuck :=
  ⟨Doc.Pen.item (a.items s).2
    { text := w.text, kind := k, role := roleOf w.tok, trivia := w.trivia },
    rfl, rfl, ha s, hw.1, rfl, hw.2⟩

/-- After a row that ends with a token, braces open on its line. -/
theorem braces_stuck {a : Doc} (ha : a.Ends) {o c : Word} (ho : o.Plain) (k : Kind)
    (short grouped : Bool) (ds : List Doc) (s : Pen) :
    ∃ (i : Item) (is : List Item), ((a ++ braces short grouped (o.as k) ds c).items s).1
        = (a.items s).1 ++ i :: is ∧ i.token.text = o.text ∧ i.Stuck := by
  have key : ∀ (z : Doc) (u : Pen), u.brk = .never → ∃ (i : Item) (is : List Item),
      ((o.as k ++ z).items u).1 = i :: is ∧ i.token.text = o.text ∧ i.Stuck := fun z u hu =>
    ⟨Doc.Pen.item u { text := o.text, kind := k, role := roleOf o.tok, trivia := o.trivia }, _, rfl,
      rfl, hu, ho.1, rfl, ho.2⟩
  let b := entryBreak short ds.length
  have he : braces short grouped (o.as k) ds c
      = if (grouped && decide (b = .soft)) = true then .group false none 0
          (o.as k ++ .all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b ++ c.as .braceClose)
        else o.as k ++ .all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b
          ++ c.as .braceClose := rfl
  have assoc : ∀ u : Pen, ((o.as k ++ .all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b
      ++ c.as .braceClose : Doc).items u) = ((o.as k ++ (.all (ds.map fun d =>
        .gap b ++ .element ++ d) ++ .gap b ++ c.as .braceClose) : Doc).items u) := fun u => by
    show (Doc.append (.append (.append _ _) _) _).items u
      = (Doc.append _ (.append (.append _ _) _)).items u
    simp only [Doc.items, List.append_assoc]
    rfl
  rw [he]
  split
  · let z : Doc := .all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b ++ c.as .braceClose
    obtain ⟨i, is, h, ht⟩ := key z { (a.items s).2 with
      groups := (a.items s).2.groups ++ [⟨false, (o.as k ++ .all (ds.map fun d =>
        .gap b ++ .element ++ d) ++ .gap b ++ c.as .braceClose : Doc).size, none, 0⟩] } (ha s)
    exact ⟨i, is, congrArg ((a.items s).1 ++ ·) ((congrArg Prod.fst (assoc _)).trans h), ht⟩
  · obtain ⟨i, is, h, ht⟩ := key (.all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b
      ++ c.as .braceClose) (a.items s).2 (ha s)
    exact ⟨i, is, congrArg ((a.items s).1 ++ ·) ((congrArg Prod.fst (assoc _)).trans h), ht⟩

/-- **A block after an `else` opens on the line where the expression before the `else` ends**
(syntax.format.braces): the row is that of the expression `a`, and then the `else` and the `{`,
which `render_stuck` writes on the line of `a`'s last token. `catch_brace` says it of the braces
around the arms of a `catch`.

Missing from syntax.format.braces: the block that is the body of a `catch`'s one arm, and the level
of the lines inside. -/
theorem else_brace {ks inner : List Kid} {n m : Name} {t : Term} {a : Form} {w o c : Word}
    (he : ends? ks = some (o, inner, c)) (ha : a.doc.Ends) (hw : w.Plain) (ho : o.Plain) (s : Pen) :
    ∃ (u : Pen) (i j : Item) (is : List Item),
      ((fallback [.node n a, .leaf t w, .node m (block ks)]).doc.items s).1
          = (a.doc.items u).1 ++ i :: j :: is
        ∧ i.token.text = w.text ∧ j.token.text = o.text ∧ i.Stuck ∧ j.Stuck := by
  have hb : (block ks).shape.fallback = some (braces true true (o.as .brace)
      ((forms inner).mapIdx fun i f => if i = 0 then f.doc else f.shape.wrapped.getD f.doc) c) := by
    unfold block
    rw [he]
  unfold fallback
  simp only [hb]
  generalize (forms inner).mapIdx _ = ds
  let g : Group := ⟨false, (a.doc ++ w.as .spaced ++ braces true true (o.as .brace) ds c).size,
    some (a.doc.size + 1), 0⟩
  let u : Pen := { s with groups := s.groups ++ [g] }
  obtain ⟨i, hi, hit, his⟩ := word_stuck ha hw .spaced u
  obtain ⟨j, is, hj, hjt, hjs⟩ := braces_stuck (a := a.doc ++ w.as .spaced) ends_word ho (c := c)
    .brace true true ds u
  exact ⟨u, i, j, is, by
    show ((a.doc ++ w.as .spaced ++ braces true true (o.as .brace) ds c).items u).1 = _
    rw [hj, hi, List.append_assoc]
    rfl, hit, hjt, his, hjs⟩

/-- The braces around the arms of a `catch` open on the line where the expression before the `catch`
ends. -/
theorem catch_brace {arms inner : List Kid} {t : Term} {k w o c : Word} {e : Form}
    (hs : arms.span (fun k => !(k.isPunct .lbrace || k.is .armsBrace)) = ([], arms))
    (ha : ends? arms = some (o, inner, c)) (hn : 2 ≤ arms.length) (he : e.doc.Ends) (hw : w.Plain)
    (ho : o.Plain) (s : Pen) :
    ∃ (u : Pen) (i j : Item) (is : List Item), ((tryForm k e (.leaf t w :: arms)).items s).1
          = ((k.as .spaced ++ e.doc).items u).1 ++ i :: j :: is
        ∧ i.token.text = w.text ∧ j.token.text = o.text ∧ i.Stuck ∧ j.Stuck := by
  have hd : (k.as .spaced ++ e.doc).Ends := fun s => he _
  have hr : withArms false row arms
      = row [] ++ braces false true (o.as .brace) ((forms inner).map (·.doc)) c := by
    unfold withArms
    rw [hs]
    simp only [ha]
    rfl
  have ht : tryForm k e (.leaf t w :: arms) = .group false none 0
      (k.as .spaced ++ e.doc ++ w.as .spaced ++ withArms false row arms) := by
    unfold tryForm
    split
    · rename_i h
      cases h
      simp at hn
    · rename_i h
      cases h
      rfl
    · rename_i h
      exact absurd rfl (h _ _ _)
  rw [ht, hr]
  generalize (forms inner).map _ = ds
  let x : Doc := k.as .spaced ++ e.doc ++ w.as .spaced
  let g : Group := ⟨false, (x ++ (row [] ++ braces false true (o.as .brace) ds c)).size, none, 0⟩
  let u : Pen := { s with groups := s.groups ++ [g] }
  obtain ⟨i, hi, hit, his⟩ := word_stuck hd hw .spaced u
  obtain ⟨j, is, hj, hjt, hjs⟩ := braces_stuck (a := x) ends_word ho (c := c) .brace false true ds u
  exact ⟨u, i, j, is, by
    show ((x ++ braces false true (o.as .brace) ds c).items u).1 = _
    rw [hj, hi, List.append_assoc]
    rfl, hit, hjt, his, hjs⟩

end Stilt.Format
