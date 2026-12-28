import Stilt.Format.Broken
import Stilt.Format.Walk

/-!
# Which constructs break, and where

`Parted el b d is` says how the row `is` holds `d`: the first token of `d` comes after a gap that
breaks at least as `b` says, and it begins an element when `el` does. The theorems say it of each
construct: the arms of a `match`, the statements of a block, the members of an impl, the fields of
a record type, the elements of a list, the operands of an operator and the alternatives of a
pattern. `line_begins` says what such a gap writes when it breaks, and `forced_apart` that no group
that holds a gap that always breaks goes on one line.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

def Parted (el : Bool) (b : Break) (d : Doc) (is : List Item) : Prop :=
  ∀ t, d.tokens.head? = some t →
    ∃ i ∈ is, i.token = t ∧ b.rank ≤ i.brk.rank ∧ (el = true → i.start = .element)

/-! ## The first token of a `Doc` -/

theorem Break.rank_max (a b : Break) : a.rank ≤ (a.max b).rank ∧ b.rank ≤ (a.max b).rank := by
  cases a <;> cases b <;> decide

theorem Doc.items_flat (d : Doc) : ∀ s, (d.items s).2.flat = s.flat := by
  induction d <;> intro s <;> simp_all [items, Pen.after]

/-- What is asked of the next gap and of the next token is asked of the first token. -/
theorem Doc.items_first (d : Doc) : ∀ s : Pen,
    ((d.items s).1 = [] → s.brk.rank ≤ (d.items s).2.brk.rank
        ∧ (s.element = true → (d.items s).2.element = true))
      ∧ ∀ i, (d.items s).1.head? = some i →
        s.brk.rank ≤ i.brk.rank ∧ (s.element = true → i.start = .element) := by
  induction d with
  | nil => intro s; simp [items]
  | tok p => intro s; simp +contextual [items, Pen.item]
  | element => intro s; simp [items]
  | gap b =>
    intro s
    simp only [items]
    refine ⟨fun _ => ⟨?_, id⟩, fun i h => by cases h⟩
    split
    · exact Nat.le_refl _
    · exact (Break.rank_max ..).1
  | append a b iha ihb =>
    intro s
    have ha := iha s
    have hb := ihb (a.items s).2
    simp only [items]
    cases he : (a.items s).1 with
    | nil =>
      have ha := ha.1 he
      rw [List.nil_append]
      exact ⟨fun h => ⟨Nat.le_trans ha.1 (hb.1 h).1, fun h' => (hb.1 h).2 (ha.2 h')⟩,
        fun i h => ⟨Nat.le_trans ha.1 (hb.2 i h).1, fun h' => (hb.2 i h).2 (ha.2 h')⟩⟩
    | cons j js =>
      refine ⟨fun h => by simp at h, fun i h => ha.2 i ?_⟩
      rw [he]
      simpa using h
  | flat d ih | head d ih | group _ _ _ d ih => exact fun s => ih _

theorem parted_begin {b : Break} {d : Doc} {s : Pen} (hs : s.flat = false) :
    Parted true b d ((Doc.gap b ++ .element ++ d).items s).1 := by
  intro t ht
  let s' : Pen := { s with brk := s.brk.max b, element := true }
  have he : ((Doc.gap b ++ .element ++ d).items s).1 = (d.items s').1 := by
    show ((Doc.append (.append (.gap b) .element) d).items s).1 = _
    simp [Doc.items, hs, s']
  have hh : ((d.items s').1.head?.map (·.token)) = some t := by
    rw [← List.head?_map, Doc.items_tokens, ht]
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hh
  have := (d.items_first s').2 i hi
  exact ⟨i, he ▸ List.mem_of_mem_head? hi, rfl,
    Nat.le_trans (Break.rank_max ..).2 this.1, fun _ => this.2 rfl⟩

theorem parted_gap {b : Break} {d : Doc} {s : Pen} (hs : s.flat = false) :
    Parted false b d ((Doc.gap b ++ d).items s).1 := by
  intro t ht
  let s' : Pen := { s with brk := s.brk.max b }
  have he : ((Doc.gap b ++ d).items s).1 = (d.items s').1 := by
    show ((Doc.append (.gap b) d).items s).1 = _
    simp [Doc.items, hs, s']
  have hh : ((d.items s').1.head?.map (·.token)) = some t := by
    rw [← List.head?_map, Doc.items_tokens, ht]
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hh
  have := (d.items_first s').2 i hi
  exact ⟨i, he ▸ List.mem_of_mem_head? hi, rfl,
    Nat.le_trans (Break.rank_max ..).2 this.1, fun h => by cases h⟩

/-- `Holds el b d x`: wherever `x` is laid out, but for a row whose gaps never break, `d` is parted
in it. -/
def Holds (el : Bool) (b : Break) (d x : Doc) : Prop :=
  ∀ s : Pen, s.flat = false → Parted el b d (x.items s).1

theorem Parted.of_subset {el : Bool} {b : Break} {d : Doc} {is js : List Item}
    (h : Parted el b d is) (hs : is ⊆ js) : Parted el b d js := fun t ht =>
  let ⟨i, hi, h⟩ := h t ht
  ⟨i, hs hi, h⟩

section
variable {el : Bool} {b : Break} {d x y : Doc}

theorem Holds.left (h : Holds el b d x) : Holds el b d (x ++ y) := fun s hs =>
  (h s hs).of_subset (by show _ ⊆ ((Doc.append x y).items s).1; simp [Doc.items])

theorem Holds.right (h : Holds el b d y) : Holds el b d (x ++ y) := fun s hs =>
  (h (x.items s).2 (by rw [Doc.items_flat, hs])).of_subset
    (by show _ ⊆ ((Doc.append x y).items s).1; simp [Doc.items])

theorem Holds.group {o : Bool} {hug : Option Nat} {tied : Nat} (h : Holds el b d x) :
    Holds el b d (.group o hug tied x) := fun s hs => h { s with groups := _ } hs

theorem Holds.all {ds : List Doc} (hx : x ∈ ds) (h : Holds el b d x) : Holds el b d (.all ds) := by
  induction ds with
  | nil => cases hx
  | cons y ds ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .left h
    · exact .right (ih hx)

theorem holds_begin : Holds true b d (.gap b ++ .element ++ d) := fun _ => parted_begin

theorem holds_gap : Holds false b d (.gap b ++ d) := fun _ => parted_gap

/-- A row after others and a gap. -/
theorem holds_after : Holds false b d (x ++ .gap b ++ d) := fun s hs => by
  have he : ((x ++ .gap b ++ d).items s).1 = ((x ++ (.gap b ++ d)).items s).1 := by
    show ((Doc.append (.append x (.gap b)) d).items s).1
      = ((Doc.append x (.append (.gap b) d)).items s).1
    simp [Doc.items]
  exact he ▸ holds_gap.right (x := x) s hs

/-- A gap that may break more. -/
theorem Holds.weaken {c : Break} (h : Holds el b d x) (hc : c.rank ≤ b.rank) : Holds el c d x :=
  fun s hs t ht =>
    let ⟨i, hi, he, hb, hl⟩ := h s hs t ht
    ⟨i, hi, he, Nat.le_trans hc hb, hl⟩

end

/-! ## Gaps that always break -/

/-- A group that holds a gap which always breaks, or a comment, doesn't go on one line
(syntax.format.comments). -/
theorem forced_apart {s : Pos} {outside : Bool} {g : Group} {is : List Item} {i : Item}
    (hi : i ∈ (is.take g.size).tail) (hf : i.forced = true) :
    layoutOf s outside g is ≠ .oneLine := by
  intro h
  cases is with
  | nil => simp at hi
  | cons j js =>
    have := (layoutOf_fits h).1
    simp only [runFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    have := this.1 i (by
      split
      · exact List.mem_of_mem_tail hi
      · exact hi)
    rw [hf] at this
    cases this

theorem forced_of_always {i : Item} (h : Break.always.rank ≤ i.brk.rank) : i.forced = true := by
  cases hb : i.brk <;> simp_all [Break.rank, Item.forced]

/-! ## Constructs in braces -/

/-- How the gaps of `n` entries in braces break. -/
def entryBreak (short : Bool) (n : Nat) : Break :=
  if n = 0 ∨ short ∧ n = 1 then .soft else .always

/-- Each entry in braces is parted from the others. -/
theorem holds_braces {short grouped : Bool} {o d : Doc} {ds : List Doc} {c : Word} (hd : d ∈ ds) :
    Holds true (entryBreak short ds.length) d (braces short grouped o ds c) := by
  have inner : Holds true (entryBreak short ds.length) d
      (o ++ .all (ds.map fun d => .gap (entryBreak short ds.length) ++ .element ++ d)
        ++ .gap (entryBreak short ds.length) ++ c.as .braceClose) :=
    .left (.left (.right (.all (List.mem_map.2 ⟨d, hd, rfl⟩) holds_begin)))
  have he : braces short grouped o ds c
      = if (grouped && decide (entryBreak short ds.length = .soft)) = true then .group false none 0
          (o ++ .all (ds.map fun d => .gap (entryBreak short ds.length) ++ .element ++ d)
            ++ .gap (entryBreak short ds.length) ++ c.as .braceClose)
        else o ++ .all (ds.map fun d => .gap (entryBreak short ds.length) ++ .element ++ d)
          ++ .gap (entryBreak short ds.length) ++ c.as .braceClose := rfl
  rw [he]
  split
  · exact .group inner
  · exact inner

theorem entryBreak_long {n : Nat} (h : n ≠ 0) : entryBreak false n = .always := by
  simp [entryBreak, h]

/-- The arms of a form that has some in braces. -/
theorem holds_arms {body : Bool} {head : List Kid → Doc} {ks front rest inner : List Kid}
    {o c : Word} {f : Form}
    (hs : ks.span (fun k => !(k.isPunct .lbrace || k.is .armsBrace)) = (front, rest))
    (he : ends? rest = some (o, inner, c)) (hf : f ∈ forms inner) :
    Holds true .always f.doc (withArms body head ks) := by
  unfold withArms
  rw [hs]
  simp only [he]
  have hd := List.mem_map_of_mem (f := (·.doc)) hf
  have := holds_braces (short := false) (grouped := true)
    (o := if body then o.asBody else o.as .brace) (c := c) hd
  rw [entryBreak_long (by intro h; rw [List.length_eq_zero_iff.1 h] at hd; cases hd)] at this
  exact .right this

/-- **The arms of a `match` are written one per line, so nothing that holds one is on one line**
(syntax.format.arms): each comes after a gap that always breaks. `holds_arms` says it of the arms of
a `catch` too. -/
theorem match_arms {ks front rest inner : List Kid} {o c : Word} {f : Form}
    (hs : ks.span (fun k => !(k.isPunct .lbrace || k.is .armsBrace)) = (front, rest))
    (he : ends? rest = some (o, inner, c)) (hf : f ∈ forms inner) :
    Holds true .always f.doc (matchForm ks) := holds_arms hs he hf

/-- **A block of two statements or more has one per line** (syntax.format.short-blocks). -/
theorem block_statements {ks inner : List Kid} {o c : Word} {d : Doc}
    (he : ends? ks = some (o, inner, c)) (hn : 2 ≤ (forms inner).length)
    (hd : d ∈ (forms inner).mapIdx fun i f => if i = 0 then f.doc else f.shape.wrapped.getD f.doc) :
    Holds true .always d (block ks).doc := by
  unfold block
  rw [he]
  have := holds_braces (short := true) (grouped := true) (o := o.asBody) (c := c) hd
  rwa [show entryBreak true _ = .always by
    simp only [entryBreak, List.length_mapIdx]; rw [ite_eq_right]; omega] at this

/-- Entries in braces, each on a line of its own, and nothing but the line breaks between them. -/
def onLines (o : Doc) (ds : List Doc) (c : Word) : Doc :=
  o ++ .all (ds.map fun d => .gap .always ++ .element ++ d) ++ .gap .always ++ c.as .braceClose

theorem braces_long {short grouped : Bool} {o : Doc} {ds : List Doc} {c : Word}
    (h : entryBreak short ds.length = .always) : braces short grouped o ds c = onLines o ds c := by
  have he : braces short grouped o ds c
      = if (grouped && decide (entryBreak short ds.length = .soft)) = true then .group false none 0
          (o ++ .all (ds.map fun d => .gap (entryBreak short ds.length) ++ .element ++ d)
            ++ .gap (entryBreak short ds.length) ++ c.as .braceClose)
        else o ++ .all (ds.map fun d => .gap (entryBreak short ds.length) ++ .element ++ d)
          ++ .gap (entryBreak short ds.length) ++ c.as .braceClose := rfl
  rw [he, h]
  simp [onLines]

/-- **Every statement of a block ends its line, and no `;` is written between two**
(syntax.format.separators): a block of two statements or more is its braces, and its statements with
a gap that always breaks before each and before the `}`. `forms` leaves out the separators of the
source. `arms_lines` says it of arms, and of the commas between them.

Missing from syntax.format.separators: a macro's declaration, where a `;` ends a line on which a
line break wouldn't separate (macros.formatting). -/
theorem block_lines {ks inner : List Kid} {o c : Word}
    (he : ends? ks = some (o, inner, c)) (hn : 2 ≤ (forms inner).length) :
    (block ks).doc = onLines o.asBody
      ((forms inner).mapIdx fun i f => if i = 0 then f.doc else f.shape.wrapped.getD f.doc) c := by
  unfold block
  rw [he]
  refine braces_long ?_
  simp only [entryBreak, List.length_mapIdx]
  rw [ite_eq_right]
  omega

/-- Every arm of a `match` ends its line, and no comma is written between two. -/
theorem arms_lines {ks front rest inner : List Kid} {o c : Word}
    (hs : ks.span (fun k => !(k.isPunct .lbrace || k.is .armsBrace)) = (front, rest))
    (he : ends? rest = some (o, inner, c)) (hn : forms inner ≠ []) :
    matchForm ks = .head (row front) ++ onLines o.asBody ((forms inner).map (·.doc)) c := by
  unfold matchForm withArms
  rw [hs]
  simp only [he]
  refine congrArg _ (braces_long (entryBreak_long ?_))
  simpa using hn

/-- **A block of one statement is a group**, which goes on one line when the whole line fits
(syntax.format.short-blocks): its gaps, after the `{` and before the `}`, break only when it
doesn't. -/
theorem block_short {ks inner : List Kid} {o c : Word} {f : Form}
    (he : ends? ks = some (o, inner, c)) (hf : forms inner = [f]) :
    (block ks).doc = .group false none 0
      (o.asBody ++ .all [.gap .soft ++ .element ++ f.doc] ++ .gap .soft ++ c.as .braceClose) := by
  unfold block
  rw [he]
  simp [hf, braces]

/-- The members of an impl, a trait or an effect are on lines of their own. -/
theorem members_parted {ks front rest inner : List Kid} {o c : Word} {f : Form}
    (hs : ks.span (!·.isPunct .lbrace) = (front, rest)) (he : ends? rest = some (o, inner, c))
    (hf : f ∈ forms inner) : Holds true .always f.doc (withMembers ks) := by
  unfold withMembers
  rw [hs]
  simp only [he]
  have hd := List.mem_map_of_mem (f := (·.doc)) hf
  have := holds_braces (short := false) (grouped := true) (o := o.asBody) (c := c) hd
  rw [entryBreak_long (by intro h; rw [List.length_eq_zero_iff.1 h] at hd; cases hd)] at this
  exact .right this

/-! ## Constructs that break when they don't fit -/

/-- **The fields of a record type** are in one group, which breaks before each of them when the
declaration doesn't fit (syntax.format.type-declarations). -/
theorem record_fields {o c : Word} {inner : List Kid} {e : List Kid × Option Word}
    (he : e ∈ elements inner) :
    Holds true .soft (.flat (row e.1)) (recordFields o inner c) := by
  unfold recordFields
  refine .group (.left (.left (.right ?_)))
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
  refine .all (List.mem_mapIdx.2 ⟨n, hn, rfl⟩) ?_
  exact .left holds_begin

/-- Each element of a list comes after a gap: one that breaks when the list doesn't fit
(syntax.format.line-width), or, in a list of literals, one that breaks when the element doesn't fit
on the rest of the line (syntax.format.literal-lists).

Missing from syntax.format.literal-lists: that each line then holds as many elements as fit, which
`breaks` decides for one element at a time, which lists are laid out so (`onlyLiterals`), and the
lines of the brackets. -/
theorem list_elements {st : Style} {gap : Break} {restLast : Bool}
    {e : List Kid × Option Word} : ∀ {es : List (List Kid × Option Word)} {first : Bool} {n : Nat},
      e ∈ es → Holds true gap (row e.1) (listElements st gap restLast first n es).1
  | [], _, _, h => by cases h
  | e' :: es, first, n, h => by
    unfold listElements
    simp only
    rcases List.mem_cons.1 h with rfl | h
    · refine .left (.left ?_)
      refine Holds.weaken (b := if first && gap = .fill then .soft else gap) holds_begin ?_
      split
      · rename_i hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        rw [hg.2]; decide
      · exact Nat.le_refl _
    · exact .right (list_elements h)

/-- **A pattern breaks before each `|`** (syntax.format.line-width). -/
theorem pattern_alternatives {ks : List Kid} {w : Word} (hk : .leaf (.punct .pipe) w ∈ ks)
    (hn : 2 ≤ ks.length) :
    Holds false .soft (row [.leaf (.punct .pipe) w]) (pattern ks).doc := by
  unfold pattern
  split
  · simp at hn
  · refine .group (.all (List.mem_map.2 ⟨_, hk, ?_⟩) holds_gap)
    simp [Kid.isPunct, Kid.is]

/-- **A binary expression breaks after each operator** (syntax.format.line-width), but for a `>` or
a `>>`, which would end the statement at the end of a line. -/
theorem operator_operands {w : Word} {f : Form}
    (hw : ¬(w.text.head? = some '>' ∧ w.text ≠ ['>', '='])) :
    ∀ {os : List (Word × Form)} {left : Doc} {last : Option Text}, (w, f) ∈ os →
      Holds false .soft f.doc (chain left last os) := by
  have keep : ∀ {d x : Doc} (os : List (Word × Form)) (last : Option Text),
      Holds false .soft d x → Holds false .soft d (chain x last os) := by
    intro d x os
    induction os generalizing x with
    | nil => exact fun _ h => .group h
    | cons o os ih =>
      intro last h
      unfold chain
      refine ih _ (.left (.left (.left ?_)))
      split
      · exact h
      · exact .group h
  intro os
  induction os with
  | nil => exact fun h => by cases h
  | cons o os ih =>
    intro left last h
    unfold chain
    rcases List.mem_cons.1 h with rfl | h
    · refine keep _ _ ?_
      simp only [hw, ite_false]
      exact holds_after
    · exact ih h

end Stilt.Format
