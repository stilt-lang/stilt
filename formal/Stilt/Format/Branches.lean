import Stilt.Format.Constructs

/-!
# The gaps of a group's own

`Own d x` says that `d` comes after a gap of `x` that is in no group of `x`. When `x` is laid out as
one group and the group breaks, `d` begins a line (`own_breaks`). So the branches of an `if` with an
`else`, which have no groups of their own, are all on one line or each on lines of its own
(`if_breaks`), and the `without` clause of a signature that doesn't fit with it begins a line
(`limits_break`).
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-! ## The groups of a row -/

/-- The groups that begin in a row end in it, but for `gs`, which are open where it begins. -/
def Inside (gs : List Group) : List Item → Prop
  | [] => True
  | i :: is => (∃ own, i.groups = gs ++ own ∧ ∀ g ∈ own, g.size ≤ is.length + 1) ∧ Nested is

theorem Inside.nested {gs : List Group} {is : List Item} (h : Inside gs is)
    (hg : ∀ g ∈ gs, g.size = 0) : Nested is := by
  cases is with
  | nil => trivial
  | cons i is =>
    obtain ⟨⟨own, he, ho⟩, hn⟩ := h
    refine ⟨fun g hm => ?_, hn⟩
    rw [he] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rw [hg g hm]; omega
    · exact ho g hm

theorem nested_append {is js : List Item} (hi : Nested is) (hj : Nested js) :
    Nested (is ++ js) := by
  induction is with
  | nil => exact hj
  | cons i is ih =>
    refine ⟨fun g hg => ?_, ih hi.2⟩
    have := hi.1 g hg
    show g.size ≤ (is ++ js).length + 1
    rw [List.length_append]
    omega

theorem Inside.append {gs : List Group} {i : Item} {is js : List Item}
    (h : Inside gs (i :: is)) (hj : Nested js) : Inside gs (i :: is ++ js) := by
  obtain ⟨⟨own, he, ho⟩, hn⟩ := h
  refine ⟨⟨own, he, fun g hg => ?_⟩, nested_append hn hj⟩
  have := ho g hg
  show g.size ≤ (is ++ js).length + 1
  rw [List.length_append]
  omega

theorem Doc.items_length (d : Doc) (s : Pen) : (d.items s).1.length = d.size := by
  rw [d.size_eq, ← d.items_tokens s, List.length_map]

/-- The groups of a `Doc` end in its row. The next token takes those that hold no token. -/
theorem Doc.items_inside (d : Doc) : ∀ s : Pen, Inside s.groups (d.items s).1
    ∧ ((d.items s).1 = [] → ∃ own, (d.items s).2.groups = s.groups ++ own ∧ ∀ g ∈ own, g.size = 0)
    ∧ ((d.items s).1 ≠ [] → ∀ g ∈ (d.items s).2.groups, g.size = 0) := by
  induction d with
  | nil | gap _ | element =>
    exact fun s => ⟨trivial, fun _ => ⟨[], by simp [items], nofun⟩, fun h => absurd rfl h⟩
  | tok p =>
    intro s
    exact ⟨⟨⟨[], by simp [Pen.item], nofun⟩, trivial⟩, fun h => by simp [items] at h,
      fun _ => nofun⟩
  | append a b iha ihb =>
    intro s
    obtain ⟨ha, ha0, ha1⟩ := iha s
    obtain ⟨hb, hb0, hb1⟩ := ihb (a.items s).2
    simp only [items]
    cases he : (a.items s).1 with
    | nil =>
      obtain ⟨own, ho, hz⟩ := ha0 he
      rw [ho] at hb hb0
      rw [List.nil_append]
      refine ⟨?_, fun h => ?_, hb1⟩
      · cases hbi : (b.items (a.items s).2).1 with
        | nil => trivial
        | cons j js =>
          rw [hbi] at hb
          obtain ⟨⟨own', ho', hs'⟩, hn⟩ := hb
          refine ⟨⟨own ++ own', by rw [ho', List.append_assoc], fun g hg => ?_⟩, hn⟩
          rcases List.mem_append.1 hg with hg | hg
          · rw [hz g hg]; omega
          · exact hs' g hg
      · obtain ⟨own', ho', hz'⟩ := hb0 h
        refine ⟨own ++ own', by rw [ho', List.append_assoc], fun g hg => ?_⟩
        rcases List.mem_append.1 hg with hg | hg
        · exact hz g hg
        · exact hz' g hg
    | cons j js =>
      have h1 := ha1 (by simp [he])
      rw [he] at ha
      refine ⟨ha.append (hb.nested h1), fun h => by simp at h, fun _ => ?_⟩
      cases hbi : (b.items (a.items s).2).1 with
      | nil =>
        obtain ⟨own, ho, hz⟩ := hb0 hbi
        rw [ho]
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact h1 g hg
        · exact hz g hg
      | cons k ks => exact hb1 (by simp [hbi])
  | flat d ih => exact fun s => ih { s with flat := true }
  | head d ih => exact fun s => ih { s with deep := some 0 }
  | group owned hug tied d ih =>
    intro s
    obtain ⟨h, h0, h1⟩ := ih { s with groups := s.groups ++ [⟨owned, d.size, hug, tied⟩] }
    have hl := d.items_length { s with groups := s.groups ++ [⟨owned, d.size, hug, tied⟩] }
    simp only [items]
    refine ⟨?_, fun hn => ?_, h1⟩
    · cases hd : (d.items { s with groups := s.groups ++ [⟨owned, d.size, hug, tied⟩] }).1 with
      | nil => trivial
      | cons i is =>
        rw [hd] at h hl
        obtain ⟨⟨own, ho, hs⟩, hn⟩ := h
        refine ⟨⟨⟨owned, d.size, hug, tied⟩ :: own, by simpa using ho, fun g hg => ?_⟩, hn⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact Nat.le_of_eq hl.symm
        · exact hs g hg
    · obtain ⟨own, ho, hz⟩ := h0 hn
      refine ⟨⟨owned, d.size, hug, tied⟩ :: own, by simpa using ho, fun g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · rw [hn] at hl
        exact hl.symm
      · exact hz g hg

/-! ## Opening a group and going on in it -/

/-- The groups open after the first token of a group `g` and `run` more, when those that begin with
that token or in `run` end in it: `g` is the innermost. -/
theorem render_group {last : Trivia} {rest run : List Item} {r : Role} {s : Pos} {i : Item}
    {g : Group} {own : List Group} {l : Layout} (hg : i.groups = g :: own)
    (ho : ∀ h ∈ own, h.size ≤ run.length + 1) (hn : Nested run) (hs : run.length + 1 < g.size)
    (hl : ∀ j, (i :: run).getLast? = some j → j.token.mayGo = false)
    (h : layoutOf s (breaks s i (run ++ rest)) g (i :: (run ++ rest)) = l) :
    ∃ (a : Text) (r' : Role) (t : Pos), render last (some r) s (i :: run ++ rest)
        = a ++ render last (some r') t rest
      ∧ t.opened = (⟨l, run.length + 1, g⟩ :: s.opened.map (Opened.later (run.length + 1))) := by
  have key : ∀ (u : Pos) (inner : List Opened),
      u.opened = inner ++ ⟨l, 1, g⟩ :: s.opened.map (Opened.later 1) →
      (∀ o ∈ inner, o.group.size ≤ o.before + run.length) → (run = [] → inner = []) →
        ∃ (a : Text) (r' : Role) (t : Pos), render last (some i.token.role) u (run ++ rest)
            = a ++ render last (some r') t rest
          ∧ t.opened
            = (⟨l, run.length + 1, g⟩ :: s.opened.map (Opened.later (run.length + 1))) := by
    intro u inner hu hin hi
    obtain ⟨a, r', t, he, ht⟩ := render_through (last := last) (rest := rest) run i.token.role u
      inner hu hin (by intro o ho; cases ho; simp only; omega) hn (fun j hj => hl j (by
        cases run with
        | nil => cases hj
        | cons k ks => simpa using hj)) hi
    refine ⟨a, r', t, he, ?_⟩
    rw [ht, List.map_cons, Opened.later_later, Nat.add_comm run.length 1]
    rfl
  rw [List.cons_append, render.eq_2]
  simp only
  rw [hg]
  unfold openGroups
  rw [h]
  generalize hs1 : ({ s with opened := ⟨l, 0, g⟩ :: s.opened } : Pos) = s1
  generalize ho' : openGroups _ _ own s1 = s'
  obtain ⟨new, hnew, hsz⟩ := openGroups_stack (breaks s i (run ++ rest)) (i :: (run ++ rest)) own s1
  rw [ho', ← hs1] at hnew
  have all : ∀ o ∈ new.map (Opened.later 1), o.group.size ≤ o.before + run.length := by
    intro o hm
    obtain ⟨o', hm', rfl⟩ := List.mem_map.1 hm
    have := ho _ (hsz o' hm').2
    have := (hsz o' hm').1
    simp only [Opened.later]
    omega
  split
  · rename_i hm
    simp only [Bool.and_eq_true] at hm
    refine key _ (new.map (Opened.later 1)) ?_ all ?_
    · simp only [Pos.advance, hnew, List.map_append]
      rfl
    · rintro rfl
      rw [hl i rfl] at hm
      cases hm.1
  · generalize hgap : gapOf _ _ s' i = gap
    have hgo : gap.2.opened = s'.opened := by rw [← hgap]; exact gapOf_col.2
    obtain ⟨a, r', t, he, ht⟩ := key
      (((gap.2.past (placed gap.2.inner i.token.text)).bracket i.token.role).advance.close)
      ((new.map (Opened.later 1)).dropWhile Opened.ended)
      (by
        rw [opened_after, hgo, hnew, List.map_append]
        exact closed_stack fun o hm => by
          cases hm
          exact decide_eq_false (by simp only [Opened.later]; omega))
      (fun o hm => all o (List.dropWhile_subset _ hm)) (by
        rintro rfl
        exact dropWhile_all fun o hm => decide_eq_true (all o hm))
    exact ⟨gap.1 ++ written gap.2.level (placed gap.2.inner i.token.text) ++ a, r', t,
      by rw [he]; simp, ht⟩

/-! ## A gap of a group's own -/

/-- `d` comes after a gap of `x` that is in no group of `x`, and that breaks when its group does.
The token before the gap is one that is always written. -/
def Own (d x : Doc) : Prop :=
  ∃ (y : Doc) (b : Break) (z : Doc) (p : Token), y.tokens.getLast? = some p ∧ p.mayGo = false
    ∧ Break.soft.rank ≤ b.rank
    ∧ ∀ s, x.items s = (Doc.append (.append (.append y (.gap b)) d) z).items s

theorem Doc.items_assoc (x y z : Doc) (s : Pen) :
    (Doc.append (.append x y) z).items s = (Doc.append x (.append y z)).items s := by
  simp [items]

theorem own_gap {y d : Doc} {b : Break} {p : Token} (hp : y.tokens.getLast? = some p)
    (hm : p.mayGo = false) (hb : Break.soft.rank ≤ b.rank) : Own d (y ++ .gap b ++ d) :=
  ⟨y, b, .nil, p, hp, hm, hb, fun s => by
    show (Doc.append (.append y (.gap b)) d).items s = _
    simp [Doc.items]⟩

theorem Own.left {d x : Doc} (h : Own d x) (w : Doc) : Own d (x ++ w) := by
  obtain ⟨y, b, z, p, hp, hm, hb, he⟩ := h
  refine ⟨y, b, z ++ w, p, hp, hm, hb, fun s => ?_⟩
  show (Doc.append x w).items s = (Doc.append _ (.append z w)).items s
  rw [← Doc.items_assoc]
  simp only [Doc.items, he]

theorem Own.right {d x : Doc} (h : Own d x) (w : Doc) : Own d (w ++ x) := by
  obtain ⟨y, b, z, p, hp, hm, hb, he⟩ := h
  refine ⟨w ++ y, b, z, p, ?_, hm, hb, fun s => ?_⟩
  · show (w.tokens ++ y.tokens).getLast? = some p
    rw [List.getLast?_append, hp]
    rfl
  · show (Doc.append w x).items s
      = (Doc.append (.append (.append (.append w y) (.gap b)) d) z).items s
    simp only [Doc.items, he, List.append_assoc]
    rfl

theorem Own.all {d x : Doc} {xs : List Doc} (hx : x ∈ xs) (h : Own d x) : Own d (.all xs) := by
  induction xs with
  | nil => cases hx
  | cons w xs ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.left _
    · exact (ih hx).right _

/-- Where a row has the first token of `d`. -/
theorem Own.split {d x : Doc} (h : Own d x) {t : Token} (ht : d.tokens.head? = some t) (s : Pen)
    (hf : s.flat = false) :
    ∃ (run : List Item) (j : Item) (rest : List Item), (x.items s).1 = run ++ j :: rest
      ∧ run ≠ [] ∧ (∀ i, run.getLast? = some i → i.token.mayGo = false) ∧ j.token = t
      ∧ Break.soft.rank ≤ j.brk.rank ∧ Inside s.groups run := by
  obtain ⟨y, b, z, p, hp, hm, hb, he⟩ := h
  have hy : ((y.items s).1.map (·.token)).getLast? = some p := by rw [Doc.items_tokens, hp]
  rw [List.getLast?_map] at hy
  let u : Pen := { (y.items s).2 with brk := (y.items s).2.brk.max b }
  have hu : (y.items s).2.flat = false := by rw [Doc.items_flat, hf]
  have hh : ((d.items u).1.head?.map (·.token)) = some t := by
    rw [← List.head?_map, Doc.items_tokens, ht]
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hh
  obtain ⟨js, hjs⟩ : ∃ js, (d.items u).1 = j :: js := by
    cases hd : (d.items u).1 with
    | nil => simp [hd] at hj
    | cons k ks => rw [hd] at hj; cases hj; exact ⟨ks, rfl⟩
  have hgap : (Doc.gap b).items (y.items s).2 = ([], u) := by simp [Doc.items, u, hu]
  refine ⟨(y.items s).1, j, js ++ (z.items (d.items u).2).1, ?_, ?_, ?_, rfl, ?_,
    (y.items_inside s).1⟩
  · rw [he]
    show (y.items s).1 ++ ((Doc.gap b).items (y.items s).2).1
      ++ (d.items ((Doc.gap b).items (y.items s).2).2).1
      ++ (z.items (d.items ((Doc.gap b).items (y.items s).2).2).2).1 = _
    rw [hgap, hjs]
    simp
  · intro h
    simp [h] at hy
  · intro i hi
    rw [hi] at hy
    cases hy
    exact hm
  · exact Nat.le_trans (Nat.le_trans hb (Break.rank_max ..).2) ((d.items_first u).2 j hj).1

/-- **When a group breaks, what comes after a gap of its own begins a line.** The row of the group
is laid out from `p`. No group in it takes the gap before it, as the variants of a type do. -/
theorem own_breaks {last : Trivia} {rest : List Item} {r : Role} {p : Pos} {s : Pen} {d x : Doc}
    {hug : Option Nat} {tied : Nat} {t : Token} (h : Own d x) (ht : d.tokens.head? = some t)
    (hm : t.mayGo = false) (hf : s.flat = false) (hs : s.groups = [])
    (ho : ∀ i ∈ ((Doc.group false hug tied x).items s).1, i.groups.any (·.owned) = false)
    (hb : ∀ i is, ((Doc.group false hug tied x).items s).1 ++ rest = i :: is →
      layoutOf p (breaks p i is) ⟨false, x.size, hug, tied⟩ (i :: is) = .broken) :
    ∃ a level b, render last (some r) p (((Doc.group false hug tied x).items s).1 ++ rest)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 t.text) ++ b)) := by
  let g : Group := ⟨false, x.size, hug, tied⟩
  let u : Pen := { s with groups := s.groups ++ [g] }
  have hx : ((Doc.group false hug tied x).items s).1 = (x.items u).1 := rfl
  have hl := x.items_length u
  obtain ⟨run, j, js, he, hne, hlast, hj, hbr, hin⟩ := h.split ht u hf
  rw [hx] at ho hb ⊢
  rw [he] at ho hb hl ⊢
  obtain ⟨i, is, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨⟨own, hg, hown⟩, hn⟩ := hin
  have hg' : i.groups = g :: own := by rw [hg]; simp [u, hs]
  have hb := hb i (is ++ (j :: (js ++ rest))) (by simp)
  obtain ⟨a, r', q, hr, hq⟩ := render_group (last := last) (rest := j :: (js ++ rest)) (r := r)
    (s := p) hg' hown hn (by
      simp only [List.length_append, List.length_cons] at hl
      show is.length + 1 < x.size
      omega) hlast hb
  have hjo := ho j (by simp)
  obtain ⟨a', level, b, hz⟩ := line_begins (last := last) (r := r') (s := q) (i := j)
    (is := js ++ rest) (by
      cases hk : j.brk with
      | always => exact .inl rfl
      | soft => exact .inr ⟨rfl, by rw [hq]; rfl, hjo⟩
      | never | fill => rw [hk] at hbr; exact absurd hbr (by decide)) (hj ▸ hm)
  refine ⟨a ++ a', level, b, ?_⟩
  rw [show i :: is ++ j :: js ++ rest = i :: is ++ (j :: (js ++ rest)) by simp, hr, hz, hj]
  simp

theorem layoutOf_none {s : Pos} {outside : Bool} {g : Group} {is : List Item} (h : g.hug = none)
    (hn : layoutOf s outside g is ≠ .oneLine) : layoutOf s outside g is = .broken := by
  unfold layoutOf at hn ⊢
  simp only [h] at hn ⊢
  exact ite_eq_right fun hc => hn (ite_eq_left hc)

/-- `own_breaks` of a group that nothing holds on a line but itself: it breaks unless it goes on one
line whole. `hl` says that it doesn't. -/
theorem own_line {last : Trivia} {rest : List Item} {r : Role} {p : Pos} {s : Pen} {d x : Doc}
    {t : Token} (h : Own d x) (ht : d.tokens.head? = some t) (hm : t.mayGo = false)
    (hf : s.flat = false) (hs : s.groups = [])
    (ho : ∀ i ∈ ((Doc.group false none 0 x).items s).1, i.groups.any (·.owned) = false)
    (hl : ∀ i is g, ((Doc.group false none 0 x).items s).1 ++ rest = i :: is →
      i.groups.head? = some g → layoutOf p (breaks p i is) g (i :: is) ≠ .oneLine) :
    ∃ a level b, render last (some r) p (((Doc.group false none 0 x).items s).1 ++ rest)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 t.text) ++ b)) := by
  refine own_breaks h ht hm hf hs ho fun i is hi => ?_
  refine layoutOf_none rfl (hl i is _ hi ?_)
  let u : Pen := { s with groups := s.groups ++ [⟨false, x.size, none, 0⟩] }
  have hins := (x.items_inside u).1
  obtain ⟨run, j, js, hrow, hne, -⟩ := h.split ht u hf
  obtain ⟨k, run, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [hrow] at hins
  have hi' : (x.items u).1 ++ rest = i :: is := hi
  rw [hrow] at hi'
  cases hi'
  obtain ⟨⟨own, hg, -⟩, -⟩ := hins
  rw [hg]
  simp [u, hs]

/-! ## The branches of an `if` -/

/-- The first of the entries in braces that aren't a group comes after a gap that isn't in one. -/
theorem own_braces {o : Word} {d : Doc} {ds : List Doc} {c : Word} :
    Own (.element ++ d) (braces true false o.asBody (d :: ds) c) := by
  let b := entryBreak true (d :: ds).length
  have hb : Break.soft.rank ≤ b.rank := by
    simp only [b, entryBreak]
    split <;> decide
  refine ⟨o.asBody, b, .all (ds.map fun d => .gap b ++ .element ++ d) ++ .gap b ++ c.as .braceClose,
    { text := o.text, kind := .brace, role := .body, trivia := o.trivia }, rfl, ?_, hb, fun s => ?_⟩
  · rfl
  · show (Doc.append (.append (.append o.asBody (.append (.append (.append (.gap b) .element) d)
      (.all (ds.map fun d => .gap b ++ .element ++ d)))) (.gap b)) (c.as .braceClose)).items s
      = (Doc.append (.append (.append o.asBody (.gap b)) (.append .element d))
        (.append (.append (.all (ds.map fun d => .gap b ++ .element ++ d)) (.gap b))
          (c.as .braceClose))).items s
    simp only [Doc.items, List.append_assoc, List.nil_append, List.append_nil]

/-- **An `if` with an `else` is on one line, or each of its branches is on lines of its own**
(syntax.format.if-chains): unless the group of the whole `if` goes on one line, which it does when
the line fits (`group_on_line`), the first statement `f` of each branch begins a line. `ks'` is the
row of the branch's block, the `if`'s, an `else if`'s or the `else`'s, and `front` what comes before
the first. `block_lines` says that the others begin lines too.

Missing from syntax.format.if-chains: that the `}` of a branch begins the line on which the `else`
after it stands. -/
theorem if_breaks {last : Trivia} {rest : List Item} {r : Role} {p : Pos} {s : Pen}
    {ks front blocks ks' inner : List Kid} {n : Name} {o c : Word} {f : Form} {fs : List Form}
    {t : Token} (hk : atBlock ks = (front, blocks)) (helse : 1 < blocks.length)
    (hin : .node n (block ks') ∈ blocks) (he : ends? ks' = some (o, inner, c))
    (hfs : forms inner = f :: fs) (ht : f.doc.tokens.head? = some t)
    (hm : t.mayGo = false) (hf : s.flat = false) (hs : s.groups = [])
    (hown : ∀ i ∈ ((ifForm ks).doc.items s).1, i.groups.any (·.owned) = false)
    (hl : ∀ i is g, ((ifForm ks).doc.items s).1 ++ rest = i :: is → i.groups.head? = some g →
      layoutOf p (breaks p i is) g (i :: is) ≠ .oneLine) :
    ∃ a level b, render last (some r) p (((ifForm ks).doc.items s).1 ++ rest)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 t.text) ++ b)) := by
  let x : Doc := .head (row front) ++ .all (blocks.map fun
    | .node _ f => f.shape.branch.getD f.doc
    | k => row [k])
  have hx : (ifForm ks).doc = .group false none 0 x := by
    unfold ifForm
    rw [hk]
    simp only
    rw [ite_eq_right (by omega)]
    rfl
  have hb : (block ks').shape.branch.getD (block ks').doc = braces true false o.asBody
      (f.doc :: fs.mapIdx fun _ f => f.shape.wrapped.getD f.doc) c := by
    unfold block
    rw [he]
    simp [hfs, List.mapIdx_cons]
  have h : Own (.element ++ f.doc) x := by
    refine Own.right (.all (List.mem_map.2 ⟨_, hin, rfl⟩) ?_) _
    simp only
    rw [hb]
    exact own_braces
  have ht' : (Doc.element ++ f.doc).tokens.head? = some t := ht
  rw [hx] at hown hl ⊢
  exact own_line h ht' hm hf hs hown hl

/-! ## The limits of a signature -/

/-- **When a signature doesn't fit on one line with its `without` clause, the clause starts a line**
(syntax.format.signatures). `f` is the clause, `y` the signature before it, whose last token is one
that is always written, as a `)` or a type is, and `after` the function's body.

Missing from syntax.format.signatures: how the signature before the clause is laid out, with its
list of parameters first, a function type, and the C symbol of a foreign function. -/
theorem limits_break {last : Trivia} {rest : List Item} {r : Role} {p : Pos} {s : Pen}
    {ks after : List Kid} {σ : Split} {tied : List Kid} {f : Form} {t q : Token} {y : Doc}
    (hk : split? .lparen .rparen ks = some σ)
    (ha : tiedPart σ.after = (tied, .node .limits f :: after))
    (hy : y = row σ.before ++ (listed { kind := .tight } σ.opens σ.inner σ.closes).doc
      (row (bareBounds tied)).size ++ row (bareBounds tied))
    (hq : y.tokens.getLast? = some q) (hqm : q.mayGo = false) (ht : f.doc.tokens.head? = some t)
    (hm : t.mayGo = false) (hf : s.flat = false) (hs : s.groups = [])
    (ho : ∀ i ∈ ((Doc.group false none 0 (y ++ .gap .soft ++ f.doc)).items s).1,
      i.groups.any (·.owned) = false)
    (hl : ∀ i is g, ((signature ks).items s).1 ++ rest = i :: is → i.groups.head? = some g →
      layoutOf p (breaks p i is) g (i :: is) ≠ .oneLine) :
    ∃ a level b, render last (some r) p (((signature ks).items s).1 ++ rest)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 t.text) ++ b)) := by
  have he : signature ks = .group false none 0 (y ++ .gap .soft ++ f.doc) ++ row after := by
    unfold signature
    rw [hk]
    simp only [ha]
    rw [hy]
  have hr : ((signature ks).items s).1 ++ rest
      = ((Doc.group false none 0 (y ++ .gap .soft ++ f.doc)).items s).1
        ++ (((row after).items ((Doc.group false none 0 (y ++ .gap .soft ++ f.doc)).items s).2).1
          ++ rest) := by
    rw [he, ← List.append_assoc]
    rfl
  rw [hr] at hl ⊢
  exact own_line (own_gap hq hqm (Nat.le_refl _)) ht hm hf hs ho hl

end Stilt.Format
