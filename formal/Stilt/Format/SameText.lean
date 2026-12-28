import Stilt.Format.Walk
import Stilt.Grammar.Map

/-!
# What the canonical text depends on

`format_same` compares two sources with one tree, one that keeps their parentheses. Where their
tokens stand doesn't matter: they have one canonical text if they have the same comments and blank
lines, write their literals in the same way, and have the same text where text is copied.
-/

namespace Stilt.Format

open Stilt.Lexical Stilt.Grammar

/-- A token of a tree without where it stands. -/
def placeless (u : Seen) : Seen := { u with offset := 0, line := 0 }

/-- A token of a source, as it is written, with the comments and the blank lines before it, but
without where it stands. -/
def Mark.placeless (m : Mark) : Mark := { m with offset := 0, before := [] }

/-- The runs that are copied from the source are the same in two trees of words: the groups of the
macros' uses, and the string literals that are kept whole. -/
def SameCopies : Forest Term Name Word → Forest Term Name Word → Prop
  | .leaf t v r, .leaf _ w s => (t = .token ∨ t = .str → v.text = w.text) ∧ SameCopies r s
  | .node _ k r, .node _ l s => SameCopies k l ∧ SameCopies r s
  | _, _ => True

theorem word_same {m n : Mark} (h : m.placeless = n.placeless) (t : Tok) {a b : Option Mark}
    (hn : a.map Mark.placeless = b.map Mark.placeless) : m.word t a = n.word t b := by
  have ha : (a.any fun n => n.apart && n.number) = b.any fun n => n.apart && n.number := by
    cases a <;> cases b <;> simp_all [Mark.placeless]
  simp only [Mark.placeless, Mark.mk.injEq] at h
  simp [Mark.word, ha, h]

theorem docs_same (t : Tok) (r : Forest Term Name Word) : ∀ {ms ns : List Mark},
    ms.map Mark.placeless = ns.map Mark.placeless →
      ms.foldr (fun m r => .leaf .doc (m.word t none) r) r
        = ns.foldr (fun m r => .leaf .doc (m.word t none) r) r
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | m :: ms, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.foldr_cons, List.foldr_cons, docs_same t r h.2, word_same h.1 t rfl]

theorem needsLines_map (h : Seen → Seen) (f : Forest Term Name Seen) :
    needsLines (f.map h) = needsLines f := by
  induction f with
  | nil => rfl
  | leaf t u r ih => simp [Forest.map, needsLines, ih]
  | node n k r ihk ihr => simp [Forest.map, needsLines, ihk, ihr]

theorem upToTail_map (h : Seen → Seen) (f : Forest Term Name Seen) :
    upToTail (f.map h) = (upToTail f).map (Forest.map h) := by
  induction f with
  | nil => rfl
  | leaf t u r ih =>
    simp only [Forest.map, upToTail, ih]
    split
    · rfl
    · cases upToTail r <;> rfl
  | node n k r _ ih =>
    simp only [Forest.map, upToTail, ih]
    cases upToTail r <;> rfl

theorem takesIn_placeless (f : Forest Term Name Seen) :
    takesIn (f.map placeless) = takesIn f := by
  simp only [takesIn, Forest.yield_map, List.map_map]
  rfl

/-- Whether a string literal is copied, and how far, doesn't depend on where its tokens stand. -/
theorem verbatim_same (t : Term) {r s : Forest Term Name Seen}
    (h : r.map placeless = s.map placeless) : verbatim t r = verbatim t s := by
  have key (f : Forest Term Name Seen) : verbatim t (f.map placeless) = verbatim t f := by
    unfold verbatim
    split
    · rw [upToTail_map]
      cases upToTail f with
      | none => rfl
      | some g => simp [needsLines_map, takesIn_placeless]
    · rfl
  rw [← key r, h, key s]

theorem groupWord_same {cs ds : Text} : ∀ {ms ns : List Mark},
    ms.map Mark.placeless = ns.map Mark.placeless →
      (groupWord cs ms).text = (groupWord ds ns).text → groupWord cs ms = groupWord ds ns
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | m :: ms, n :: ns, h, ht => by
    simp only [List.map_cons, List.cons.injEq, Mark.placeless, Mark.mk.injEq] at h
    obtain ⟨⟨-, -, -, htr, -, -⟩, -⟩ := h
    simp only [groupWord] at ht ⊢
    rw [ht, htr]

theorem copies_docs (t : Tok) {r s : Forest Term Name Word} : ∀ {ms ns : List Mark},
    ms.length = ns.length →
      SameCopies (ms.foldr (fun m r => .leaf .doc (m.word t none) r) r)
        (ns.foldr (fun m r => .leaf .doc (m.word t none) r) s) → SameCopies r s
  | [], [], _, h => h
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | _ :: ms, _ :: ns, h, hs => copies_docs t (by simpa using h) hs.2

/-- `dress_same` for a tree that begins with a token, given it for the rest. -/
theorem leaf_same {cs ds : Text} {t : Term} {u v : Seen} {r s : Forest Term Name Seen}
    (ih : ∀ {skip : Bool} {ms ns : List Mark}, ms.map Mark.placeless = ns.map Mark.placeless →
      SameCopies (dress cs skip r ms).1 (dress ds skip s ns).1 →
        (dress cs skip r ms).1 = (dress ds skip s ns).1
          ∧ (dress cs skip r ms).2.map Mark.placeless = (dress ds skip s ns).2.map Mark.placeless)
    (huv : placeless u = placeless v) (hrs : r.map placeless = s.map placeless)
    {ms ns : List Mark} (hm : ms.map Mark.placeless = ns.map Mark.placeless)
    (hc : SameCopies (dress cs false (.leaf t u r) ms).1 (dress ds false (.leaf t v s) ns).1) :
    (dress cs false (.leaf t u r) ms).1 = (dress ds false (.leaf t v s) ns).1
      ∧ (dress cs false (.leaf t u r) ms).2.map Mark.placeless
        = (dress ds false (.leaf t v s) ns).2.map Mark.placeless := by
  have hv : verbatim t s = verbatim t r := (verbatim_same t hrs).symm
  simp only [placeless, Seen.mk.injEq] at huv
  obtain ⟨hcl, ht, -, -, hd⟩ := huv
  unfold dress at hc ⊢
  simp only [isDoc, hv, ← hcl, ← ht, ← hd] at hc ⊢
  split
  · rename_i h
    simp only [h, ite_true] at hc
    have hk : (ms.take u.docs.length).map Mark.placeless
        = (ns.take u.docs.length).map Mark.placeless := by
      rw [List.map_take, List.map_take, hm]
    have := ih (by rw [List.map_drop, List.map_drop, hm])
      (copies_docs _ (by simpa using congrArg List.length hk) hc)
    refine ⟨?_, this.2⟩
    simp only [this.1]
    exact docs_same _ _ hk
  · rename_i h
    simp only [h] at hc
    split
    · rename_i h'
      simp only [h', ite_true] at hc
      have := ih hm hc.2
      exact ⟨by simp only [this.1], this.2⟩
    · rename_i h'
      simp only [h', ite_false] at hc
      cases ms with
      | nil =>
        cases ns with
        | nil => exact ⟨rfl, rfl⟩
        | cons n ns => cases hm
      | cons m ms =>
        cases ns with
        | nil => cases hm
        | cons n ns =>
          simp only [List.map_cons, List.cons.injEq] at hm
          have htx : m.text = n.text := (Mark.mk.inj hm.1).2.1
          have htr : m.trivia = n.trivia := (Mark.mk.inj hm.1).2.2.2.1
          simp only [← htx] at hc ⊢
          split
          · rename_i hh
            simp only [hh, and_self, ite_true] at hc
            have hw : ({ m with text := ['>'] } : Mark).placeless
                = ({ n with text := ['>'] } : Mark).placeless := by
              have := hm.1
              simp only [Mark.placeless, Mark.mk.injEq] at this ⊢
              simp [this]
            have hh : ({ m with text := ['>'], before := [], trivia := {} } : Mark).placeless
                = ({ n with text := ['>'], before := [], trivia := {} } : Mark).placeless := by
              have := hm.1
              simp only [Mark.placeless, Mark.mk.injEq] at this ⊢
              simp [this]
            have := ih (ms := { m with text := ['>'], before := [], trivia := {} } :: ms)
              (ns := { n with text := ['>'], before := [], trivia := {} } :: ns)
              (by rw [List.map_cons, List.map_cons, hh, hm.2]) hc.2
            refine ⟨?_, this.2⟩
            simp only [this.1]
            exact congrArg (Forest.leaf t · _) (word_same hw _ rfl)
          · rename_i hh
            simp only [hh, ite_false] at hc
            cases hvt : verbatim t r with
            | some k =>
              simp only [hvt] at hc ⊢
              have := ih (by rw [List.map_drop, List.map_drop, hm.2]) hc.2
              have hx := hc.1 (.inr rfl)
              simp only at hx
              exact ⟨by simp only [hx, htr, this.1], this.2⟩
            | none =>
              simp only [hvt] at hc ⊢
              have := ih hm.2 hc.2
              have hn : ms.head?.map Mark.placeless = ns.head?.map Mark.placeless := by
                rw [← List.head?_map, ← List.head?_map, hm.2]
              refine ⟨?_, this.2⟩
              simp only [this.1]
              exact congrArg (Forest.leaf t · _) (word_same hm.1 _ hn)

/-- The words of two trees are the same when their tokens and the runs that are copied are, wherever
they stand. -/
theorem dress_same {cs ds : Text} (f : Forest Term Name Seen) :
    ∀ {skip : Bool} {g : Forest Term Name Seen} {ms ns : List Mark},
      f.map placeless = g.map placeless → ms.map Mark.placeless = ns.map Mark.placeless →
        SameCopies (dress cs skip f ms).1 (dress ds skip g ns).1 →
        (dress cs skip f ms).1 = (dress ds skip g ns).1
          ∧ (dress cs skip f ms).2.map Mark.placeless
            = (dress ds skip g ns).2.map Mark.placeless := by
  induction f with
  | nil =>
    intro skip g ms ns hg hm _
    cases g with
    | nil => cases skip <;> exact ⟨rfl, hm⟩
    | leaf | node => cases hg
  | leaf t u r ih =>
    intro skip g ms ns hg hm hc
    cases g with
    | nil | node => cases hg
    | leaf t' v s =>
      simp only [Forest.map, Forest.leaf.injEq] at hg
      obtain ⟨rfl, huv, hrs⟩ := hg
      cases skip with
      | true => exact ih hrs hm hc
      | false => exact leaf_same (fun hm => ih hrs hm) huv hrs hm hc
  | node n k r ihk ihr =>
    intro skip g ms ns hg hm hc
    cases g with
    | nil | leaf => cases hg
    | node n' k' r' =>
      simp only [Forest.map, Forest.node.injEq] at hg
      obtain ⟨rfl, hk, hr⟩ := hg
      cases skip with
      | true =>
        have := ihr (skip := true) hr hm hc
        exact this
      | false =>
        have hn : takesIn k = takesIn k' := by
          rw [← takesIn_placeless k, hk, takesIn_placeless]
        unfold dress at hc ⊢
        split
        · rename_i h
          simp only [h, ite_true] at hc
          rw [← hn] at hc ⊢
          have h2 := ihr hr (by rw [List.map_drop, List.map_drop, hm]) hc.2
          have h1 := groupWord_same (by rw [List.map_take, List.map_take, hm])
            (hc.1.1 (.inl rfl))
          exact ⟨by simp only [h1, h2.1], h2.2⟩
        · rename_i h
          simp only [h, ite_false] at hc
          have h1 := ihk hk hm hc.1
          have h2 := ihr hr h1.2 hc.2
          exact ⟨by simp only [h1.1, h2.1], h2.2⟩

/-- **What the canonical text depends on** (syntax.format). Two sources have one text when they have
one tree, which here has the source's parentheses and its optional parts, and agree in the comments
and the blank lines before each token and after the last, in how each token is written, in whether a
number stands apart from the token before it, and in the runs that are copied: the groups of the
macros' uses, and the strings that are kept whole. Nothing is asked of where their lines break.

Missing from syntax.format: two sources with one tree form whose trees differ here in what is
written one way: a field that is punned or not, a last comma, and the commas between arms. -/
theorem format_same {cs ds : Text} {f g : Forest Term Name Seen} (hf : parseFile cs = .tree f)
    (hg : parseFile ds = .tree g) (ht : f.map placeless = g.map placeless)
    (hm : (marksOf cs).1.map Mark.placeless = (marksOf ds).1.map Mark.placeless)
    (hl : (marksOf cs).2.trivia = (marksOf ds).2.trivia)
    (hc : SameCopies (dress cs false f (marksOf cs).1).1 (dress ds false g (marksOf ds).1).1) :
    format cs = format ds := by
  have := dress_same (cs := cs) (ds := ds) f ht hm hc
  unfold format
  rw [hf, hg]
  simp only
  generalize dress cs false f (marksOf cs).1 = a at this
  generalize dress ds false g (marksOf ds).1 = b at this
  obtain ⟨a, ms⟩ := a
  obtain ⟨b, ns⟩ := b
  obtain ⟨rfl, hn⟩ := this
  cases ms <;> cases ns <;> simp_all

end Stilt.Format
