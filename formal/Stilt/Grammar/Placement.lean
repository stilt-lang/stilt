import Stilt.Grammar.ClassSets
import Stilt.Grammar.Parser
import Stilt.Grammar.Viable

/-!
# Where doc comments can stand

`docs_placed` is about every tree of the grammar: the token of a run of doc comments
is directly before a token that begins a declaration. A run that isn't has a class
that no terminal stands for, so the file has an error there.
-/

namespace Stilt.Grammar

variable {T N A : Type} [DecidableEq T] [DecidableEq N]
variable {g : Grammar T N} {cls : A → Nat}

/-- The first token of a row of trees begins a symbol that can come next. -/
theorem Grammar.Canon.first_token (hn : ∀ n, (g.rhs n).nullable = false) {p : Point T N}
    {f : Forest T N A} {rest : List A} {a : A} {v : List A} (h : g.Canon cls p f rest)
    (hy : f.yield = a :: v) : ∃ s ∈ p.heads, (g.begins s).testBit (cls a) := by
  cases h with
  | nil _ _ => cases hy
  | leaf ht _ =>
    cases hy
    exact ⟨_, ht.1, ht.2.1⟩
  | @node _ n kids f _ ht hk _ =>
    obtain ⟨b, w, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hn)
    rw [Forest.yield, hb] at hy
    cases hy
    have := ht a (by rw [hb]; rfl)
    exact ⟨_, this.1, this.2.1⟩

/-- When every terminal of class `c` is followed inside its production by a token of `next`, so is
every token of class `c`. -/
theorem Grammar.Canon.followed (hn : ∀ n, (g.rhs n).nullable = false) {c next : Nat}
    (hc : ∀ m p, g.Reach m p → ∀ t, .term t ∈ p.heads → (g.mask t).testBit c →
      (p.next (.term t)).nullable = false
        ∧ ∀ s ∈ (p.next (.term t)).heads, ∀ x, (g.begins s).testBit x → next.testBit x)
    {m : N} {p : Point T N} {f : Forest T N A} {rest : List A} (h : g.Canon cls p f rest)
    (hp : g.Reach m p) : ∀ {u v : List A} {d : A}, f.yield = u ++ d :: v → cls d = c →
      ∃ e w, v = e :: w ∧ next.testBit (cls e) := by
  induction h generalizing m with
  | nil _ _ => intro u v d hy; cases u <;> cases hy
  | @leaf p t a f rest ht hf ih =>
    intro u v d hy hd
    cases u with
    | nil =>
      cases hy
      obtain ⟨h₁, h₂⟩ := hc m p hp t ht.1 (hd ▸ ht.2.1)
      cases hv : f.yield with
      | nil => rw [hf.nullable_of_yield hn hv] at h₁; cases h₁
      | cons e w =>
        obtain ⟨s, hs, hb⟩ := hf.first_token hn hv
        exact ⟨e, w, rfl, h₂ s hs _ hb⟩
    | cons b u =>
      simp only [Forest.yield, List.cons_append, List.cons.injEq] at hy
      exact ih (hp.step ht.1) hy.2 hd
  | @node p n kids f rest ht hk _ ihk ihf =>
    intro u v d hy hd
    obtain ⟨b, w, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hn)
    have hm := (ht b (by rw [hb]; rfl)).1
    rcases List.append_eq_append_iff.1 (show kids.yield ++ f.yield = u ++ d :: v from hy) with
      ⟨z, _, hz⟩ | ⟨z, hz, hz'⟩
    · exact ihf (hp.step hm) hz hd
    · cases z with
      | nil => exact ihf (hp.step hm) (u := []) hz'.symm hd
      | cons c' z =>
        simp only [List.cons_append, List.cons.injEq] at hz'
        obtain ⟨rfl, rfl⟩ := hz'
        obtain ⟨e, w', rfl, he⟩ := ihk .start hz hd
        exact ⟨e, w' ++ f.yield, rfl, he⟩

/-! ## The grammar of the Reference -/

/-- Whether a point can't end, and goes on with a declaration. -/
def declaresAt (q : Point Term Name) : Bool :=
  !q.nullable && Grammar.subset (grammar.union q.heads) (setOf declares)

/-- Whether what follows a `DOC` at a point is a declaration. -/
def docAt (p : Point Term Name) : Bool :=
  p.heads.all fun s => match s with
    | .term t => !(grammar.mask t).testBit Class.doc.index || declaresAt (p.next (.term t))
    | .node _ => true

theorem doc_checked : Name.all.all (fun n =>
    match grammar.points tables.fuel n with
    | none => false
    | some ps => ps.all docAt) := by decide +kernel

theorem doc_at (m : Name) (p : Point Term Name) (hp : grammar.Reach m p) : docAt p := by
  have := List.all_eq_true.1 doc_checked m m.mem_all
  split at this
  · cases this
  · rename_i ps hps
    exact List.all_eq_true.1 this p (Grammar.mem_points hps hp)

/-- What begins a declaration in a file is exactly what a doc comment can precede there. -/
theorem declares_all : grammar.union (Point.next [production .item] (.term .doc)).heads
    = setOf declares := by decide +kernel

/-- No terminal stands for a misplaced run. -/
theorem stray_unread (t : Term) : (grammar.mask t).testBit Class.strayDoc.index = false := by
  have : .strayDoc ∉ t.classes := by
    cases t with
    | punct p => cases p <;> decide +kernel
    | word w => cases w <;> decide +kernel
    | keyword k => cases k <;> decide +kernel
    | _ => decide +kernel
  rw [mask_eq, ← Bool.not_eq_true]
  exact fun h => this (mem_setOf.1 h)

/-- A doc comment is directly before a declaration, in every program: the token of a run is followed
by one that begins a declaration, and no other run is accepted (syntax.doc-comment-placement). -/
theorem docs_placed {n : Name} {us : List Seen} {f : Forest Term Name Seen}
    (h : parseAs n us = .tree f) :
    (∀ u d v, us = u ++ d :: v → d.class_ = .doc → ∃ e w, v = e :: w ∧ e.class_ ∈ declares)
      ∧ ∀ d ∈ us, d.class_ ≠ .strayDoc := by
  obtain ⟨hc, hy⟩ := (Grammar.parse_eq_tree sound).1 h
  have after : ∀ m p, grammar.Reach m p → ∀ t, .term t ∈ p.heads →
      (grammar.mask t).testBit Class.doc.index → (p.next (.term t)).nullable = false
        ∧ ∀ s ∈ (p.next (.term t)).heads, ∀ x, (grammar.begins s).testBit x →
          (setOf declares).testBit x := by
    intro m p hp t ht hm
    have := List.all_eq_true.1 (doc_at m p hp) _ ht
    simp only [hm, Bool.not_true, Bool.false_or, declaresAt, Bool.and_eq_true,
      Bool.not_eq_true'] at this
    exact ⟨this.1, fun s hs x hx => Grammar.subset_iff.1 this.2 x
      (Grammar.testBit_union.2 ⟨s, hs, hx⟩)⟩
  refine ⟨fun u d v hu hd => ?_, fun d hd hs => ?_⟩
  · obtain ⟨e, w, hv, he⟩ := hc.followed sound.nonempty after .start (hy.trans hu)
      (by rw [Seen.index, hd])
    exact ⟨e, w, hv, mem_setOf.1 he⟩
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
    obtain ⟨e, w, _, he⟩ := hc.followed sound.nonempty (c := Class.strayDoc.index) (next := 0)
      (fun _ _ _ t _ hm => absurd hm (by rw [stray_unread t]; exact Bool.false_ne_true)) .start hy
      (by rw [Seen.index, hs])
    simp at he

end Stilt.Grammar
