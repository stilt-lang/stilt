import Stilt.Grammar.Rules.Expressions

/-!
# Where a staging annotation stands

`comptime` stands before an `if`, a `match` or a `for`, and nowhere else
(`Stilt.Grammar.staging_annotations`). The grammar gives no other rule for it, and none is needed:
`erased_tree` says that a tree without its `comptime` is a tree, so a program and the program
without its annotations, which `Stilt.Staging.Erasure` compares, are both programs. `annotated_tree`
says that each of the three forms takes the annotation wherever it stands, but after an `else`,
where the annotation of the chain covers the `if` that follows.
-/

namespace Stilt.Staging.Annotations

open Stilt.Grammar Stilt.Lexical

/-- What each of the forms that an annotation precedes begins with. -/
def forms : List Symbol := [node .if, word .match, word .for]

/-- Every word that goes on from `q` goes on from `p`. -/
def within (q p : Point Term Name) : Bool :=
  (!q.nullable || p.nullable) && q.heads.all fun s => (q.next s).all ((p.next s).contains ·)

theorem within_gen {q p : Point Term Name} (h : within q p) {v : List Symbol} (hv : q.Gen v) : p.Gen v := by
  simp only [within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  cases v with
  | nil =>
    have hn := Point.nullable_iff.2 hv
    exact Point.nullable_iff.1 (h.1.resolve_left (by rw [hn]; decide))
  | cons s v =>
    obtain ⟨r, hr, hg⟩ := Point.gen_cons.1 hv
    exact Point.gen_cons.2 ⟨r, h.2 s (Point.mem_heads hv) r hr, hg⟩

/-- At each point: a `comptime` changes nothing of what may follow it, and each form that may stand
may stand after one, but just after a `comptime` or an `else`. -/
def annotationWatch (n : Name) : Watch Bool where
  start := false
  step _ s := s = word .comptime || s = word .else
  fine p b := within (p.next (word .comptime)) p &&
    (b || n = .item || forms.all fun s => within (p.next s) ((p.next (word .comptime)).next s))

def annotationsStand (n : Name) : Bool :=
  (production n).every (fun s => s ≠ word .comptime && !forms.contains s) || (annotationWatch n).check n

theorem annotations_stand : Name.all.all annotationsStand := by decide +kernel

theorem last_step (n : Name) (u : List Symbol) (h : u.getLast? ≠ some (word .comptime))
    (h' : u.getLast? ≠ some (word .else)) : u.foldl (annotationWatch n).step false = false := by
  rcases List.eq_nil_or_concat u with rfl | ⟨w, s, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      ne_eq, Option.some.injEq] at h h'
    simp [annotationWatch, h, h']

private theorem gen_one {n : Name} {w : List Symbol} : (production n).Gen w ↔ Point.Gen [production n] w :=
  ⟨fun h => ⟨_, List.mem_singleton_self _, h⟩, fun ⟨_, hr, h⟩ => List.mem_singleton.1 hr ▸ h⟩

/-- The point before a symbol that the check looks at is fine. -/
private theorem fine_at {n : Name} {k : Trees} {x : Option Seen} (hk : Occurs n k x) {u v : List Symbol}
    {s : Symbol} (hs : k.syms = u ++ s :: v) (hf : s = word .comptime ∨ s ∈ forms) :
    (annotationWatch n).fine (Grammar.pointAfter [production n] u) (u.foldl (annotationWatch n).step false) ∧
      ((Grammar.pointAfter [production n] u).next s).Gen v := by
  have hn := (Bool.or_eq_true ..▸ all_names annotations_stand n).resolve_left fun hn => by
    have := every hn hk s (by rw [hs]; simp)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact hf.elim this.1 this.2
  have hg := gen_one.1 (hs ▸ hk.gen)
  exact ⟨Watch.check_at hn (Watch.at_pointAfter .start hg), Point.gen_cons.1 (gen_pointAfter.1 hg)⟩

/-- **A tree without its annotation is a tree** (meta.staging-annotations): the form stands where its
annotation stood. -/
theorem erased_tree {n : Name} {k : Trees} {x : Option Seen} (hk : Occurs n k x) {u v : List Symbol}
    (hs : k.syms = u ++ word .comptime :: v) :
    (∃ s ∈ forms, v.head? = some s) ∧ (production n).Gen (u ++ v) := by
  obtain ⟨hf, hg⟩ := fine_at hk hs (.inl rfl)
  simp only [annotationWatch, Bool.and_eq_true] at hf
  refine ⟨?_, gen_one.2 (gen_pointAfter.2 (within_gen hf.1 hg))⟩
  have := staging_annotations hk u _ v hs (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this
  rcases this with h | h | h <;> exact ⟨_, by simp [forms], h⟩

/-- **An annotation stands wherever its form does** (meta.staging-annotations): before each `if`,
`match` and `for`, but one that has it already, and the `if` after an `else`, which the annotation of
its chain covers. The `for` of an impl's header is no such form.

Missing from meta.staging-annotations: that `comptime` anywhere else is E0100. -/
theorem annotated_tree {n : Name} {k : Trees} {x : Option Seen} (hk : Occurs n k x) (hn : n ≠ .item)
    {u v : List Symbol} {s : Symbol} (hf : s ∈ forms) (hs : k.syms = u ++ s :: v)
    (h : u.getLast? ≠ some (word .comptime)) (h' : u.getLast? ≠ some (word .else)) :
    (production n).Gen (u ++ word .comptime :: s :: v) := by
  obtain ⟨hw, hg⟩ := fine_at hk hs (.inr hf)
  rw [last_step n u h h'] at hw
  simp only [annotationWatch, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hn,
    false_or, List.all_eq_true] at hw
  exact gen_one.2 (gen_pointAfter.2 (Point.gen_cons.2 (Point.gen_cons.2 (within_gen (hw.2 s hf) hg))))

/-! ## Examples -/

private def whole? (n : Name) (w : List Symbol) : Bool := (Grammar.pointAfter [production n] w).nullable

/-- `comptime if …` is a primary, and the `if` after an `else` takes no annotation of its own. -/
example : whole? (.postfix false) [word .comptime, node .if] = true ∧
    whole? .if [word .if, exprNode true, node .block, word .else, node .if] = true ∧
    whole? .if [word .if, exprNode true, node .block, word .else, word .comptime, node .if] = false := by
  decide +kernel

/-- No annotation stands before a `while` or a block, nor in a head. -/
example : whole? (.postfix false) [word .comptime, word .while, exprNode true, node .block] = false ∧
    whole? (.postfix false) [word .comptime, node .block] = false ∧
    whole? (.postfix true) [word .comptime, node .if] = false := by decide +kernel

end Stilt.Staging.Annotations
