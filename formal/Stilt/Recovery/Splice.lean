import Stilt.Recovery.Addresses

/-!
# Files as their parts, and an edit's change

A file is a tree. Its leaves are text, and its groups are the parts that have an address, a body
within its declaration and a method within its trait among them, and the ones that have none, such
as an impl's block and the file itself. A part's text is the text of its group, so a part's
extent holds those of the parts within it, and two parts are nested or apart (edits.extents).

`source_put` proves that an edit leaves every character outside its part as it is
(edits.writing). `put_comm` proves that two edits of parts that are apart give one result in
either order.
-/

namespace Stilt.Recovery.Edits

/-- The address of a part without its hash: the path of a declaration, and whether the part is its
body (edits.body-addresses). -/
abbrev Addr := List Seg × Bool

/-- A file, or a part of it. -/
inductive Node where
  | text (s : List Char)
  | group (a : Option Addr) (inside : List Node)

mutual

/-- The text of a node. -/
def Node.source : Node → List Char
  | .text s => s
  | .group _ ns => sources ns

def sources : List Node → List Char
  | [] => []
  | n :: ns => n.source ++ sources ns

end

/-- Where a node is in another: the position to take at each group. -/
abbrev Place := List Nat

/-- The node at a place. -/
def Node.at : Node → Place → Option Node
  | n, [] => some n
  | .text _, _ :: _ => none
  | .group _ ns, i :: p => ns[i]?.bind (·.at p)

/-- A node with another in the place of one within it. -/
def Node.put : Node → Place → Node → Node
  | _, [], m => m
  | .text s, _ :: _, _ => .text s
  | .group a ns, i :: p, m => .group a (ns.modify i (·.put p m))

/-- Two places apart: neither is in the other. -/
def Apart (p q : Place) : Prop := ¬p <+: q ∧ ¬q <+: p

theorem Apart.symm {p q : Place} (h : Apart p q) : Apart q p := ⟨h.2, h.1⟩

theorem apart_cons {i j : Nat} {p q : Place} :
    Apart (i :: p) (j :: q) ↔ i ≠ j ∨ (i = j ∧ Apart p q) := by
  simp only [Apart, List.cons_prefix_cons]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ## The text around a part -/

theorem sources_append : ∀ ns ms : List Node, sources (ns ++ ms) = sources ns ++ sources ms
  | [], _ => rfl
  | n :: ns, ms => by simp [sources, sources_append ns ms, List.append_assoc]

/-- **An edit leaves every character outside its part as it is** (edits.writing): the file is some
text, the part's and some more, and the edited file is that text around the new part's. -/
theorem source_put : ∀ {n : Node} {p : Place} {m : Node}, n.at p = some m →
    ∃ before after, n.source = before ++ m.source ++ after ∧
      ∀ m', (n.put p m').source = before ++ m'.source ++ after
  | n, [], m, h => by
    cases n <;> (cases h; exact ⟨[], [], by simp, fun m' => by simp [Node.put]⟩)
  | .text _, _ :: _, _, h => by simp [Node.at] at h
  | .group a ns, i :: p, m, h => by
    simp only [Node.at, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    obtain ⟨before, after, h1, h2⟩ := source_put h
    obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.1 hk
    have hs : ns = ns.take i ++ k :: ns.drop (i + 1) := by
      rw [← hk, List.getElem_cons_drop, List.take_append_drop]
    refine ⟨sources (ns.take i) ++ before, after ++ sources (ns.drop (i + 1)), ?_, fun m' => ?_⟩
    · simp only [Node.source]
      conv => lhs; rw [hs]
      simp [sources_append, sources, h1, List.append_assoc]
    · simp only [Node.put, Node.source]
      rw [List.modify_eq_take_cons_drop hi, hk]
      simp [sources_append, sources, h2, List.append_assoc]

/-! ## The other parts -/

/-- The new part is at the edit's place. -/
theorem at_put_self : ∀ {n : Node} {p : Place} {m : Node}, n.at p = some m → ∀ m',
    (n.put p m').at p = some m'
  | n, [], _, _, m' => by cases n <;> cases m' <;> rfl
  | .text _, _ :: _, _, h, _ => by simp [Node.at] at h
  | .group a ns, i :: p, m, h, m' => by
    simp only [Node.at, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    simp only [Node.put, Node.at, List.getElem?_modify_eq, hk]
    exact at_put_self h m'

/-- **Every part apart from the edit's is as it was.** -/
theorem at_put_apart : ∀ {n : Node} {p q : Place} (m' : Node), Apart p q →
    (n.put p m').at q = n.at q
  | _, [], q, _, h => absurd List.nil_prefix h.1
  | _, _ :: _, [], _, h => absurd List.nil_prefix h.2
  | .text _, _ :: _, _ :: _, _, _ => rfl
  | .group a ns, i :: p, j :: q, m', h => by
    simp only [Node.put, Node.at]
    rcases apart_cons.1 h with hij | ⟨rfl, h'⟩
    · simp [hij]
    · rw [List.getElem?_modify_eq]
      cases ns[i]? with
      | none => rfl
      | some k => exact at_put_apart m' h'

/-- **Two edits of parts that are apart give one result in either order.** -/
theorem put_comm : ∀ {n : Node} {p q : Place} (m k : Node), Apart p q →
    (n.put p m).put q k = (n.put q k).put p m
  | _, [], q, _, _, h => absurd List.nil_prefix h.1
  | _, _ :: _, [], _, _, h => absurd List.nil_prefix h.2
  | .text _, _ :: _, _ :: _, _, _, _ => rfl
  | .group a ns, i :: p, j :: q, m, k, h => by
    simp only [Node.put, Node.group.injEq, true_and]
    apply List.ext_getElem?
    intro l
    simp only [List.getElem?_modify]
    rcases apart_cons.1 h with hij | ⟨rfl, h'⟩
    · by_cases h1 : i = l <;> by_cases h2 : j = l
      · exact absurd (h1.trans h2.symm) hij
      all_goals simp [h1, h2]
    · by_cases h1 : i = l
      · subst h1
        simp only [ite_true]
        cases ns[i]? with
        | none => rfl
        | some c => simp [put_comm m k h']
      · simp [h1]

end Stilt.Recovery.Edits
