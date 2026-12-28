import Stilt.Grammar.TreeForm.Exprs

/-!
# Lists in the tree form

The rows of the tree form's tables that hold lists rest on one fact: the items between two brackets,
with a comma between each two parts and perhaps one at the end, are read as those parts.
-/

namespace Stilt.Grammar.Items

open Stilt.Lexical TreeForm

/-- A part of a list: at least one item, and no comma of its own. -/
def Part (p : List Item) : Prop := p ≠ [] ∧ ∀ i ∈ p, isPunct .comma i = false

theorem parts_comma {p : List Item} (hp : Part p) (a : Seen) (is : List Item) :
    parts (p ++ .leaf (.punct .comma) a :: is) = p :: parts is := by
  obtain ⟨hne, hc⟩ := hp
  induction p with
  | nil => exact absurd rfl hne
  | cons i p ih =>
    have hi := hc i List.mem_cons_self
    cases p with
    | nil =>
      have hd : isPunct .comma (.leaf (.punct .comma) a) = true := by simp [isPunct, isLeaf]
      simp [parts, hi, hd]
    | cons j p =>
      have := ih (by simp) fun k hk => hc k (List.mem_cons_of_mem _ hk)
      rw [List.cons_append, parts, this]
      simp [hi]

theorem parts_single {p : List Item} (hp : Part p) : parts p = [p] := by
  obtain ⟨hne, hc⟩ := hp
  induction p with
  | nil => exact absurd rfl hne
  | cons i p ih =>
    have hi := hc i List.mem_cons_self
    cases p with
    | nil => simp [parts, hi]
    | cons j p =>
      rw [parts, ih (by simp) fun k hk => hc k (List.mem_cons_of_mem _ hk)]
      simp [hi]

/-- A bracket's items are those up to the one that closes it. -/
theorem group_eq {close : Item → Bool} {o c : Item} {inner rest : List Item}
    (hi : ∀ i ∈ inner, close i = false) (hc : close c = true) :
    group close (o :: inner ++ c :: rest) = (inner, rest) := by
  have : (inner ++ c :: rest).takeWhile (!close ·) = inner := by
    rw [List.takeWhile_append_of_pos (by simpa using hi)]
    simp [hc]
  simp [group, this, List.drop_append]

/-- One name is a path of itself. -/
theorem joined_one (w : Text) : joined [w] = .atom w := by simp [joined, List.intercalate]

/-! ## Productions in a row -/

/-- A token of a production. -/
abbrev L (t : Term) (a : Seen) : Item := .leaf t a

/-- A production that prints as the tree `x`. -/
abbrev N (n : Name) (x : Sx) : Item := .node n [x]

/-- `Row n seps xs is`: the items `is` are productions `n` that print as `xs`, with tokens of `seps`
between them, before them or after them. -/
inductive Row (n : Name) (seps : List Term) : List Sx → List Item → Prop where
  | nil : Row n seps [] []
  | node {x : Sx} {xs : List Sx} {is : List Item} : Row n seps xs is →
      Row n seps (x :: xs) (N n x :: is)
  | sep {t : Term} {a : Seen} {xs : List Sx} {is : List Item} : t ∈ seps → Row n seps xs is →
      Row n seps xs (L t a :: is)

variable {n : Name} {seps : List Term} {xs : List Sx} {is : List Item}

theorem Row.nodes (h : Row n seps xs is) : nodes is = xs := by
  induction h with
  | nil => rfl
  | node _ ih => simp only [Items.nodes] at ih; simp [Items.nodes, ih]
  | sep _ _ ih => simpa [Items.nodes] using ih

theorem Row.of (h : Row n seps xs is) : of n is = xs := by
  induction h with
  | nil => rfl
  | node _ ih => simp only [Items.of] at ih; simp [Items.of, ih]
  | sep _ _ ih => simpa [Items.of] using ih

theorem Row.not_leaf (h : Row n seps xs is) {t : Term} (ht : t ∉ seps) :
    ∀ i ∈ is, isLeaf t i = false := by
  induction h with
  | nil => simp
  | node _ ih => simpa [isLeaf] using ih
  | sep hs _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨decide_eq_false fun e => ht (e ▸ hs), ih⟩

theorem nodes_leaf (t : Term) (a : Seen) (is : List Item) : nodes (L t a :: is) = nodes is := rfl

theorem nodes_node (n : Name) (xs : List Sx) (is : List Item) :
    nodes (.node n xs :: is) = xs ++ nodes is := rfl

theorem nodes_append (is js : List Item) : nodes (is ++ js) = nodes is ++ nodes js := by
  simp [Items.nodes]

/-- The items of a list, each a part with its trees. -/
inductive Elems (one : List Item → Sx → Prop) : List Sx → List Item → Prop where
  | nil : Elems one [] []
  | last {p : List Item} {x : Sx} : one p x → Elems one [x] p
  | comma {p is : List Item} {x : Sx} {xs : List Sx} {a : Seen} : one p x → Elems one xs is →
      Elems one (x :: xs) (p ++ L (.punct .comma) a :: is)

/-- A list whose parts each print as one tree prints as those trees. -/
theorem Elems.trees {one : List Item → Sx → Prop} {part : List Item → List Sx}
    (hp : ∀ p x, one p x → Part p ∧ part p = [x]) (h : Elems one xs is) :
    (parts is).flatMap part = xs := by
  induction h with
  | nil => rfl
  | last h => rw [parts_single (hp _ _ h).1]; simp [(hp _ _ h).2]
  | comma h _ ih => rw [parts_comma (hp _ _ h).1, List.flatMap_cons, ih, (hp _ _ h).2]; rfl

theorem Elems.length {one : List Item → Sx → Prop} (hp : ∀ p x, one p x → Part p)
    (h : Elems one xs is) : (parts is).length = xs.length := by
  induction h with
  | nil => rfl
  | last h => rw [parts_single (hp _ _ h)]; rfl
  | comma h _ ih => rw [parts_comma (hp _ _ h), List.length_cons, ih, List.length_cons]

theorem Elems.all {one : List Item → Sx → Prop} {q : Item → Bool}
    (hp : ∀ p x, one p x → ∀ i ∈ p, q i = false) (hc : ∀ a, q (L (.punct .comma) a) = false)
    (h : Elems one xs is) : ∀ i ∈ is, q i = false := by
  induction h with
  | nil => simp
  | last h => exact hp _ _ h
  | comma h _ ih =>
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact hp _ _ h i hi
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact hc _
      · exact ih i hi

end Stilt.Grammar.Items
