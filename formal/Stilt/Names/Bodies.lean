import Stilt.Names.Broken

/-!
# The body that an error lies in

`run` replaces each body that has an error by a panic, and runs the others
(program.bodies-with-errors). An error is in the body whose declaration its span starts in
(program.errors-in-bodies). This file proves how far one error reaches: in a function or a
method, it is in that body alone (`one_body`); in the header of an impl, it is in each method of
the impl and in nothing else (`header_all`); at the `impl` keyword, it is in no body
(`keyword_none`). So an error inside one function leaves every other body to run
(`others_run`).

A place is a number, that of a token in the file. Which body an error is found in is outside the
model where the error is held back by another.
-/

namespace Stilt.Names.Bodies

/-- A declaration with a body: its first token and its last. -/
structure Decl where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

/-- An item of a file: a declaration of its own, or an impl, with its keyword, its `{` and its
methods. -/
inductive Item where
  | alone (d : Decl)
  | impl (keyword brace : Nat) (methods : List Decl)
  deriving DecidableEq, Repr

/-- A body, with the header around it: the places from the first to before the second. -/
structure Body where
  decl : Decl
  header : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

def Item.bodies : Item → List Body
  | .alone d => [⟨d, none⟩]
  | .impl k b ms => ms.map fun d => ⟨d, some (k + 1, b)⟩

/-- Whether an error at `e` lies in a body (program.errors-in-bodies). -/
def Body.holds (b : Body) (e : Nat) : Bool :=
  (b.decl.first ≤ e && e ≤ b.decl.last) ||
    match b.header with
    | some (h, t) => h ≤ e && e < t
    | none => false

/-- Declarations one after the other, from the place `lo` to before `hi`. -/
def Within (lo hi : Nat) : List Decl → Prop
  | [] => lo ≤ hi
  | d :: ds => lo ≤ d.first ∧ d.first ≤ d.last ∧ Within (d.last + 1) hi ds

/-- An item stands from `lo` to before `hi`. -/
def Item.Within (lo hi : Nat) : Item → Prop
  | .alone d => Bodies.Within lo hi [d]
  | .impl k b ms => lo ≤ k ∧ k < b ∧ Bodies.Within (b + 1) hi ms

/-- A file as the parser reads it: its items one after the other. -/
inductive File : Nat → List Item → Prop
  | nil (lo) : File lo []
  | cons {lo mid i is} : i.Within lo mid → File mid is → File lo (i :: is)

theorem Within.le {lo hi : Nat} {ds : List Decl} (h : Within lo hi ds) : lo ≤ hi := by
  induction ds generalizing lo with
  | nil => exact h
  | cons d ds ih => have := ih h.2.2; have := h.1; have := h.2.1; omega

theorem Within.mem {lo hi : Nat} {ds : List Decl} (h : Within lo hi ds) {d : Decl}
    (hd : d ∈ ds) : lo ≤ d.first ∧ d.last < hi := by
  induction ds generalizing lo with
  | nil => simp at hd
  | cons c ds ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · have := h.2.2.le; exact ⟨h.1, by omega⟩
      · have := ih h.2.2 hd; have := h.1; have := h.2.1; exact ⟨by omega, by omega⟩

theorem Within.disjoint {lo hi : Nat} {ds : List Decl} (h : Within lo hi ds) {c d : Decl}
    (hc : c ∈ ds) (hd : d ∈ ds) {e : Nat} (ec : c.first ≤ e ∧ e ≤ c.last)
    (ed : d.first ≤ e ∧ e ≤ d.last) : c = d := by
  induction ds generalizing lo with
  | nil => simp at hc
  | cons x ds ih =>
      rcases List.mem_cons.mp hc with rfl | mc <;> rcases List.mem_cons.mp hd with rfl | md
      · rfl
      · have := h.2.2.mem md; omega
      · have := h.2.2.mem mc; omega
      · exact ih h.2.2 mc md

theorem Item.Within.le {lo hi : Nat} {i : Item} (w : i.Within lo hi) : lo ≤ hi := by
  cases i with
  | alone d => exact Bodies.Within.le w
  | impl k b ms => have := w.2.2.le; have := w.1; have := w.2.1; omega

/-- A body of an item is within it, and so is its header. -/
theorem Item.Within.holds {lo hi : Nat} {i : Item} (h : i.Within lo hi) {b : Body}
    (hb : b ∈ i.bodies) {e : Nat} (he : b.holds e = true) : lo ≤ e ∧ e < hi := by
  cases i with
  | alone d =>
      simp only [Item.bodies, List.mem_singleton] at hb
      subst hb
      have := h.2.2
      simp only [Bodies.Within] at this
      simp only [Body.holds, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at he
      have := h.1
      omega
  | impl k b' ms =>
      simp only [Item.bodies, List.mem_map] at hb
      obtain ⟨d, hd, rfl⟩ := hb
      have w := h.2.2.mem hd
      have := h.2.2.le
      have := h.1
      have := h.2.1
      simp only [Body.holds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      omega

theorem File.after {lo : Nat} {is : List Item} (h : File lo is) {i : Item} (hi : i ∈ is)
    {b : Body} (hb : b ∈ i.bodies) {e : Nat} (he : b.holds e = true) : lo ≤ e := by
  induction h with
  | nil => simp at hi
  | cons w _ ih =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (w.holds hb he).1
      · have := ih hi
        have := w.le
        omega

/-- The bodies that hold one error are of one item. -/
theorem one_item {lo : Nat} {is : List Item} (h : File lo is) {i j : Item} (hi : i ∈ is)
    (hj : j ∈ is) {b c : Body} (hb : b ∈ i.bodies) (hc : c ∈ j.bodies) {e : Nat}
    (eb : b.holds e = true) (ec : c.holds e = true) : i = j := by
  induction h with
  | nil => simp at hi
  | cons w f ih =>
      rcases List.mem_cons.mp hi with rfl | mi <;> rcases List.mem_cons.mp hj with rfl | mj
      · rfl
      · have := (w.holds hb eb).2; have := f.after mj hc ec; omega
      · have := (w.holds hc ec).2; have := f.after mi hb eb; omega
      · exact ih mi mj

/-- An error in a function's or a method's own declaration lies in that body alone
(program.errors-in-bodies). -/
theorem one_body {lo : Nat} {is : List Item} (h : File lo is) {i : Item} (hi : i ∈ is)
    {b : Body} (hb : b ∈ i.bodies) {e : Nat} (he : b.decl.first ≤ e ∧ e ≤ b.decl.last) {j : Item}
    (hj : j ∈ is) {c : Body} (hc : c ∈ j.bodies) (ec : c.holds e = true) : c = b := by
  have eb : b.holds e = true := by simp [Body.holds, he]
  obtain rfl := one_item h hi hj hb hc eb ec
  have w : ∃ lo mid, i.Within lo mid := by
    clear hj hc ec eb he hb
    induction h with
    | nil => simp at hi
    | cons w _ ih =>
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨_, _, w⟩
        · exact ih hi
  obtain ⟨lo, mid, w⟩ := w
  cases i with
  | alone d =>
      simp only [Item.bodies, List.mem_singleton] at hb hc
      rw [hb, hc]
  | impl k t ms =>
      simp only [Item.bodies, List.mem_map] at hb hc
      obtain ⟨d, hd, rfl⟩ := hb
      obtain ⟨d', hd', rfl⟩ := hc
      have := w.2.2.mem hd
      simp only [Body.holds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ec he
      rw [w.2.2.disjoint hd' hd (by omega) he]

/-- An error in the header of an impl lies in each of its methods, and in no body of another
item (program.errors-in-bodies). -/
theorem header_all {lo : Nat} {is : List Item} (h : File lo is) {k t : Nat} {ms : List Decl}
    (hi : .impl k t ms ∈ is) {e : Nat} (he : k < e ∧ e < t) :
    (∀ b ∈ (Item.impl k t ms).bodies, b.holds e = true) ∧
      ∀ j ∈ is, ∀ c ∈ j.bodies, ms ≠ [] → c.holds e = true → j = .impl k t ms := by
  have all : ∀ b ∈ (Item.impl k t ms).bodies, b.holds e = true := by
    intro b hb
    simp only [Item.bodies, List.mem_map] at hb
    obtain ⟨d, _, rfl⟩ := hb
    simp only [Body.holds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨all, fun j hj c hc hms ec => ?_⟩
  cases ms with
  | nil => exact absurd rfl hms
  | cons d ms =>
      have hb : (⟨d, some (k + 1, t)⟩ : Body) ∈ (Item.impl k t (d :: ms)).bodies := by
        simp [Item.bodies]
      exact (one_item h hi hj hb hc (all _ hb) ec).symm

/-- The keyword of an impl stands where its file's items do. -/
theorem keyword_after {lo : Nat} {is : List Item} (h : File lo is) {k t : Nat} {ms : List Decl}
    (hi : .impl k t ms ∈ is) : lo ≤ k := by
  induction h with
  | nil => simp at hi
  | cons w _ ih =>
      rcases List.mem_cons.mp hi with rfl | mi
      · exact w.1
      · have := ih mi
        have := w.le
        omega

/-- An error at an `impl` keyword is about the impl as a whole, and in no body
(program.errors-in-bodies).

Missing from program.errors-in-bodies: doc comments, and an error held back by another. -/
theorem keyword_none {lo : Nat} {is : List Item} (h : File lo is) {k t : Nat} {ms : List Decl}
    (hi : .impl k t ms ∈ is) {j : Item} (hj : j ∈ is) {c : Body} (hc : c ∈ j.bodies) :
    c.holds k = false := by
  induction h with
  | nil => simp at hi
  | cons w f ih =>
      cases hh : c.holds k with
      | false => rfl
      | true =>
          rcases List.mem_cons.mp hi with rfl | mi <;> rcases List.mem_cons.mp hj with rfl | mj
          · simp only [Item.bodies, List.mem_map] at hc
            obtain ⟨d, hd, rfl⟩ := hc
            have := w.2.2.mem hd
            have := w.2.1
            simp only [Body.holds, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
            omega
          · have := f.after mj hc hh
            have := w.2.1
            have := w.2.2.le
            omega
          · exact absurd (keyword_after f mi) (by have := (w.holds hc hh).2; omega)
          · exact absurd (ih mi mj) (by simp [hh])

/-- The functions of a file whose bodies have an error, by their place in the file. -/
def bad (is : List Item) (errors : List Nat) (f : Nat) : Bool :=
  match (is.flatMap Item.bodies)[f]? with
  | some b => errors.any b.holds
  | none => false

/-- One error in one function's declaration leaves every other body to run: only a call of that
function panics (program.bodies-with-errors, whose runs are in `Stilt.Names.Broken`). -/
theorem others_run {lo : Nat} {is : List Item} (h : File lo is) {i : Item} (hi : i ∈ is)
    {b : Body} (hb : b ∈ i.bodies) {e : Nat} (he : b.decl.first ≤ e ∧ e ≤ b.decl.last) {f : Nat}
    (hf : bad is [e] f = true) : (is.flatMap Item.bodies)[f]? = some b := by
  unfold bad at hf
  split at hf
  · next c hc =>
      obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hc)
      rw [hc, one_body h hi hb he hj hcj (by simpa using hf)]
  · cases hf

/-- A function, and an impl of two methods: an error in the function, in the impl's header, at
its keyword and in its second method. -/
example :
    let file := [Item.alone ⟨0, 9⟩, .impl 10 14 [⟨15, 20⟩, ⟨21, 30⟩]]
    [5, 12, 10, 25].map (fun e => [0, 1, 2].map (bad file [e])) =
      [[true, false, false], [false, true, true], [false, false, false],
       [false, false, true]] := by decide

/-- If an error in a header were in no method, `run` would run a method whose receiver has an
unknown type. -/
example : (Body.mk ⟨15, 20⟩ none).holds 12 = false ∧
    (Body.mk ⟨15, 20⟩ (some (11, 14))).holds 12 = true := by decide

end Stilt.Names.Bodies
