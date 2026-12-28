/-!
# Editions

An edition may rename methods of the types of `std`. A package of that edition or a later
one writes the method by its new name, and the old one names nothing (editions.renames).
`stilt migrate` rewrites each use, edition by edition (editions.migrate). This file proves
that a use means the same item after a migration as before (`migrate_item`), whatever the
renames, chains and swaps included, and that the names of an edition stay one for each item
(`nameAt_injective`), so that no two methods of a type come to share one.

An item of `std` is known by the type and the name that it has in edition 2027, the first.
Editions are numbered from there. What a use means depends on the package's own edition
alone, and the item it gives has no edition in it: that is why packages of different
editions make one program (editions.what-an-edition-changes, `every_edition`).

The model has one kind of use, a method of a `std` type. A method of the same name that a
trait in scope gives the type is `Stilt.Names.Scope`'s subject and not in this file, but for
the last example, which shows what goes wrong when it is another package's. Keywords and the
syntax of an edition are outside it.
-/

namespace Stilt.Names.Editions

/-- A type of `std` and a name of one of its methods. -/
structure Method where
  type : String
  name : String
  deriving DecidableEq, Repr

/-- What an edition renames: for a type, old names and their new ones. -/
abbrev Renames := List (Method × String)

/-- A method's name after an edition's renames. -/
def rename (r : Renames) (m : Method) : Method :=
  match r.find? (·.1 = m) with
  | some (_, new) => ⟨m.type, new⟩
  | none => m

/-- An edition's renames are good for the names in use when they leave two methods apart
that were apart: no new name is one that the type has already, unless it is renamed away in
the same edition. -/
def Good (used : Method → Prop) (r : Renames) : Prop :=
  ∀ m n, used m → used n → rename r m = rename r n → m = n

/-- The name that an item, known by its first name, has after some editions' renames
(editions.renames). -/
def nameAt : List Renames → Method → Method
  | [], m => m
  | r :: rs, m => nameAt rs (rename r m)

/-- The names in use after some editions. -/
def usedAt (items : Method → Prop) (rs : List Renames) (n : Method) : Prop :=
  ∃ m, items m ∧ nameAt rs m = n

/-- Each edition's renames are good for the names that the editions before it left. -/
def AllGood (items : Method → Prop) (rs : List Renames) : Prop :=
  ∀ before r after, rs = before ++ r :: after → Good (usedAt items before) r

theorem nameAt_append (a b : List Renames) (m : Method) :
    nameAt (a ++ b) m = nameAt b (nameAt a m) := by
  induction a generalizing m with
  | nil => rfl
  | cons r a ih => exact ih _

/-- What a use names in a package that some editions' renames apply to: the item with that
name there. A name that no item has there names nothing, and the use is E0314
(editions.renames). -/
def Means (items : Method → Prop) (rs : List Renames) (use item : Method) : Prop :=
  items item ∧ nameAt rs item = use

/-- In every edition, two items of `std` keep two names. -/
theorem nameAt_injective {items : Method → Prop} {rs : List Renames}
    (h : AllGood items rs) : ∀ {m n}, items m → items n → nameAt rs m = nameAt rs n → m = n := by
  suffices ∀ after before, rs = before ++ after →
      (∀ m n, items m → items n → nameAt before m = nameAt before n → m = n) →
      ∀ m n, items m → items n → nameAt rs m = nameAt rs n → m = n from
    fun {m n} => this rs [] rfl (fun _ _ _ _ e => e) m n
  intro after
  induction after with
  | nil => intro before e hb; simpa [e] using hb
  | cons r after ih =>
      intro before e hb
      refine ih (before ++ [r]) (by simp [e]) fun m n hm hn he => ?_
      rw [nameAt_append, nameAt_append] at he
      exact hb m n hm hn (h before r after e _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩ he)

/-- So a use names at most one item. -/
theorem means_unique {items : Method → Prop} {rs : List Renames} (h : AllGood items rs)
    {u i j : Method} (hi : Means items rs u i) (hj : Means items rs u j) : i = j :=
  nameAt_injective h hi.1 hj.1 (hi.2.trans hj.2.symm)

/-- `stilt migrate` on one use: for each edition after the package's, in order, the new name
where the edition renames the method (editions.migrate). -/
def migrate : List Renames → Method → Method
  | [], u => u
  | r :: rs, u => migrate rs (rename r u)

/-- A migration keeps what a program means: a use that named an item before it, with the
renames of the editions up to the package's, names the same item after it, with the later
ones too (editions.migrate). It doesn't need the renames to be good. The proof is short,
since `migrate` rewrites a name as `nameAt` does.

Missing from editions.migrate: the checks before and after, the manifest's edition, and the
report. -/
theorem migrate_item {items : Method → Prop} (old new : List Renames) {u i : Method}
    (h : Means items old u i) : Means items (old ++ new) (migrate new u) i := by
  refine ⟨h.1, ?_⟩
  rw [nameAt_append, h.2]
  clear h
  induction new generalizing u with
  | nil => rfl
  | cons r new ih => exact ih

/-- A migration in two steps is the migration in one: a package that moves through every
edition ends where one that skips some does. -/
theorem migrate_append (a b : List Renames) (u : Method) :
    migrate (a ++ b) u = migrate b (migrate a u) := by
  induction a generalizing u with
  | nil => rfl
  | cons r a ih => exact ih _

/-- Every edition has a name for every item, and it names no other: a package reaches all of
`std` in its own edition, and two packages of different editions that name an item reach one
item. So they make one program, and a package that moves to another edition loses nothing
(editions.what-an-edition-changes).

Missing from editions.what-an-edition-changes: what parses and which words are keywords. -/
theorem every_edition {items : Method → Prop} {rs : List Renames} (h : AllGood items rs)
    {i : Method} (hi : items i) : ∃ u, Means items rs u i ∧ ∀ j, Means items rs u j → j = i :=
  ⟨nameAt rs i, ⟨hi, rfl⟩, fun _ hj => means_unique h hj ⟨hi, rfl⟩⟩

/-- An item's old name doesn't name it any more: a use of `old` in a package of the new
edition is an error, or, when the edition gives `old` to another method, that method
(editions.renames). -/
theorem old_name_gone {items : Method → Prop} {rs : List Renames} {i j : Method}
    (hr : nameAt rs i ≠ i) (hj : Means items rs i j) : j ≠ i :=
  fun e => hr (e ▸ hj.2)

/-! ## Examples -/

/-- The methods of a small `std`. -/
def std : List Method := [⟨"List", "contains"⟩, ⟨"List", "len"⟩, ⟨"Map", "contains"⟩]

/-- What a use names, computed. -/
def lookup (rs : List Renames) (u : Method) : Option Method :=
  std.find? (nameAt rs · = u)

def e2028 : Renames := [(⟨"List", "contains"⟩, "includes")]
def e2029 : Renames := [(⟨"List", "includes"⟩, "has"), (⟨"List", "len"⟩, "size")]

/-- A chain: a package of the first edition goes through both renames. -/
example : migrate [e2028, e2029] ⟨"List", "contains"⟩ = ⟨"List", "has"⟩ := by decide
example : lookup [e2028, e2029] ⟨"List", "has"⟩ = some ⟨"List", "contains"⟩ := by decide
/-- The old name is E0314 in the new edition, and the new one in the old. -/
example : lookup [e2028] ⟨"List", "contains"⟩ = none
    ∧ lookup [] ⟨"List", "includes"⟩ = none := by decide
/-- A rename is of one type's method: `Map.contains` stays. -/
example : migrate [e2028] ⟨"Map", "contains"⟩ = ⟨"Map", "contains"⟩ := by decide

/-- One edition can swap two names. A migration that renamed one after the other would send
both uses to one method, and `migrate` doesn't: it applies an edition's renames at once. -/
def swap : Renames := [(⟨"List", "contains"⟩, "len"), (⟨"List", "len"⟩, "contains")]

example : migrate [swap] ⟨"List", "contains"⟩ = ⟨"List", "len"⟩
    ∧ lookup [swap] ⟨"List", "len"⟩ = some ⟨"List", "contains"⟩ := by decide

/-- A rename to a name that the type has is not good: two methods would share it. An edition
must not have one, which editions.renames leaves unsaid. -/
example : ¬Good (· ∈ std) [(⟨"List", "contains"⟩, "len")] := fun h => by
  have := h ⟨"List", "contains"⟩ ⟨"List", "len"⟩ (by decide) (by decide) (by decide)
  exact absurd this (by decide)

/-! ## A trait's method with the new name -/

/-- What a call `x.name(…)` runs: the method of the type that the edition names so, or that
of a trait in scope (traits.method-resolution). -/
def callee (rs : List Renames) (traits : List Method) (u : Method) :
    Option (Method × Bool) :=
  match lookup rs u with
  | some i => some (i, false)
  | none => if u ∈ traits then some (u, true) else none

/-- `migrate_item` is about the methods of `std`. A package may also call a method that a
dependency's trait gives a list, and the edition that names a method of `std` so takes the
call: `migrate` rewrites nothing, since the call isn't a use of a renamed method, and the
rewritten package runs another method. The impl is in the dependency, which keeps its own
edition, where it is accepted. So editions.migrate needs an error here, which it doesn't
have. -/
theorem trait_method_taken :
    let traits : List Method := [⟨"List", "includes"⟩]
    let use : Method := ⟨"List", "includes"⟩
    callee [] traits use = some (use, true) ∧ migrate [e2028] use = use ∧
      callee [e2028] traits (migrate [e2028] use) = some (⟨"List", "contains"⟩, false) := by
  decide

end Stilt.Names.Editions
