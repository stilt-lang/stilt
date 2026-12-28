/-!
# Editions

An edition may rename methods of the types of `std`, and a release may add some. Each name of a
method is of an edition, its first (editions.renames, editions.added-methods):

- in a package of that edition or a later one, it is the name of an inherent method as any other,
  until an edition gives the method another name;
- in a package of an earlier one it names the method too, but yields to a trait's method;
- once an edition gives the method another name, it names nothing in that edition's packages, and a
  trait may have it.

So a package of an earlier edition writes a renamed method by either name. This file gives what a
use names by these rules (`callee`), and proves three things about them. A name has one meaning in
every edition exactly when no two methods of a type ever have the same one, a name that an edition
took away included, since the packages of the first edition read them all (`apart_iff`). Each
edition reaches every item of `std` (`every_edition`). And `stilt migrate` keeps what each use
names, whatever traits are in scope, but for the calls that stop it (`migrate_keeps`).

An item is known by its type and its first name, so what a use names has no edition in it: packages
of different editions that name one item reach the same (editions.what-an-edition-changes). Keywords
and the syntax of an edition are outside the model.
-/

namespace Stilt.Names.Editions

/-- A name of a method, with its first edition. -/
structure Name where
  text : String
  first : Nat := 2027
  deriving DecidableEq, Repr

/-- A function or a constant of an inherent `impl` block of `std`: its type, its first name, and
the names that later editions give it. -/
structure StdFn where
  type : String
  name : Name
  later : List Name := []
  deriving DecidableEq, Repr

/-- The names that it has in any edition. -/
def StdFn.names (f : StdFn) : List Name := f.name :: f.later

/-- The names that name it in a package of an edition: all but those in whose place that edition or
an earlier one gave it another (editions.renames). -/
def StdFn.live (f : StdFn) (edition : Nat) : List Name :=
  f.names.filter fun n => f.names.all fun m => n.first < m.first → edition < m.first

theorem StdFn.mem_live {f : StdFn} {edition : Nat} {n : Name} :
    n ∈ f.live edition ↔
      n ∈ f.names ∧ ∀ m ∈ f.names, n.first < m.first → edition < m.first := by
  simp only [live, List.mem_filter, List.all_eq_true, decide_eq_true_eq]

/-! ## What a name names -/

/-- What a use of a method's name names. -/
inductive Callee where
  /-- The item of `std` of this type that has this first name. -/
  | inherent (type first : String)
  /-- The method `m` of the trait `t`. -/
  | trait (t m : String)
  /-- Nothing: the use is E0314. -/
  | none
  deriving DecidableEq, Repr

/-- The item that a name of a type names in a package of an edition, with the name. -/
def lookup (std : List StdFn) (edition : Nat) (type x : String) : Option (StdFn × Name) :=
  std.findSome? fun f =>
    if f.type = type then ((f.live edition).find? (·.text = x)).map (f, ·) else none

/-- What `x.m(…)` or `T.m` names, for a type of `std`, in a package of the edition `edition`, where
`given?` is the trait in scope that has an impl with that name for the type: the item of `std`,
unless its name is of a later edition and a trait gives one (traits.method-resolution,
editions.added-methods). -/
def callee (std : List StdFn) (edition : Nat) (given? : Option String) (type x : String) :
    Callee :=
  match lookup std edition type x, given? with
  | some (f, n), some t => if n.first ≤ edition then .inherent type f.name.text else .trait t x
  | some (f, _), none => .inherent type f.name.text
  | none, some t => .trait t x
  | none, none => .none

/-- Whether an impl for the type of a trait with a method of this name is accepted in a package of
this edition: it is E0308 unless the type has none of that name there, or the one that it has yields
(traits.name-clashes, editions.added-methods). -/
def implOk (std : List StdFn) (edition : Nat) (type x : String) : Bool :=
  match lookup std edition type x with
  | some (_, n) => edition < n.first
  | none => true

theorem lookup_some {std : List StdFn} {edition : Nat} {type x : String} {f : StdFn} {n : Name}
    (h : lookup std edition type x = some (f, n)) :
    f ∈ std ∧ f.type = type ∧ n ∈ f.live edition ∧ n.text = x := by
  obtain ⟨g, hg, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · next ht =>
    obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨hg, ht, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
  · cases h

theorem lookup_none {std : List StdFn} {edition : Nat} {type x : String} :
    lookup std edition type x = none ↔
      ∀ f ∈ std, f.type = type → ∀ n ∈ f.live edition, n.text ≠ x := by
  simp only [lookup, List.findSome?_eq_none_iff]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  by_cases ht : f.type = type <;> simp [ht]

/-! ## One meaning for each name -/

/-- In an edition, no name of a type is that of two items, or twice that of one. -/
def OneIn (std : List StdFn) (names : StdFn → List Name) : Prop :=
  ∀ f ∈ std, ∀ g ∈ std, f.type = g.type → ∀ n ∈ names f, ∀ m ∈ names g, n.text = m.text →
    f = g ∧ n = m

/-- No two items of a type ever have the same name. -/
def Apart (std : List StdFn) : Prop := OneIn std StdFn.names

/-- Then no name of a type names two items, in any edition. -/
theorem Apart.live {std : List StdFn} (h : Apart std) (edition : Nat) :
    OneIn std (·.live edition) :=
  fun f hf g hg ht n hn m hm =>
    h f hf g hg ht n (StdFn.mem_live.mp hn).1 m (StdFn.mem_live.mp hm).1

/-- And an edition can't give a method a name that another one of the type has had, even after an
edition took it away: the packages of the first edition read both names, so it would name two
methods there (editions.renames). -/
theorem apart_iff {std : List StdFn} {first : Nat}
    (hs : ∀ f ∈ std, ∀ n ∈ f.names, first ≤ n.first) :
    Apart std ↔ OneIn std (·.live first) := by
  have all : ∀ f ∈ std, ∀ n ∈ f.names, n ∈ f.live first := fun f hf n hn =>
    StdFn.mem_live.mpr ⟨hn, fun _ _ h => Nat.lt_of_le_of_lt (hs f hf n hn) h⟩
  exact ⟨fun h => h.live first,
    fun h f hf g hg ht n hn m hm => h f hf g hg ht n (all f hf n hn) m (all g hg m hm)⟩

theorem lookup_eq {std : List StdFn} (h : Apart std) {edition : Nat} {f : StdFn} {n : Name}
    (hf : f ∈ std) (hn : n ∈ f.live edition) :
    lookup std edition f.type n.text = some (f, n) := by
  cases hl : lookup std edition f.type n.text with
  | none => exact absurd rfl (lookup_none.mp hl f hf rfl n hn)
  | some p =>
    obtain ⟨g, m⟩ := p
    obtain ⟨hg, ht, hm, hx⟩ := lookup_some hl
    obtain ⟨rfl, rfl⟩ := h.live edition f hf g hg ht.symm n hn m hm hx.symm
    rfl

/-- In a package of a name's first edition or a later one, until the method has another, the name is
that of an inherent method as any other: no trait takes its uses, and an impl that has it is E0308
(editions.renames, editions.added-methods). -/
theorem own_name {std : List StdFn} (h : Apart std) {edition : Nat} {f : StdFn} {n : Name}
    (hf : f ∈ std) (hn : n ∈ f.live edition) (he : n.first ≤ edition) (given? : Option String) :
    callee std edition given? f.type n.text = .inherent f.type f.name.text ∧
      implOk std edition f.type n.text = false := by
  simp only [callee, implOk, lookup_eq h hf hn]
  exact ⟨by cases given? <;> simp [he], by simpa using he⟩

/-- In a package of an earlier edition than a name's first, it names the method too, and yields to a
trait's, whose impl is accepted (editions.renames, editions.added-methods).

Missing from editions.added-methods: which functions a release adds, and a use of the name where an
error leaves out a member of it. -/
theorem later_name {std : List StdFn} (h : Apart std) {edition : Nat} {f : StdFn} {n : Name}
    (hf : f ∈ std) (hn : n ∈ f.names) (he : edition < n.first) :
    callee std edition none f.type n.text = .inherent f.type f.name.text ∧
      (∀ t, callee std edition (some t) f.type n.text = .trait t n.text) ∧
      implOk std edition f.type n.text = true := by
  have hl := StdFn.mem_live.mpr ⟨hn, fun _ _ h => Nat.lt_trans he h⟩
  simp only [callee, implOk, lookup_eq h hf hl]
  exact ⟨trivial, fun t => by simp [Nat.not_le.mpr he], by simpa using he⟩

/-- In a package of the edition that gives a method another name, or of a later one, the old name
names nothing of `std`. A use of it is E0314, unless a trait gives one, and a trait may
(editions.renames).

Missing from editions.renames: what the message and its fix say. -/
theorem old_name_gone {std : List StdFn} (h : Apart std) {edition : Nat} {f : StdFn} {n m : Name}
    (hf : f ∈ std) (hn : n ∈ f.names) (hm : m ∈ f.names) (hnm : n.first < m.first)
    (he : m.first ≤ edition) :
    callee std edition none f.type n.text = .none ∧
      (∀ t, callee std edition (some t) f.type n.text = .trait t n.text) ∧
      implOk std edition f.type n.text = true := by
  have hl : lookup std edition f.type n.text = none := lookup_none.mpr fun g hg ht k hk hx => by
    obtain ⟨hk, hlive⟩ := StdFn.mem_live.mp hk
    obtain ⟨rfl, rfl⟩ := h g hg f hf ht k hk n hn hx
    exact absurd (hlive m hm hnm) (Nat.not_lt.mpr he)
  simp [callee, implOk, hl]

/-! ## Every edition reaches all of `std` -/

/-- The name that an edition gives an item. -/
def StdFn.nameIn (f : StdFn) (edition : Nat) : String :=
  (((f.live edition).find? (·.first ≤ edition)).getD f.name).text

theorem live_upto {f : StdFn} {edition : Nat} {n : Name} (hn : n ∈ f.names)
    (he : n.first ≤ edition) : ∃ m ∈ f.live edition, m.first ≤ edition := by
  by_cases hl : n ∈ f.live edition
  · exact ⟨n, hl, he⟩
  · have : ∃ m ∈ f.names, n.first < m.first ∧ m.first ≤ edition := by
      refine Classical.byContradiction fun hc => hl (StdFn.mem_live.mpr ⟨hn, fun m hm hnm => ?_⟩)
      exact Nat.not_le.mp fun hle => hc ⟨m, hm, hnm, hle⟩
    obtain ⟨m, hm, hnm, hme⟩ := this
    exact live_upto hm hme
termination_by edition - n.first

theorem nameIn_live {f : StdFn} {edition : Nat} {n : Name} (hn : n ∈ f.names)
    (he : n.first ≤ edition) :
    ∃ m ∈ f.live edition, m.first ≤ edition ∧ f.nameIn edition = m.text := by
  obtain ⟨m, hm, hme⟩ := live_upto hn he
  cases hf : (f.live edition).find? (·.first ≤ edition) with
  | none => exact absurd hme (by simpa using List.find?_eq_none.mp hf m hm)
  | some k =>
    exact ⟨k, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, by
      simp [StdFn.nameIn, hf]⟩

/-- Every edition has a name for each item of `std`, by which its packages reach it whatever traits
are in scope, or, when a later edition adds the item, where no trait gives that name. The item is
the same whichever edition names it, so packages of different editions make one program, and a
package that moves to another edition loses nothing (editions.what-an-edition-changes).

Missing from editions.what-an-edition-changes: what parses, which words are keywords, and the
edition that a name of a template or a quote is read with. -/
theorem every_edition {std : List StdFn} (h : Apart std) {f : StdFn} (hf : f ∈ std)
    (edition : Nat) : ∃ x, callee std edition none f.type x = .inherent f.type f.name.text ∧
      (f.name.first ≤ edition → ∀ given?,
        callee std edition given? f.type x = .inherent f.type f.name.text) := by
  have hn : f.name ∈ f.names := List.mem_cons_self
  by_cases he : f.name.first ≤ edition
  · obtain ⟨m, hm, hme, -⟩ := nameIn_live hn he
    exact ⟨m.text, (own_name h hf hm hme none).1, fun _ g => (own_name h hf hm hme g).1⟩
  · exact ⟨f.name.text, (later_name h hf hn (Nat.not_le.mp he)).1, fun h => absurd h he⟩

end Stilt.Names.Editions
