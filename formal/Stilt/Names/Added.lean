import Stilt.Names.Migrate

/-!
# Names that a release adds to `std`

Within an edition, no accepted program changes what a name refers to (versions.programs-kept). A
release that adds a function to a type of `std`, or a new name for one, would break that where a
program has a trait's method of the same name for the type. So an added name has a first edition,
which comes after those of the packages there are, and in a package of an earlier edition it yields
to a trait's method (editions.added-methods). This file proves that this is enough, for the uses of
a package (`release_keeps`) and for its impls (`release_keeps_impls`).
-/

namespace Stilt.Names.Added

open Editions

/-- The item with more names. -/
def more (f : StdFn) (names : List Name) : StdFn := ⟨f.type, f.name, f.later ++ names⟩

/-- A release's `std` is the one before it, where an item may have more names, and more items. The
first edition of each added name is later than `edition`. -/
structure Grows (old new : List StdFn) (edition : Nat) : Prop where
  keeps : ∀ f ∈ old, ∃ names, more f names ∈ new ∧ ∀ n ∈ names, edition < n.first
  adds : ∀ g ∈ new, (∀ n ∈ g.names, edition < n.first) ∨
    ∃ f ∈ old, ∃ names, g = more f names ∧ ∀ n ∈ names, edition < n.first

/-- In a package of the edition, the added names stand beside those that there were. -/
theorem mem_live_more {f : StdFn} {names : List Name} {edition : Nat} {n : Name}
    (hn : ∀ n ∈ names, edition < n.first) :
    n ∈ (more f names).live edition ↔ n ∈ f.live edition ∨ n ∈ names := by
  have hm : ∀ m, m ∈ (more f names).names ↔ m ∈ f.names ∨ m ∈ names := fun m => by
    simp [more, StdFn.names, or_assoc]
  simp only [StdFn.mem_live, hm]
  constructor
  · rintro ⟨h | h, hl⟩
    · exact .inl ⟨h, fun m hf => hl m (.inl hf)⟩
    · exact .inr h
  · rintro (⟨h, hl⟩ | h)
    · exact ⟨.inl h, fun m hm' h1 => hm'.elim (hl m · h1) (hn m)⟩
    · exact ⟨.inr h, fun m _ h1 => Nat.lt_trans (hn n h) h1⟩

/-- A name that named an item names it still, and one that named none names one only as an added
name does. -/
theorem lookup_grows {old new : List StdFn} {edition : Nat} (ha : Apart new)
    (hg : Grows old new edition) (type x : String) :
    (∀ f n, lookup old edition type x = some (f, n) →
      ∃ names, lookup new edition type x = some (more f names, n)) ∧
    (lookup old edition type x = none →
      ∀ g n, lookup new edition type x = some (g, n) → edition < n.first) := by
  constructor
  · intro f n h
    obtain ⟨hf, rfl, hn, rfl⟩ := lookup_some h
    obtain ⟨names, hm, hl⟩ := hg.keeps f hf
    exact ⟨names, lookup_eq ha hm ((mem_live_more hl).mpr (.inl hn))⟩
  · intro h g n h'
    obtain ⟨hg', rfl, hn, rfl⟩ := lookup_some h'
    rcases hg.adds g hg' with ha' | ⟨f, hf, names, rfl, hl⟩
    · exact ha' n (StdFn.mem_live.mp hn).1
    · rcases (mem_live_more hl).mp hn with hn | hn
      · exact absurd rfl (lookup_none.mp h f hf rfl n hn)
      · exact hl n hn

/-- A release adds functions, and new names, whose first editions are later than the edition of a
package. Each use of the package that named something names it still (versions.programs-kept,
editions.added-methods).

Missing from versions.programs-kept: diagnostics, output and exit status, the words that a feature
needs, and the versions that manifests select. -/
theorem release_keeps {old new : List StdFn} {edition : Nat} (ha : Apart new)
    (hg : Grows old new edition) {given? : Option String} {type x : String}
    (h : callee old edition given? type x ≠ .none) :
    callee new edition given? type x = callee old edition given? type x := by
  obtain ⟨some', none'⟩ := lookup_grows ha hg type x
  cases hl : lookup old edition type x with
  | some p =>
    obtain ⟨names, hl'⟩ := some' p.1 p.2 hl
    cases given? <;> simp [callee, hl, hl', more]
  | none =>
    cases given? with
    | none => simp [callee, hl] at h
    | some t =>
      cases hl' : lookup new edition type x with
      | none => simp [callee, hl, hl']
      | some q => simp [callee, hl, hl', Nat.not_le.mpr (none' hl q.1 q.2 hl')]

/-- And the impls that the package wrote are still accepted (traits.name-clashes). -/
theorem release_keeps_impls {old new : List StdFn} {edition : Nat} (ha : Apart new)
    (hg : Grows old new edition) {type x : String} (h : implOk old edition type x = true) :
    implOk new edition type x = true := by
  obtain ⟨some', none'⟩ := lookup_grows ha hg type x
  cases hl : lookup old edition type x with
  | some p =>
    obtain ⟨names, hl'⟩ := some' p.1 p.2 hl
    simpa [implOk, hl, hl'] using h
  | none =>
    cases hl' : lookup new edition type x with
    | none => simp [implOk, hl']
    | some q => simpa [implOk, hl'] using none' hl q.1 q.2 hl'

/-- Without the rule, an added function takes a trait's calls: a release may not add one whose first
edition is the package's own or an earlier one. -/
example :
    callee [] 2027 (some "Pop") "List" "pop_at" = .trait "Pop" "pop_at" ∧
      callee [⟨"List", ⟨"pop_at", 2027⟩, []⟩] 2027 (some "Pop") "List" "pop_at" ≠
        .trait "Pop" "pop_at" := by
  decide

/-- `List.pop_at`, whose first edition is 2028. In edition 2027 it yields to a trait's, whose impl
is accepted, and a package without one calls it. In edition 2028 a package's own impl of the trait
is E0308 (editions.added-methods). -/
example :
    callee std2028 2027 (some "Pop") "List" "pop_at" = .trait "Pop" "pop_at" ∧
      implOk std2028 2027 "List" "pop_at" = true ∧
      callee std2028 2027 none "List" "pop_at" = .inherent "List" "pop_at" ∧
      implOk std2028 2028 "List" "pop_at" = false := by
  decide +kernel

end Stilt.Names.Added
