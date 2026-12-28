/-!
# Methods that a release adds to `std`

Within an edition, no accepted program changes what a name refers to
(versions.programs-kept). A release that adds a function to a type of `std` would break
that, where a program has a trait's method of the same name for the type. So an added
function has a first edition, and in a package of an earlier one it yields to a trait's
(editions.added-methods). This file proves that this is enough (`release_keeps`), and
finds where a package that moves to the later edition changes meaning (`moved`).
-/

namespace Stilt.Names.Added

/-- A function or a constant of an inherent `impl` block of `std`, with the year of its
first edition (editions.added-methods). -/
structure StdFn where
  type : String
  name : String
  first : Nat := 2027
  deriving DecidableEq, Repr

/-- What a call or a member names. -/
inductive Callee where
  | inherent (f : StdFn)
  | trait (t : String)
  | none
  deriving DecidableEq, Repr

/-- What `x.m(…)` or `T.m` names, for a type of `std`, in a package of the edition
`edition`, where `given` is the trait in scope that has an impl with that name for the
type: the inherent function, unless it yields and a trait gives one
(traits.method-resolution, editions.added-methods). -/
def callee (std : List StdFn) (edition : Nat) (given? : Option String) (type name : String) :
    Callee :=
  match std.find? (fun f => f.type = type ∧ f.name = name) with
  | some f => if f.first ≤ edition then .inherent f else match given? with
      | some t => .trait t
      | none => .inherent f
  | none => match given? with
      | some t => .trait t
      | none => .none

/-- Whether the impl of a trait with a method of this name for the type is accepted in a
package of this edition: it is E0308 unless the inherent function yields
(traits.name-clashes, editions.added-methods). -/
def implOk (std : List StdFn) (edition : Nat) (type name : String) : Bool :=
  (std.filter fun f => f.type = type ∧ f.name = name).all (edition < ·.first)

/-- A release adds functions whose first edition is later than the edition of a package,
after those that there were. The package's calls that named something name it still, and its
impls that were accepted are (versions.programs-kept, editions.added-methods).

Missing from versions.programs-kept: diagnostics, output and exit status, the words that a
feature needs, and the versions that manifests select. -/
theorem release_keeps {std more : List StdFn} {edition : Nat} {given? : Option String}
    {type name : String} (hm : ∀ f ∈ more, edition < f.first)
    (h : callee std edition given? type name ≠ .none) :
    callee (std ++ more) edition given? type name = callee std edition given? type name := by
  unfold callee at *
  rw [List.find?_append]
  cases hs : std.find? (fun f => f.type = type ∧ f.name = name) with
  | some f => simp
  | none =>
      simp only [hs] at h
      cases given? with
      | none => simp at h
      | some t =>
          cases hf : more.find? (fun f => f.type = type ∧ f.name = name) with
          | none => simp
          | some f =>
              have := hm f (List.mem_of_find?_eq_some hf)
              simp [Nat.not_le.mpr this]

/-- And the impls that the package wrote are still accepted. -/
theorem release_keeps_impls {std more : List StdFn} {edition : Nat} {type name : String}
    (hm : ∀ f ∈ more, edition < f.first) (h : implOk std edition type name = true) :
    implOk (std ++ more) edition type name = true := by
  simp only [implOk, List.filter_append, List.all_append, Bool.and_eq_true] at *
  refine ⟨h, List.all_eq_true.mpr fun f hf => ?_⟩
  simpa using hm f (List.mem_filter.mp hf).1

/-- Without the rule, an added function takes a trait's calls: a release may not add one
whose first edition is the package's own or an earlier one. -/
example : callee [] 2027 (some "Pop") "List" "pop_at" = .trait "Pop" ∧
    callee [⟨"List", "pop_at", 2027⟩] 2027 (some "Pop") "List" "pop_at" ≠ .trait "Pop" := by
  decide

/-- `List.pop_at`, whose first edition is 2028: in edition 2027 it yields to a trait's, and
a package without one calls it. -/
example : callee [⟨"List", "pop_at", 2028⟩] 2027 (some "Pop") "List" "pop_at" = .trait "Pop" ∧
    callee [⟨"List", "pop_at", 2028⟩] 2027 none "List" "pop_at" =
      .inherent ⟨"List", "pop_at", 2028⟩ := by decide

/-- A package that moves to another edition keeps what a call names, unless a trait gives
the call and an added function's first edition lies between the two. -/
theorem moved_keeps {std : List StdFn} {old new : Nat} {given? : Option String}
    {type name : String} (hon : old ≤ new)
    (h : given? = none ∨ ∀ f ∈ std, f.type = type → f.name = name →
      f.first ≤ old ∨ new < f.first) :
    callee std new given? type name = callee std old given? type name := by
  unfold callee
  cases hs : std.find? (fun f => f.type = type ∧ f.name = name) with
  | none => rfl
  | some f =>
      have hf := List.find?_some hs
      simp only [decide_eq_true_eq] at hf
      rcases h with rfl | h
      · simp only [ite_self]
      · rcases h f (List.mem_of_find?_eq_some hs) hf.1 hf.2 with h | h
        · simp [h, Nat.le_trans h hon]
        · simp [Nat.not_le.mpr h, Nat.not_le.mpr (Nat.lt_of_le_of_lt hon h)]

/-- Outside that, it does change, and nothing says so when the impl is a dependency's. The
dependency is of edition 2027, where its impl is accepted. A package that calls the trait's
`pop_at` and that `stilt migrate` moves to 2028 has no renamed method to rewrite, checks,
and calls the method of `std` (editions.migrate). -/
theorem moved :
    let std : List StdFn := [⟨"List", "pop_at", 2028⟩]
    implOk std 2027 "List" "pop_at" = true ∧
      callee std 2027 (some "Pop") "List" "pop_at" = .trait "Pop" ∧
      callee std 2028 (some "Pop") "List" "pop_at" = .inherent ⟨"List", "pop_at", 2028⟩ := by
  decide

/-- When the impl is the package's own, the move is an error at it, and nothing changes
silently (traits.name-clashes). -/
example : implOk [⟨"List", "pop_at", 2028⟩] 2028 "List" "pop_at" = false := by decide

end Stilt.Names.Added
