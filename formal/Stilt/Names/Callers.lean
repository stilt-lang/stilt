import Stilt.Names.Api
import Stilt.Names.Stable

/-!
# Packages and the code that uses them

A package holds more than its API: private items and members, its edition, and proofs that its
limits rely on. A caller is what another package's code read of it when it checked: the item that
each path names and what it needs of the item, the callee of each method call, the types that it
asks for their shape or their name, and what its manifest grants. `Caller.Checks` says when that
code checks against a version of the package, by the rules for paths (`walk`) and for method calls
(traits.method-resolution), which pass over what the package keeps private (program.visibility).
The API is defined from the package (`Package.api`), and `Stilt.Names.Breaks` shows what the API
leaves out and a caller still relies on.

A caller relies on exactly the signatures that it read. So a caller here is the least
tolerant one: code that would check against a changed signature all the same is outside the
model, and versions.change-needed doesn't count on it.
-/

namespace Stilt.Names

/-- A function or a constant of an inherent impl of the type `type` of `module`. -/
structure Member (S : Type) where
  module : ModName
  type : String
  item : Item (Decl S)
  deriving DecidableEq, Repr

/-- An impl of a trait for a type, each by its module and its name. -/
structure Impl (S : Type) where
  trait : ModName × String
  type : ModName × String
  entry : ImplEntry S
  deriving DecidableEq, Repr

/-- A version of a package, its modules named as its dependents name them. -/
structure Package (S : Type) where
  modules : Modules (Decl S)
  tier : ModName → Tier := fun _ => .core
  members : List (Member S) := []
  /-- Its impls that another package can see. The model takes the list as given. -/
  impls : List (Impl S) := []
  /-- What its own code has that a manifest must grant (packages.own-effects). -/
  own : List Own := []
  /-- The year of the edition that its manifest gives, which is no part of its API
  (versions.edition). -/
  edition : Nat := 2027

namespace Package

variable {S : Type}

/-- The items of the inherent impls of a type, private ones included. -/
def membersOf (Q : Package S) (ty : ModName × String) : List (Item (Decl S)) :=
  (Q.members.filter fun k => k.module = ty.1 ∧ k.type = ty.2).map (·.item)

/-- Whether a type is one that other packages see. -/
def seesType (Q : Package S) (ty : ModName × String) : Bool :=
  (named (Q.modules.items ty.1) .type ty.2).any (·.isPub)

/-- Whether other packages see no function or constant `m` of the type: the type has none, or
only a private one, or they don't see the type itself (program.visibility). -/
def NoneSeen (Q : Package S) (ty : ModName × String) (m : String) : Prop :=
  ∀ i, named (Q.membersOf ty) .value m = some i → (i.isPub && Q.seesType ty) = false

/-- What an item gives the API: its kind and what other packages can use of it, when it is
`pub` (versions.outside-api). -/
def entryOf (i : Item (Decl S)) : Option (Entry S) :=
  if i.isPub then some (.item i.kind i.decl) else none

/-- The entry of the API at an address (versions.api). -/
def entry (Q : Package S) : Addr → Option (Entry S)
  | .module m => if m ∈ Q.modules.map (·.name) then some (.module (Q.tier m)) else none
  | .item m s x => (named (Q.modules.items m) s x).bind entryOf
  | .member m t x =>
      if Q.seesType (m, t) then (named (Q.membersOf (m, t)) .value x).bind entryOf else none
  | .impl t ty => (Q.impls.find? fun k => k.trait = t ∧ k.type = ty).map (.impl ·.entry)

/-- The addresses of a package's items, members and impls. -/
def addrs (Q : Package S) : List Addr :=
  Q.modules.map (.module ·.name) ++
    Q.modules.flatMap (fun m => m.items.map fun i => .item m.name i.space i.name) ++
    Q.members.map (fun k => .member k.module k.type k.item.name) ++
    Q.impls.map fun k => .impl k.trait k.type

theorem mem_items {P : Modules (Decl S)} {n : ModName} {i : Item (Decl S)}
    (h : i ∈ P.items n) : ∃ m ∈ P, m.name = n ∧ i ∈ m.items := by
  unfold Modules.items at h
  split at h
  · next m hm => exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm, h⟩
  · simp at h

theorem entry_mem (Q : Package S) (a : Addr) (e : Entry S) (h : Q.entry a = some e) :
    a ∈ Q.addrs := by
  unfold addrs
  simp only [List.mem_append]
  cases a with
  | module m =>
      left; left; left
      simp only [entry] at h
      split at h
      · next hm =>
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨k, hk, rfl⟩
      · simp at h
  | item m s x =>
      left; left; right
      obtain ⟨i, hi, _⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨him, rfl, rfl⟩ := named_mem hi
      obtain ⟨k, hk, rfl, hik⟩ := mem_items him
      exact List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨i, hik, rfl⟩⟩
  | member m t x =>
      left; right
      simp only [entry] at h
      split at h
      · obtain ⟨i, hi, _⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨him, rfl, _⟩ := named_mem hi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp him
        obtain ⟨hk, hmt⟩ := List.mem_filter.mp hk
        simp only [decide_eq_true_eq] at hmt
        exact List.mem_map.mpr ⟨k, hk, by rw [hmt.1, hmt.2]⟩
      · simp at h
  | impl t ty =>
      right
      obtain ⟨k, hk, _⟩ := Option.map_eq_some_iff.mp h
      have := List.find?_some hk
      simp only [decide_eq_true_eq] at this
      exact List.mem_map.mpr ⟨k, List.mem_of_find?_eq_some hk, by rw [this.1, this.2]⟩

/-- A package's API: its `pub` items, their members and its impls, each with what another
package can use of it, the tiers of its modules, and what its own code has that needs a grant
(versions.api).

Missing from versions.api: what each signature holds, which is one value here, and which
impls another package can see, which `impls` takes as given. -/
def api (Q : Package S) : Api S where
  addrs := Q.addrs
  entry := Q.entry
  own := Q.own
  complete := Q.entry_mem

/-- Whether a name starts with a lowercase letter, after any `_`. -/
def lowercase (x : String) : Bool := (x.toList.find? Char.isAlpha).any Char.isLower

/-- The checks of the package itself that callers rely on: a type implements a trait once
(E0304, traits.coherence), a module declares a name once in a namespace (E0208,
declarations.unique-names), a trait and an impl have a method once, the members of a type are
functions and constants, and no type has a `pub` function of the name of one of a trait that it
implements (E0308, traits.name-clashes). A module's name is made of lowercase names
(program.module-names), and what has members, a type or a constant, has none. No other package
declares the types of this one. -/
structure Ok [Signature S] (Q : Package S) : Prop where
  names : ∀ n, (Q.modules.items n).Pairwise fun i j => ¬(i.name = j.name ∧ i.space = j.space)
  coherent : Q.impls.Pairwise fun k l => ¬(k.trait = l.trait ∧ k.type = l.type)
  methods : ∀ n, ∀ i ∈ Q.modules.items n, ∀ p ms, i.decl = .trait p ms →
    ms.Pairwise fun a b => ¬(a.name = b.name)
  noTraits : ∀ ty, ∀ i ∈ Q.membersOf ty, ∀ p ms, i.decl ≠ .trait p ms
  implMethods : ∀ k ∈ Q.impls, k.entry.methods.Pairwise fun a b => ¬(a.1 = b.1)
  plain : ∀ k ∈ Q.impls, ∀ m ∈ k.entry.plain, m ∈ k.entry.methods.map (·.1)
  apart : ∀ k ∈ Q.impls, ∀ m ∈ k.entry.methods.map (·.1), Q.NoneSeen k.type m
  segments : ∀ m ∈ Q.modules, m.name ≠ [] ∧ m.name.all lowercase = true
  cased : ∀ n, ∀ i ∈ Q.modules.items n, i.kind.hasMembers = true → lowercase i.name = false
  mine : ∀ n, ∀ i ∈ Q.modules.items n, Signature.others S (n, i.name) = none

/-- The one impl of a trait for a type is the one the API gives. -/
theorem Ok.impl_entry [Signature S] {Q : Package S} (h : Q.Ok) {k : Impl S} (hk : k ∈ Q.impls) :
    Q.entry (.impl k.trait k.type) = some (.impl k.entry) := by
  simp only [entry]
  cases hf : Q.impls.find? (fun l => decide (l.trait = k.trait ∧ l.type = k.type)) with
  | none => exact absurd (List.find?_eq_none.mp hf k hk) (by simp)
  | some l =>
      have hl := List.find?_some hf
      simp only [decide_eq_true_eq] at hl
      have := eq_of_pairwise (R := fun a b : Impl S => a.trait = b.trait ∧ a.type = b.type)
        (fun _ _ e => ⟨e.1.symm, e.2.symm⟩) h.coherent (List.mem_of_find?_eq_some hf) hk hl
      simp [this]

end Package

/-! ## What a caller needs -/

/-- Facts within limits. A limited fact that the function has must be proved away
(facts.what-proofs-change), and a function used as a value of a type that names the limits
must have no stored call open for one of them (facts.limited-function-values). -/
def Facts.within (f : Facts) (limits : List Fact) (asValue : Bool) : Prop :=
  (∀ x ∈ limits, x ∈ f.has → x ∈ f.proved) ∧ (asValue = true → ∀ x ∈ limits, x ∉ f.stored)

/-- What code that names an item needs of it. -/
inductive Need (S : Type) where
  /-- A function with this signature, called under these limits (facts.without), or used as
  a value of a type that names them. -/
  | fn (sig : S) (limits : List Fact) (asValue : Bool)
  /-- An item that reads the same: a type built or matched, a constant read, an effect
  performed or handled, a macro used. -/
  | shape (s : S)
  /-- An impl of the trait at these arguments that writes these methods, whose other methods, the
  default bodies, the caller uses under these limits. -/
  | impl (params : S) (written : List (String × S)) (limits : List Fact) (asValue : Bool)
  /-- A call of the trait's method through a bound. -/
  | method (name : String) (sig : S)
  deriving DecidableEq, Repr

/-- Whether an item gives what the code that names it needs. -/
def Decl.meets {S : Type} : Decl S → Need S → Prop
  | .fn s f, .fn t w v => s = t ∧ f.within w v
  | .shape s, .shape t => s = t
  | .trait p ms, .impl q written w v => p = q ∧
      (∀ m ∈ ms, m.default = none → ∃ g ∈ written, g.1 = m.name) ∧
        (∀ g ∈ written, ∃ m ∈ ms, m.name = g.1 ∧ m.sig = g.2) ∧
        ∀ m ∈ ms, (∀ g ∈ written, g.1 ≠ m.name) → ∀ f, m.default = some f → f.within w v
  | .trait _ ms, .method x t => ∃ m ∈ ms, m.name = x ∧ m.sig = t
  | _, _ => False

/-- A path in a caller, from the namespace that a `use` of its module names, with the item
that it named when the caller checked, what followed the item, and what it needs of it. -/
structure PathUse (S : Type) where
  start : ModName
  path : List String
  space : Space
  home : ModName
  name : String
  kind : Kind
  rest : List String
  need : Need S
  deriving Repr

/-- The name of a module that is in no package, from which a caller looks at the package's
items: it sees the `pub` ones alone. -/
def outside : ModName := []

/-- A path checks when it names a `pub` item, the one that the caller read, which gives
what the caller needs. -/
def PathUse.Checks {S : Type} (u : PathUse S) (Q : Package S) : Prop :=
  ∃ i, walk Q.modules.items Q.modules.isNamespace outside u.space u.start u.path =
      .item u.home i u.rest ∧
    i.isPub = true ∧ i.name = u.name ∧ i.kind = u.kind ∧ i.decl.meets u.need

/-- A function or a constant of a type, written `Type.x`, and what it needs of it. -/
structure MemberUse (S : Type) where
  type : ModName × String
  name : String
  need : Need S
  deriving Repr

/-- `Type.x` checks when the type, which the caller sees, has a `pub` member `x` that gives
what the caller needs. -/
def MemberUse.Checks {S : Type} (u : MemberUse S) (Q : Package S) : Prop :=
  Q.seesType u.type = true ∧ ∃ i, named (Q.membersOf u.type) .value u.name = some i ∧
    i.isPub = true ∧ i.decl.meets u.need

/-- A type that meets a bound `T: Trait` through an impl of the package, as this signature
says, and the methods of the impl that the code runs, each under its limits. -/
structure ImplUse (S : Type) where
  trait : ModName × String
  type : ModName × String
  head : S
  runs : List (String × List Fact × Bool)
  deriving Repr

/-- The bound is met when the impl is there, for the same types, with those methods. -/
def ImplUse.Checks {S : Type} (u : ImplUse S) (Q : Package S) : Prop :=
  ∃ k ∈ Q.impls, k.trait = u.trait ∧ k.type = u.type ∧ k.entry.head = u.head ∧
    ∀ r ∈ u.runs, ∃ f, (r.1, f) ∈ k.entry.methods ∧ f.within r.2.1 r.2.2

/-! ## Method calls -/

/-- What a method call runs. -/
inductive Callee where
  /-- A function of an inherent impl of the receiver's type. -/
  | inherent
  /-- The method of the impl of a trait. -/
  | impl (trait : ModName × String)
  /-- The value of a field of the receiver. -/
  | field
  deriving DecidableEq, Repr

/-- An impl that the caller writes itself, or that another package of the program does, of a trait
for a type of the package, with a method that it gives. -/
structure OwnImpl where
  trait : ModName × String
  type : ModName × String
  method : String
  deriving DecidableEq, Repr

/-- Whether the trait `t`, in scope, gives the type `ty` a method `m`, by an impl of the
package or of the caller (traits.traits-in-scope). -/
def Package.gives {S : Type} (Q : Package S) (own : List OwnImpl)
    (scope : List (ModName × String)) (ty : ModName × String) (m : String)
    (t : ModName × String) : Prop :=
  t ∈ scope ∧ ((∃ k ∈ Q.impls, k.trait = t ∧ k.type = ty ∧ m ∈ k.entry.methods.map (·.1)) ∨
    ⟨t, ty, m⟩ ∈ own)

/-- What the call `x.m(…)` runs, for a receiver of the type `ty`: an inherent function `m` first,
then the method of the one trait in scope that gives one, then a field `m` that can be called
(traits.method-resolution). Two traits that give one are E0319 (traits.ambiguous-methods). A
function without `self` that is found first is E0314, though the type has a field `m`. A private
inherent function takes no call from a trait or a field, and is E0213 where there is neither
(program.visibility). A private trait takes no call from them either, and has no callee here
(traits.private-traits).

Missing from traits.private-traits: a call that finds nothing else, and names the method of a
private trait, which a caller can rely on in no version. -/
inductive Calls {S : Type} [Signature S] (Q : Package S) (own : List OwnImpl)
    (scope : List (ModName × String)) (ty : ModName × String) (m : String) : Callee → Prop
  | inherent {i s f} : named (Q.membersOf ty) .value m = some i → i.isPub = true →
      Q.seesType ty = true → i.decl = .fn s f → Signature.takesSelf s = true →
      Calls Q own scope ty m .inherent
  | impl {t} : Q.NoneSeen ty m → Q.gives own scope ty m t →
      (∀ t', Q.gives own scope ty m t' → t' = t) →
      (∀ k ∈ Q.impls, k.trait = t → k.type = ty → k.entry.plain.contains m = false) →
      Calls Q own scope ty m (.impl t)
  | field : Q.NoneSeen ty m → (∀ t, ¬Q.gives own scope ty m t) →
      m ∈ Q.api.callable ty → Calls Q own scope ty m .field

/-- `T.shape()` or `T.name()`, by the name `m`, is the query of `std.meta`: the code can name the
type, and neither the type nor a trait gives it a function of that name, which would be found first
(meta.shape-and-name). -/
structure Queries {S : Type} [Signature S] (Q : Package S) (own : List OwnImpl)
    (ty : ModName × String) (m : String) : Prop where
  query : m = "shape" ∨ m = "name"
  known : Q.api.names ty = true
  inherent : Q.NoneSeen ty m
  impls : ∀ k ∈ Q.impls, k.type = ty → m ∉ k.entry.methods.map (·.1)
  own : ∀ o ∈ own, o.type = ty → o.method ≠ m

/-- A method call in a caller: the receiver's type, the traits in scope, what the call ran when the
caller checked, its signature and its limits. -/
structure MethodUse (S : Type) where
  type : ModName × String
  method : String
  scope : List (ModName × String)
  callee : Callee
  sig : S
  limits : List Fact
  deriving Repr

/-- A method call checks when it runs what the caller read, within its limits. -/
def MethodUse.Checks {S : Type} [Signature S] (u : MethodUse S) (own : List OwnImpl)
    (Q : Package S) : Prop :=
  Calls Q own u.scope u.type u.method u.callee ∧
    match u.callee with
    | .inherent => ∀ i, named (Q.membersOf u.type) .value u.method = some i →
        i.decl.meets (.fn u.sig u.limits false)
    | .impl t => ∀ k ∈ Q.impls, k.trait = t → k.type = u.type →
        ∀ f, (u.method, f) ∈ k.entry.methods → f.within u.limits false
    | .field => True

/-- The code of another package that uses this one, by what it read when it checked, with
the grants of its manifest's entry (packages.grants) and the last tier that its
implementation supports (program.unsupported-tiers). -/
structure Caller (S : Type) where
  paths : List (PathUse S) := []
  members : List (MemberUse S) := []
  bounds : List (ImplUse S) := []
  calls : List (MethodUse S) := []
  own : List OwnImpl := []
  /-- The types that it asks for their shape or their name, each with the query's name. -/
  queries : List ((ModName × String) × String) := []
  imports : List ModName := []
  supports : Tier := .systems
  grants : List Grant := [.io, .unsafeCode]

/-- A manifest that grants `io` and `unsafe` grants everything. -/
@[simp] theorem ungranted_all (own : List Own) : ungranted [.io, .unsafeCode] own = [] :=
  ungranted_nil.mpr fun o _ => by cases o <;> rfl

/-- The caller checks against a version of the package. An impl of its own is E0308 when
the type has an inherent function of its method's name that the caller sees: it passes over a
private one (traits.name-clashes). -/
structure Caller.Checks {S : Type} [Signature S] (c : Caller S) (Q : Package S) : Prop where
  paths : ∀ u ∈ c.paths, u.Checks Q
  members : ∀ u ∈ c.members, u.Checks Q
  bounds : ∀ u ∈ c.bounds, u.Checks Q
  calls : ∀ u ∈ c.calls, u.Checks c.own Q
  own : ∀ o ∈ c.own, Q.NoneSeen o.type o.method
  queries : ∀ u ∈ c.queries, Queries Q c.own u.1 u.2
  imports : ∀ m ∈ c.imports, m ∈ Q.modules.map (·.name) ∧ Q.tier m ≤ c.supports
  grants : ungranted c.grants Q.own = []

end Stilt.Names
