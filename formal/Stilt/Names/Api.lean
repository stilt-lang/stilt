import Stilt.Names.Scope
import Stilt.Names.Tiers
import Stilt.Names.Grants

/-!
# A package's API, and the change that a version needs

An API holds what another package can use, each entry at its address (versions.api), and the
change from one API to another needs a new major version, a new minor one or nothing
(versions.change-needed). This file defines the change as the toolchain computes it, entry
by entry, and proves that "needs no new major version" is a preorder on APIs
(`Api.keeps_refl`, `Api.keeps_trans`), which is what lets a repository check each version
against the one before it only, while a selection compares two versions far apart.

A signature, a type's fields or variants, an effect's operations and a macro's patterns are
values of a type `S`, compared for equality: the model holds what they say without the
names of generics and parameters, which are no part of the API. A `Signature S` reads of them the
two things that decide what an added function takes over: whether a function takes `self`, and
which fields of a type a call can call.
-/

namespace Stilt.Names

/-- What signatures say of calls, and what the types of other packages have. A program has one
version of each package (versions.selection), so two versions of one package are compared with the
same types of the others. -/
class Signature (S : Type) where
  /-- Whether a function of this signature takes `self` (versions.api). -/
  takesSelf : S → Bool
  /-- The fields of a type of this shape whose type is a function type or a type parameter: those
  that `x.f(…)` can call (traits.method-resolution). -/
  callable : S → List String
  /-- The same fields of a type of another package, and `none` for a type that no other package
  declares. -/
  others : ModName × String → Option (List String)

/-- The facts that a `without` can name and that callers inherit
(versions.limitable-facts).

Missing from versions.limitable-facts: that a caller inherits each of them. -/
inductive Fact where
  | panic | overflow | alloc | div | copy | locks
  | fs | net | clock | env | console | rand | spawn | exec
  deriving DecidableEq, Repr

/-- The other facts that a compiler infers of a function, which no caller inherits and no version's
number counts (versions.facts-in-api): what it consumes, its bindings' modes, what its views read
and its bindings write, its in-place parameters, its atomic counts, the type parameters that it
reflects on, whether it is exported to C, a type's cycles, and `unsafe` and `foreign`. -/
inductive Unlisted where
  | consumes (parameter : Nat) | inPlace (parameter : Nat) | reflects (parameter : Nat)
  | mode (binding : String) | reads (view place : String) | writes (binding place : String)
  | atomic (operation : String) | exported | cycle (type : String) | unsafeCode | foreignCode
  deriving DecidableEq, Repr

/-- What a function, a method or a default body has of the facts. -/
structure Facts where
  /-- The limitable facts it has when verification proves nothing. -/
  has : List Fact := []
  /-- The limits for which it has a stored call open (versions.limitable-facts). -/
  stored : List Fact := []
  /-- The facts among `has` that verification proves away, which limits read and the API
  doesn't. -/
  proved : List Fact := []
  /-- The facts that no version's number counts. -/
  others : List Unlisted := []
  deriving DecidableEq, Repr

/-- A function or a constant that a trait declares: its signature or its type, and the facts of its
default when it has one, none for a constant's. -/
structure Method (S : Type) where
  name : String
  sig : S
  default : Option Facts
  deriving DecidableEq, Repr

/-- What another package can use of an item or a member. -/
inductive Decl (S : Type) where
  /-- A function: its signature and its facts. -/
  | fn (sig : S) (facts : Facts)
  /-- A trait: its parameters, and its functions and constants. -/
  | trait (params : S) (methods : List (Method S))
  /-- Any other item: a type with its fields or variants, a variant with its payload, a
  constant's type, an effect with its operations, or a macro's patterns or signature. -/
  | shape (s : S)
  deriving DecidableEq, Repr

/-- An impl of a trait that another package can see: its trait's arguments, its type and its bounds,
as one signature, and the facts of each function that the trait gives the type, a default body's
included. -/
structure ImplEntry (S : Type) where
  head : S
  methods : List (String × Facts)
  /-- Those of its functions that take no `self`. -/
  plain : List String := []
  deriving DecidableEq, Repr

/-- The address of an entry: a module, an item of one in a namespace, a member of an
inherent impl of a type, or an impl of a trait for a type. -/
inductive Addr where
  | module (m : ModName)
  | item (m : ModName) (s : Space) (x : String)
  | member (m : ModName) (type x : String)
  | impl (trait type : ModName × String)
  deriving DecidableEq, Repr

/-- An entry of an API (versions.api). -/
inductive Entry (S : Type) where
  | module (tier : Tier)
  | item (kind : Kind) (decl : Decl S)
  | impl (i : ImplEntry S)
  deriving DecidableEq, Repr

/-- A package's API: its entries, at the addresses `addrs`, and what its own code has that needs a
grant: capabilities, `io` without one, an `unsafe` block (packages.own-effects,
c.unsafe-in-api). -/
structure Api (S : Type) where
  addrs : List Addr
  entry : Addr → Option (Entry S)
  own : List Own
  complete : ∀ a e, entry a = some e → a ∈ addrs

/-! ## Changes -/

/-- What a change needs, least first (versions.change-needed). -/
inductive Change where
  | patch | minor | major
  deriving DecidableEq, Repr

/-- The greater of two needs. -/
def Change.max : Change → Change → Change
  | .major, _ | _, .major => .major
  | .minor, _ | _, .minor => .minor
  | .patch, .patch => .patch

/-- The greatest of some needs. -/
def Change.all (cs : List Change) : Change := cs.foldr .max .patch

theorem Change.max_eq_major {a b : Change} : a.max b = .major ↔ a = .major ∨ b = .major := by
  cases a <;> cases b <;> simp [Change.max]

theorem Change.max_eq_patch {a b : Change} : a.max b = .patch ↔ a = .patch ∧ b = .patch := by
  cases a <;> cases b <;> simp [Change.max]

theorem Change.all_eq_major {cs : List Change} : Change.all cs = .major ↔ .major ∈ cs := by
  induction cs with
  | nil => simp [Change.all]
  | cons c cs ih =>
      have : Change.all (c :: cs) = c.max (Change.all cs) := rfl
      rw [this, Change.max_eq_major, ih, List.mem_cons]
      exact or_congr_left ⟨Eq.symm, Eq.symm⟩

theorem Change.all_eq_patch {cs : List Change} :
    Change.all cs = .patch ↔ ∀ c ∈ cs, c = .patch := by
  induction cs with
  | nil => simp [Change.all]
  | cons c cs ih =>
      have : Change.all (c :: cs) = c.max (Change.all cs) := rfl
      rw [this, Change.max_eq_patch, ih]; simp

/-- `.major` when `b`, and nothing otherwise. -/
def breaks (b : Bool) : Change := if b then .major else .patch

/-- `.minor` when `b`, and nothing otherwise. -/
def adds (b : Bool) : Change := if b then .minor else .patch

@[simp] theorem breaks_major {b : Bool} : breaks b = .major ↔ b = true := by
  cases b <;> simp [breaks]
@[simp] theorem breaks_patch {b : Bool} : breaks b = .patch ↔ b = false := by
  cases b <;> simp [breaks]
@[simp] theorem adds_major {b : Bool} : adds b = .major ↔ False := by
  cases b <;> simp [adds]
@[simp] theorem adds_patch {b : Bool} : adds b = .patch ↔ b = false := by
  cases b <;> simp [adds]

/-- Whether `xs` holds something that `ys` doesn't. -/
def beyond {β : Type} [DecidableEq β] (xs ys : List β) : Bool := xs.any (fun x => x ∉ ys)

theorem beyond_false {β : Type} [DecidableEq β] {xs ys : List β} :
    beyond xs ys = false ↔ ∀ x ∈ xs, x ∈ ys := by simp [beyond]

/-- A gained fact, or a stored call open for one more limit, needs a new major version, and
a lost one a new minor version. What verification proves counts for nothing
(versions.change-needed). -/
def Facts.change (f g : Facts) : Change :=
  .all [breaks (beyond g.has f.has), breaks (beyond g.stored f.stored),
    adds (beyond f.has g.has), adds (beyond f.stored g.stored)]

/-- A trait's method: a changed signature or a lost default body breaks the impls of other
packages, and a gained default body breaks none. -/
def Method.change {S : Type} [DecidableEq S] (m n : Method S) : Change :=
  .max (breaks (m.sig ≠ n.sig)) <| match m.default, n.default with
    | some f, some g => f.change g
    | some _, none => .major
    | none, some _ => .minor
    | none, none => .patch

/-- The changes of the methods of a trait, by name: a method removed or added needs a new
major version. -/
def methodsChange {S : Type} [DecidableEq S] (ms ns : List (Method S)) : Change :=
  .max (.all (ms.map fun m => match ns.find? (·.name = m.name) with
      | some n => m.change n
      | none => .major))
    (breaks (beyond (ns.map (·.name)) (ms.map (·.name))))

/-- The change of what another package can use of an item: anything but a function's facts and a
trait's defaults must stay the same. -/
def Decl.change {S : Type} [DecidableEq S] : Decl S → Decl S → Change
  | .fn s f, .fn t g => .max (breaks (s ≠ t)) (f.change g)
  | .trait p ms, .trait q ns => .max (breaks (p ≠ q)) (methodsChange ms ns)
  | .shape s, .shape t => breaks (s ≠ t)
  | _, _ => .major

/-- The change of an impl: its trait's arguments, its type and its bounds stay, no function goes or
changes whether it takes `self`, and none gains a fact. -/
def ImplEntry.change {S : Type} [DecidableEq S] (i j : ImplEntry S) : Change :=
  .max (breaks (i.head ≠ j.head)) <|
    .max (.all (i.methods.map fun m => match j.methods.find? (·.1 = m.1) with
      | some n => .max (breaks (i.plain.contains m.1 != j.plain.contains m.1)) (m.2.change n.2)
      | none => .major))
    (adds (beyond (j.methods.map (·.1)) (i.methods.map (·.1))))

/-- The change of an entry at one address. A module's tier may fall, and not rise. -/
def Entry.change {S : Type} [DecidableEq S] : Entry S → Entry S → Change
  | .module t, .module u => .max (breaks ¬(u ≤ t)) (adds (u ≠ t))
  | .item k d, .item l e => .max (breaks (k ≠ l)) (d.change e)
  | .impl i, .impl j => i.change j
  | _, _ => .major

/-! ### What an added function takes over -/

/-- The type whose functions an entry at this address gives. -/
def Addr.owner : Addr → Option (ModName × String)
  | .member m t _ => some (m, t)
  | .impl _ ty => some ty
  | _ => none

/-- The functions that an entry gives its type, each with whether it takes `self`: that of an
inherent impl, or those of the impl of a trait. -/
def Entry.functions {S : Type} [Signature S] : Addr → Option (Entry S) → List (String × Bool)
  | .member _ _ x, some (.item _ (.fn s _)) => [(x, Signature.takesSelf s)]
  | .impl _ _, some (.impl i) => i.methods.map fun m => (m.1, !i.plain.contains m.1)
  | _, _ => []

/-- Whether code that uses the API, and no later version of it, can name the type: another package
has it, or the API does. -/
def Api.names {S : Type} [Signature S] (A : Api S) (ty : ModName × String) : Bool :=
  (Signature.others S ty).isSome || (A.entry (.item ty.1 .type ty.2)).isSome

/-- The fields of a type that a call can call. -/
def Api.callable {S : Type} [Signature S] (A : Api S) (ty : ModName × String) : List String :=
  match Signature.others S ty with
  | some fs => fs
  | none => match A.entry (.item ty.1 .type ty.2) with
    | some (.item _ (.shape s)) => Signature.callable s
    | _ => []

/-- Whether a function that a type gains takes what named something else before: a method, the
calls of a field of its name, and a function without `self`, the `T.shape()` and `T.name()` of
`std.meta` (traits.method-resolution, meta.shape-and-name). -/
def Api.takenBy {S : Type} [Signature S] (B : Api S) (ty : ModName × String)
    (f : String × Bool) : Bool :=
  if f.2 then (B.callable ty).contains f.1 else f.1 == "shape" || f.1 == "name"

/-- Whether a path that goes on after the name of this item can name something: that of a constant
or a variant, whose value has members (declarations.name-lookup). -/
def Entry.isValue {S : Type} : Option (Entry S) → Bool
  | some (.item .const _) | some (.item .variant _) => true
  | _ => false

/-- Whether what `B` adds at an address takes over names that code written against `A` uses: a type,
a trait or an effect those of a constant or a variant of its name, and a function that a type gains
what `Api.takenBy` says. Nothing named a type that `B` adds as well (versions.change-needed). -/
def Api.takes {S : Type} [Signature S] (A B : Api S) (a : Addr) : Bool :=
  match a with
  | .item m .type x =>
      (A.entry a).isNone && (B.entry a).isSome && Entry.isValue (A.entry (.item m .value x))
  | _ => match a.owner with
    | some ty => A.names ty && (Entry.functions a (B.entry a)).any fun f =>
        !(Entry.functions a (A.entry a)).any (·.1 == f.1) && B.takenBy ty f
    | none => false

/-- The change that a version needs from the API `A` to the API `B` (versions.change-needed): what
is removed needs a new major version, what is added a new minor one, or a major one when it takes
over a name that had a meaning, what is in both what its change needs, and own code that gains
something that a manifest must grant a new major version. -/
def Api.change {S : Type} [DecidableEq S] [Signature S] (A B : Api S) : Change :=
  .all <|
    (A.addrs.map fun a => match A.entry a, B.entry a with
      | some e, some e' => e.change e'
      | some _, none => .major
      | none, _ => .patch) ++
    (B.addrs.map fun a => adds ((A.entry a).isNone && (B.entry a).isSome)) ++
    (B.addrs.map fun a => breaks (A.takes B a)) ++
    [breaks (beyond B.own A.own), adds (beyond A.own B.own)]

/-! ## No new major version -/

/-- A fact that `g` has, `f` has, and so for the stored calls open. -/
theorem Facts.keeps_iff {f g : Facts} : f.change g ≠ .major ↔
    (∀ x ∈ g.has, x ∈ f.has) ∧ ∀ x ∈ g.stored, x ∈ f.stored := by
  rw [← beyond_false, ← beyond_false]
  unfold Facts.change
  rw [ne_eq, Change.all_eq_major]
  simp [eq_comm (a := Change.major)]

theorem Method.keeps_iff {S : Type} [DecidableEq S] {m n : Method S} :
    m.change n ≠ .major ↔ m.sig = n.sig ∧
      ∀ f, m.default = some f → ∃ g, n.default = some g ∧ f.change g ≠ .major := by
  unfold Method.change
  rw [ne_eq, Change.max_eq_major]
  cases m.default <;> cases n.default <;> simp

/-- The methods of a trait keep what they had: each is in both, with one signature, and has
a default body where it had one, with no gained fact. -/
theorem methodsKeep_iff {S : Type} [DecidableEq S] {ms ns : List (Method S)} :
    methodsChange ms ns ≠ .major ↔
      (∀ m ∈ ms, ∃ n, ns.find? (·.name = m.name) = some n ∧ m.change n ≠ .major) ∧
        ∀ n ∈ ns, ∃ m ∈ ms, m.name = n.name := by
  unfold methodsChange
  rw [ne_eq, Change.max_eq_major, not_or, Change.all_eq_major, breaks_major,
    Bool.not_eq_true, beyond_false]
  refine and_congr ?_ (by simp)
  simp only [List.mem_map, not_exists, not_and]
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  cases ns.find? (·.name = m.name) <;> simp

theorem ImplEntry.keeps_iff {S : Type} [DecidableEq S] {i j : ImplEntry S} :
    i.change j ≠ .major ↔ i.head = j.head ∧ ∀ m ∈ i.methods, ∃ n,
      j.methods.find? (·.1 = m.1) = some n ∧ i.plain.contains m.1 = j.plain.contains m.1 ∧
        m.2.change n.2 ≠ .major := by
  unfold ImplEntry.change
  rw [ne_eq, Change.max_eq_major, Change.max_eq_major, not_or, not_or, Change.all_eq_major,
    breaks_major, adds_major]
  refine and_congr (by simp) ⟨fun h => ?_, fun h => ⟨?_, by simp⟩⟩
  · intro m hm
    have := fun e => h.1 (List.mem_map.mpr ⟨m, hm, e⟩)
    cases hf : j.methods.find? (·.1 = m.1) with
    | none => simp [hf] at this
    | some n =>
        simp only [hf, Change.max_eq_major, breaks_major] at this
        obtain ⟨h1, h2⟩ := not_or.mp this
        exact ⟨n, rfl, by simpa using h1, h2⟩
  · intro hm
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hm
    obtain ⟨n, hn, hc⟩ := h m hm
    simp only [hn, hc.1, bne_self_eq_false] at e
    exact hc.2 (by simpa [breaks, Change.max_eq_major] using e)

/-- The part of `Decl.change` that says a new major version isn't needed. -/
theorem Decl.keeps_iff {S : Type} [DecidableEq S] {d e : Decl S} :
    d.change e ≠ .major ↔
      (∃ s f g, d = .fn s f ∧ e = .fn s g ∧ f.change g ≠ .major) ∨
      (∃ p ms ns, d = .trait p ms ∧ e = .trait p ns ∧ methodsChange ms ns ≠ .major) ∨
      ∃ s, d = .shape s ∧ e = .shape s := by
  cases d <;> cases e <;> simp [Decl.change, Change.max_eq_major] <;> grind

theorem Api.takes_none {S : Type} [Signature S] {A B : Api S} {a : Addr}
    (h : B.entry a = none) : A.takes B a = false := by
  cases a with
  | item m s x => cases s <;> simp [Api.takes, h, Addr.owner]
  | _ => simp [Api.takes, h, Addr.owner, Entry.functions]

/-- What a new version keeps of an API when it needs no new major version: every entry is there with
a change that needs none, nothing that it adds takes over a name, and its own code has nothing more
that a manifest must grant. -/
theorem Api.keeps_iff {S : Type} [DecidableEq S] [Signature S] {A B : Api S} :
    A.change B ≠ .major ↔
      (∀ a e, A.entry a = some e → ∃ e', B.entry a = some e' ∧ e.change e' ≠ .major) ∧
        (∀ a, A.takes B a = false) ∧ ∀ o ∈ B.own, o ∈ A.own := by
  unfold Api.change
  rw [ne_eq, Change.all_eq_major]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    eq_comm (a := Change.major), breaks_major, adds_major, and_false, exists_false, not_or,
    not_exists, not_and, Bool.not_eq_true, beyond_false]
  constructor
  · rintro ⟨⟨h, h1⟩, h2⟩
    refine ⟨fun a e he => ?_, fun a => ?_, h2⟩
    · have := h a (A.complete a e he)
      rw [he] at this
      cases hb : B.entry a with
      | none => simp [hb] at this
      | some e' => exact ⟨e', rfl, by simpa [hb] using this⟩
    · cases hb : B.entry a with
      | none => exact Api.takes_none hb
      | some e => exact h1 a (B.complete a e hb)
  · rintro ⟨h, h1, h2⟩
    refine ⟨⟨fun a _ => ?_, fun a _ => h1 a⟩, h2⟩
    cases ha : A.entry a with
    | none => simp
    | some e =>
        obtain ⟨e', he', hc⟩ := h a e ha
        simpa [he'] using hc

end Stilt.Names
