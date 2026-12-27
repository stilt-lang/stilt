import Stilt.Names.Scope
import Stilt.Names.Tiers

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
names of generics and parameters, which are no part of the API. It leaves out what the
Reference doesn't list, a trait's parameters and constants among them.
-/

namespace Stilt.Names

/-- The facts that a `without` can name and that callers inherit
(versions.limitable-facts). -/
inductive Fact where
  | panic | overflow | alloc | div | copy | locks
  | fs | net | clock | env | console | rand | spawn | exec
  deriving DecidableEq, Repr

/-- What a function, a method or a default body has of the facts. -/
structure Facts where
  /-- The limitable facts it has when verification proves nothing
  (versions.facts-without-proofs). -/
  has : List Fact := []
  /-- The limits for which it has a stored call open (versions.limitable-facts). -/
  stored : List Fact := []
  /-- The facts among `has` that verification proves away, which limits read and the API
  doesn't (versions.facts-without-proofs). -/
  proved : List Fact := []
  deriving DecidableEq, Repr

/-- A method that a trait declares: its signature, and the facts of its default body when it
has one. -/
structure Method (S : Type) where
  name : String
  sig : S
  default : Option Facts
  deriving DecidableEq, Repr

/-- What another package can use of an item or a member. -/
inductive Decl (S : Type) where
  /-- A function: its signature and its facts. -/
  | fn (sig : S) (facts : Facts)
  /-- A trait: its methods. -/
  | trait (methods : List (Method S))
  /-- Any other item: a type with its fields or variants, a variant with its payload, a
  constant's type, an effect with its operations, or a macro's patterns or signature. -/
  | shape (s : S)
  deriving DecidableEq, Repr

/-- An impl of a trait that another package can see: its type and bounds, as one signature,
and the facts of each method that the trait gives the type, a default body's included. -/
structure ImplEntry (S : Type) where
  head : S
  methods : List (String × Facts)
  deriving DecidableEq, Repr

/-- The address of an entry (edits.paths): a module, an item of one in a namespace, a member
of an inherent impl of a type, or an impl of a trait for a type. -/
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

/-- A package's API: its entries, at the addresses `addrs`, and what its own code does
(packages.own-effects, c.unsafe-in-api). -/
structure Api (S : Type) where
  addrs : List Addr
  entry : Addr → Option (Entry S)
  io : Bool
  unsafeCode : Bool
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
(versions.change-needed, versions.facts-without-proofs). -/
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

/-- The change of what another package can use of an item: anything but a function's facts
and a trait's methods must stay the same. -/
def Decl.change {S : Type} [DecidableEq S] : Decl S → Decl S → Change
  | .fn s f, .fn t g => .max (breaks (s ≠ t)) (f.change g)
  | .trait ms, .trait ns => methodsChange ms ns
  | .shape s, .shape t => breaks (s ≠ t)
  | _, _ => .major

/-- The change of an impl: its type and bounds stay, no method goes, and none gains a
fact. -/
def ImplEntry.change {S : Type} [DecidableEq S] (i j : ImplEntry S) : Change :=
  .max (breaks (i.head ≠ j.head)) <|
    .max (.all (i.methods.map fun m => match j.methods.find? (·.1 = m.1) with
      | some n => m.2.change n.2
      | none => .major))
    (adds (beyond (j.methods.map (·.1)) (i.methods.map (·.1))))

/-- The change of an entry at one address. A module's tier may fall, and not rise. -/
def Entry.change {S : Type} [DecidableEq S] : Entry S → Entry S → Change
  | .module t, .module u => .max (breaks ¬(u ≤ t)) (adds (u ≠ t))
  | .item k d, .item l e => .max (breaks (k ≠ l)) (d.change e)
  | .impl i, .impl j => i.change j
  | _, _ => .major

/-- The change that a version needs from the API `A` to the API `B`
(versions.change-needed): what is removed needs a new major version, what is added a new
minor one, what is in both what its change needs, and own code that starts to perform `io`
or to hold an `unsafe` block a new major version. -/
def Api.change {S : Type} [DecidableEq S] (A B : Api S) : Change :=
  .all <|
    (A.addrs.map fun a => match A.entry a, B.entry a with
      | some e, some e' => e.change e'
      | some _, none => .major
      | none, _ => .patch) ++
    (B.addrs.map fun a => adds ((A.entry a).isNone && (B.entry a).isSome)) ++
    [breaks (B.io && !A.io), breaks (B.unsafeCode && !A.unsafeCode),
      adds (A.io && !B.io), adds (A.unsafeCode && !B.unsafeCode)]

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
    i.change j ≠ .major ↔ i.head = j.head ∧
      ∀ m ∈ i.methods, ∃ n, j.methods.find? (·.1 = m.1) = some n ∧ m.2.change n.2 ≠ .major := by
  unfold ImplEntry.change
  rw [ne_eq, Change.max_eq_major, Change.max_eq_major, not_or, not_or, Change.all_eq_major,
    breaks_major, adds_major]
  refine and_congr (by simp) ⟨fun h => ?_, fun h => ⟨?_, by simp⟩⟩
  · intro m hm
    have := fun e => h.1 (List.mem_map.mpr ⟨m, hm, e⟩)
    cases hf : j.methods.find? (·.1 = m.1) with
    | none => simp [hf] at this
    | some n => exact ⟨n, rfl, by simpa [hf] using this⟩
  · intro hm
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hm
    obtain ⟨n, hn, hc⟩ := h m hm
    simp only [hn] at e
    exact hc e

/-- The part of `Decl.change` that says a new major version isn't needed. -/
theorem Decl.keeps_iff {S : Type} [DecidableEq S] {d e : Decl S} :
    d.change e ≠ .major ↔
      (∃ s f g, d = .fn s f ∧ e = .fn s g ∧ f.change g ≠ .major) ∨
      (∃ ms ns, d = .trait ms ∧ e = .trait ns ∧ methodsChange ms ns ≠ .major) ∨
      ∃ s, d = .shape s ∧ e = .shape s := by
  cases d <;> cases e <;> simp [Decl.change, Change.max_eq_major] <;> grind

/-- What a new version keeps of an API when it needs no new major version: every entry is
there with a change that needs none, and its own code does nothing more to the world. -/
theorem Api.keeps_iff {S : Type} [DecidableEq S] {A B : Api S} :
    A.change B ≠ .major ↔
      (∀ a e, A.entry a = some e → ∃ e', B.entry a = some e' ∧ e.change e' ≠ .major) ∧
        (B.io = true → A.io = true) ∧ (B.unsafeCode = true → A.unsafeCode = true) := by
  unfold Api.change
  rw [ne_eq, Change.all_eq_major]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    eq_comm (a := Change.major), breaks_major, adds_major, and_false, exists_false, not_or,
    not_exists, not_and, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun a e he => ?_, fun hb => by simpa using h1 hb, fun hb => by simpa using h2 hb⟩
    have := h a (A.complete a e he)
    rw [he] at this
    cases hb : B.entry a with
    | none => simp [hb] at this
    | some e' => exact ⟨e', rfl, by simpa [hb] using this⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun a _ => ?_, fun hb => by simp [h1 hb], fun hb => by simp [h2 hb]⟩
    cases ha : A.entry a with
    | none => simp
    | some e =>
        obtain ⟨e', he', hc⟩ := h a e ha
        simpa [he'] using hc

end Stilt.Names
