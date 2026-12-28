/-!
# Tiers

The language has four ordered tiers, each feature belongs to one, and a module's tier is the
first that allows every feature it uses (program.tiers, program.module-tier). This file
computes the tier as a compiler infers it, from the features in the order that it meets
them, and proves that it is that first tier (`tier_first`), whatever the order
(`tier_order`), that some feature of the module accounts for it (`tier_has_feature`), and
that the features an implementation refuses with E0203 are there exactly when it doesn't
support the module's tier (`refused_iff`).

`Feature` names the features of program.tiers, and a module is the list of the features it
uses. Which code uses a feature is stated by the feature's own paragraph. The comments of
`Feature` say it for the features of chapters 7, 11, 12 and 14. No theorem is about it: a use is
what such a paragraph calls one, so nothing could make it false.
-/

namespace Stilt.Names

/-- The tiers, in their order (program.tiers). -/
inductive Tier where
  | core | advanced | «meta» | systems
  deriving DecidableEq, Repr

/-- A tier's place in the order. -/
def Tier.rank : Tier → Nat
  | .core => 0 | .advanced => 1 | .«meta» => 2 | .systems => 3

instance : LE Tier := ⟨fun a b => a.rank ≤ b.rank⟩
instance : LT Tier := ⟨fun a b => a.rank < b.rank⟩
instance (a b : Tier) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))
instance (a b : Tier) : Decidable (a < b) := inferInstanceAs (Decidable (a.rank < b.rank))

theorem Tier.le_antisymm {a b : Tier} (h : a ≤ b) (h' : b ≤ a) : a = b := by
  have : a.rank = b.rank := Nat.le_antisymm h h'
  cases a <;> cases b <;> simp_all [Tier.rank]

/-- The later of two tiers. -/
def Tier.max (a b : Tier) : Tier := if a ≤ b then b else a

theorem Tier.max_le {a b t : Tier} : a.max b ≤ t ↔ a ≤ t ∧ b ≤ t := by
  unfold Tier.max
  show Tier.rank _ ≤ _ ↔ a.rank ≤ _ ∧ b.rank ≤ _
  by_cases h : a ≤ b
  · have h' : a.rank ≤ b.rank := h
    rw [ite_eq_left h]; omega
  · have h' : ¬a.rank ≤ b.rank := h
    rw [ite_eq_right h]; omega

/-- The features of the later tiers, and one that stands for every core feature
(program.tiers). -/
inductive Feature where
  /-- Any core feature. Naming `std.par` is one, so it leaves a module in its tier
  (par.core-tier).

  Missing from par.core-tier: that E0431 arises only where a value of the advanced tier is
  reached. -/
  | core
  | views | iterators | projections
  /-- Writing a polymorphic function type. Passing an argument to a function declared elsewhere
  with a parameter of one isn't a use (polymorphism.advanced-tier). -/
  | polymorphicFunctions
  | lazy
  /-- Writing an anonymous record type, an anonymous record literal or pattern, or an update of an
  anonymous record (records.advanced-tier). -/
  | anonymousRecords
  /-- Writing a record bound, an open record type, or an update of a value of a type with a record
  bound. Calling a function declared elsewhere with a record bound isn't a use
  (records.advanced-tier). -/
  | recordBounds
  /-- Declaring a pack. Calling a function declared elsewhere with one isn't a use
  (variadics.advanced-tier). -/
  | packs
  /-- Declaring a trait with parameters, writing an impl of one, or naming one in a bound. For
  this feature and the next three, calling a method of such a trait isn't a use
  (traits.advanced-tier). -/
  | traitParameters
  /-- The same for a trait with a function without `self` (traits.advanced-tier). -/
  | traitFunctions
  /-- The same for a trait with a constant (traits.advanced-tier). -/
  | traitConstants
  /-- The same for a constructor trait (traits.advanced-tier). -/
  | constructorTraits
  /-- Writing a member type or a `where` clause (traits.advanced-tier). -/
  | memberTypes
  /-- Declaring an effect, writing one in a row or a type, performing an operation, or writing a
  handler or a `with`. Calling a function declared elsewhere whose row holds no effect of its own
  isn't a use (handlers.advanced-tier). -/
  | effects
  /-- Writing `async` in a row or a type, or naming `std.task` (tasks.advanced-tier). -/
  | tasks
  /-- Naming `std.sync`, or writing `when` (tasks.advanced-tier). -/
  | sharedValues
  | patternMacros
  /-- Declaring a value parameter. Naming a type with value arguments and using a function with
  value parameters aren't uses (generics.meta-tier). -/
  | valueParameters
  /-- `comptime` before a form (meta.staging-tier). -/
  | staging
  | reflection | boundTests | proceduralMacros | quotes
  | foreignFunctions | unsafeBlocks | stdC
  deriving DecidableEq, Repr

/-- The tier of each feature, as the table of program.tiers gives it, and traits.advanced-tier for a
trait's functions without `self`, which that table doesn't name. -/
def Feature.tier : Feature → Tier
  | .core => .core
  | .views | .iterators | .projections | .polymorphicFunctions | .lazy | .anonymousRecords
  | .recordBounds | .packs | .traitParameters | .traitFunctions | .traitConstants | .memberTypes
  | .constructorTraits | .effects | .tasks | .sharedValues | .patternMacros => .advanced
  | .valueParameters | .staging | .reflection | .boundTests | .proceduralMacros
  | .quotes => .«meta»
  | .foreignFunctions | .unsafeBlocks | .stdC => .systems

/-- What a tier allows: its own features and those of every tier before it
(program.tiers). -/
def Tier.allows (t : Tier) (f : Feature) : Prop := f.tier ≤ t

/-- A module's tier, inferred over the features it uses in the order that they are met. -/
def moduleTier (used : List Feature) : Tier :=
  used.foldl (fun t f => t.max f.tier) .core

theorem foldl_le (used : List Feature) (t₀ t : Tier) :
    used.foldl (fun t f => t.max f.tier) t₀ ≤ t ↔ t₀ ≤ t ∧ ∀ f ∈ used, f.tier ≤ t := by
  induction used generalizing t₀ with
  | nil => simp
  | cons f used ih => simp [ih, Tier.max_le, and_assoc]

/-- The tier of a module allows every feature it uses, and every tier that does comes at or
after it: it is the first such tier (program.module-tier).

Missing from program.module-tier: the interface that records the tier, and what shows it. -/
theorem tier_first (used : List Feature) (t : Tier) :
    moduleTier used ≤ t ↔ ∀ f ∈ used, t.allows f := by
  unfold moduleTier
  rw [foldl_le]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩

/-- The tier depends on which features a module uses, not on their order or number, so
two implementations that find the same features infer one tier. -/
theorem tier_order {used used' : List Feature} (h : ∀ f, f ∈ used ↔ f ∈ used') :
    moduleTier used = moduleTier used' :=
  Tier.le_antisymm
    ((tier_first _ _).mpr fun f hf => (tier_first _ _).mp (Nat.le_refl _) f ((h f).mp hf))
    ((tier_first _ _).mpr fun f hf => (tier_first _ _).mp (Nat.le_refl _) f ((h f).mpr hf))

/-- A module beyond the core uses a feature of its very tier, which a tool can point at. -/
theorem tier_has_feature (used : List Feature) (h : moduleTier used ≠ .core) :
    ∃ f ∈ used, f.tier = moduleTier used := by
  refine Classical.byContradiction fun hno => ?_
  have below : ∀ f ∈ used, f.tier.rank < (moduleTier used).rank := by
    intro f hf
    have hle : f.tier.rank ≤ (moduleTier used).rank :=
      (tier_first used _).mp (Nat.le_refl _) f hf
    refine Nat.lt_of_le_of_ne hle fun e => hno ⟨f, hf, Tier.le_antisymm hle ?_⟩
    exact Nat.le_of_eq e.symm
  have pos : 0 < (moduleTier used).rank := by
    revert h; cases moduleTier used <;> simp [Tier.rank]
  -- The tier just below would allow every feature too.
  obtain ⟨t, ht⟩ : ∃ t : Tier, t.rank + 1 = (moduleTier used).rank := by
    revert pos
    cases moduleTier used
    · simp [Tier.rank]
    · exact fun _ => ⟨.core, rfl⟩
    · exact fun _ => ⟨.advanced, rfl⟩
    · exact fun _ => ⟨.«meta», rfl⟩
  have : (moduleTier used).rank ≤ t.rank := (tier_first used t).mpr fun f hf => by
    have := below f hf
    show f.tier.rank ≤ t.rank
    omega
  omega

/-- The features that an implementation refuses, each E0203 at its place, when it supports
the tiers up to `supported` (program.unsupported-tiers). -/
def refused (supported : Tier) (used : List Feature) : List Feature :=
  used.filter fun f => ¬f.tier ≤ supported

/-- An implementation refuses a feature of a module exactly when it doesn't support the
module's tier, so a module whose tier it supports has no E0203, and any other has one
(program.unsupported-tiers). -/
theorem refused_iff (supported : Tier) (used : List Feature) :
    refused supported used = [] ↔ moduleTier used ≤ supported := by
  rw [tier_first, refused, List.filter_eq_nil_iff]
  simp [Tier.allows]

/-! ## Examples -/

example : moduleTier [] = .core := by decide
example : moduleTier [.core, .quotes, .views] = .«meta» := by decide
example : moduleTier [.views, .core, .quotes, .quotes] = .«meta» := by decide
example : refused .advanced [.views, .quotes, .unsafeBlocks] = [.quotes, .unsafeBlocks] := by
  decide

end Stilt.Names
