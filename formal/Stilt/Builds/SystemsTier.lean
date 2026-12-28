import Stilt.Names.Tiers

/-!
# Which modules are in the systems tier

A module that declares a C function, writes `unsafe` or uses `std.c` is in the systems tier, and
one that only calls such a module isn't. So the tier marks the modules whose own code relies on C:
`systems_iff` finds them by what they write.
-/

namespace Stilt

namespace Builds

open Names (Feature moduleTier Tier)

/-- What a module may do with C, or with a module that calls it. -/
inductive ForeignUse where
  /-- It declares a foreign function. -/
  | declares
  /-- It writes an `unsafe` block. -/
  | unsafeBlock
  /-- It names `std.c` with `use`. -/
  | usesStdC
  /-- It calls `with_ptr`, `with_mut_ptr` or `with_c_str`. -/
  | lends
  /-- It calls a function whose signature names a type of `std.c`. -/
  | callsWithCTypes
  deriving DecidableEq, Repr

/-- **The features of the systems tier that a use is of**: calling a function that lends, or whose
signature names the types of `std.c`, is a use of none (c.systems-tier). -/
def ForeignUse.features : ForeignUse → List Feature
  | .declares => [.foreignFunctions]
  | .unsafeBlock => [.unsafeBlocks]
  | .usesStdC => [.stdC]
  | .lends | .callsWithCTypes => []

/-- **A module is in the systems tier exactly when it does one of three things**, whatever else it
uses: it declares a foreign function, writes an `unsafe` block or names `std.c` with `use`
(c.systems-tier). -/
theorem systems_iff {uses : List ForeignUse} {others : List Feature}
    (h : ∀ f ∈ others, f.tier ≠ .systems) :
    moduleTier (others ++ uses.flatMap ForeignUse.features) = .systems ↔
      .declares ∈ uses ∨ .unsafeBlock ∈ uses ∨ .usesStdC ∈ uses := by
  constructor
  · intro ht
    obtain ⟨f, hf, htf⟩ := Names.tier_has_feature _ (by rw [ht]; exact Tier.noConfusion)
    rw [ht] at htf
    rcases List.mem_append.1 hf with hf | hf
    · exact absurd htf (h f hf)
    · obtain ⟨u, hu, hf⟩ := List.mem_flatMap.1 hf
      cases u with
      | declares => exact .inl hu
      | unsafeBlock => exact .inr (.inl hu)
      | usesStdC => exact .inr (.inr hu)
      | lends | callsWithCTypes => cases hf
  · intro hu
    -- Each of the three is a use of a feature that only the last tier allows.
    have last : ∀ f, f.tier = .systems → f ∈ others ++ uses.flatMap ForeignUse.features →
        moduleTier (others ++ uses.flatMap ForeignUse.features) = .systems := by
      intro f ht hf
      have := (Names.tier_first _ _).1 (Nat.le_refl _) f hf
      unfold Tier.allows at this
      rw [ht] at this
      cases hm : moduleTier (others ++ uses.flatMap ForeignUse.features) with
      | systems => rfl
      | core | advanced | «meta» => rw [hm] at this; exact absurd this (by decide)
    rcases hu with hu | hu | hu
    · exact last .foreignFunctions rfl
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hu, List.mem_singleton_self _⟩))
    · exact last .unsafeBlocks rfl
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hu, List.mem_singleton_self _⟩))
    · exact last .stdC rfl
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hu, List.mem_singleton_self _⟩))

-- A module that lends a list to a wrapper's function stays in the core tier, and the wrapper is in
-- the systems tier.
example : moduleTier (.core :: [ForeignUse.lends, .callsWithCTypes].flatMap (·.features)) =
    .core := by decide
example : moduleTier (.views :: [ForeignUse.lends, .unsafeBlock].flatMap (·.features)) =
    .systems := by decide

end Builds

end Stilt
