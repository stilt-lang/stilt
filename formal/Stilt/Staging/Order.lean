import Stilt.Staging.Expansion

/-!
# The error of a failed expansion depends on the order

`both` expands to a use of `deep`, which expands to itself, and a use of `large`, which expands
to 100,001 tokens. Expanded from left to right, depth first, the error is E0224; expanded from
right to left, it is E0231. macros.nested-expansions and macros.expansion-size give each error,
and macros.running says that no program observes the order of expansions, which is so of
the code that they give (`finish_unique`) and not of the error.
-/

namespace Stilt.Staging

inductive Uses3 | both | deep | large

/-- The three macros, whose uses are four tokens, as `deep!()`. -/
def orderMacros : Macros Unit Uses3 where
  expand
    | .both => [.inr .deep, .inr .large]
    | .deep => [.inr .deep]
    | .large => List.replicate 100001 (.inl ())
  size _ := 4
  four _ := Nat.le_refl 4

theorem deep_steps : ∀ (j d n : Nat), d + j ≤ maxDepth → n + 4 * j ≤ maxTokens →
    Steps orderMacros j ([.use d .deep, .use 1 .large], n) ([.use (d + j) .deep, .use 1 .large], n + 4 * j)
  | 0, _, _, _, _ => .refl
  | j + 1, d, n, hd, hn => by
    have h : Step orderMacros ([.use d .deep, .use 1 .large], n) ([.use (d + 1) .deep, .use 1 .large], n + 4) :=
      .expand (pre := []) (by omega) (show n + 4 ≤ maxTokens by omega)
    have := deep_steps j (d + 1) (n + 4) (by omega) (by omega)
    rw [show d + (j + 1) = d + 1 + j by omega, show n + 4 * (j + 1) = n + 4 + 4 * j by omega]
    exact .step h this

theorem large_tokens : orderMacros.tokens (orderMacros.expand .large) = 100001 := by
  show ((List.replicate 100001 (Sum.inl ())).map _).sum = 100001
  rw [List.map_replicate, List.sum_replicate_nat]
  rfl

/-- **Which limit an expansion breaks depends on the order**: one use, two orders, two errors. -/
theorem code_depends_on_order :
    (∃ k s, Steps orderMacros k ([.use 0 .both], 0) s ∧ Fails orderMacros s .depth) ∧
      ∃ k s, Steps orderMacros k ([.use 0 .both], 0) s ∧ Fails orderMacros s .size := by
  have first : Step orderMacros ([.use 0 .both], 0) ([.use 1 .deep, .use 1 .large], 8) :=
    .expand (pre := []) (post := []) (by decide) (by decide)
  refine ⟨⟨128, _, .step first (deep_steps 127 1 8 (by decide) (by decide)), ?_⟩, 1, _, .step first .refl, ?_⟩
  · exact .depth (pre := []) (Nat.le_refl _)
  · exact .size (pre := [.use 1 Uses3.deep]) (post := []) (d := 1) (u := .large) (by decide)
      (by rw [large_tokens]; decide)

end Stilt.Staging
