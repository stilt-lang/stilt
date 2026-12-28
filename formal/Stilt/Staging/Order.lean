import Stilt.Staging.Expansion

/-!
# The error of a failed expansion, and the order that decides it

`both` expands to a use of `deep`, which expands to itself, and a use of `large`, which expands
to 100,001 tokens. Expanded from left to right, each use with all that is nested in it before the
next, the error is E0224; expanded from right to left, it is E0231. The code that expansions give
doesn't depend on the order (`finish_unique`, macros.running), but which limit they break first
does (`code_depends_on_order`).

So macros.expansion-size fixes the order for the limits: uses expand in the order of the source.
`SourceStep` expands the first use of the code, which is that order, since what a use expands to
takes its place. In that order a use has one answer: its expansion finishes or breaks a limit
(`source_answers`), never both, and breaks one limit alone (`source_error_unique`).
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

/-! ## The order of the source -/

variable {T U : Type} {M : Macros T U}

/-- The first use of the code is expanded, within both limits (macros.expansion-size). -/
inductive SourceStep (M : Macros T U) : State T U → State T U → Prop
  | expand {pre : List T} {post : List (Item T U)} {d n : Nat} {u : U} :
      d < maxDepth → n + M.tokens (M.expand u) ≤ maxTokens →
      SourceStep M (tokens pre ++ .use d u :: post, n)
        (tokens pre ++ (M.items d u ++ post), n + M.tokens (M.expand u))

/-- Expanding the first use of the code breaks a limit. -/
inductive SourceFails (M : Macros T U) : State T U → Limit → Prop
  | depth {pre : List T} {post : List (Item T U)} {d n : Nat} {u : U} :
      maxDepth ≤ d → SourceFails M (tokens pre ++ .use d u :: post, n) .depth
  | size {pre : List T} {post : List (Item T U)} {d n : Nat} {u : U} :
      d < maxDepth → maxTokens < n + M.tokens (M.expand u) →
      SourceFails M (tokens pre ++ .use d u :: post, n) .size

/-- Steps in the order of the source. -/
inductive SourceSteps (M : Macros T U) : Nat → State T U → State T U → Prop
  | refl {s : State T U} : SourceSteps M 0 s s
  | step {k : Nat} {s s' s'' : State T U} : SourceStep M s s' → SourceSteps M k s' s'' →
      SourceSteps M (k + 1) s s''

theorem SourceSteps.steps {k : Nat} {s s' : State T U} (h : SourceSteps M k s s') : Steps M k s s' := by
  induction h with
  | refl => exact .refl
  | step h _ ih => cases h with | expand hd hn => exact .step (.expand hd hn) ih

theorem SourceSteps.snoc {k : Nat} {s s' s'' : State T U} (h : SourceSteps M k s s')
    (h' : SourceStep M s' s'') : SourceSteps M (k + 1) s s'' := by
  induction h with
  | refl => exact .step h' .refl
  | step h _ ih => exact .step h (ih h')

/-- Code has one first use. -/
theorem first_unique : ∀ {pre pre' : List T} {post post' : List (Item T U)} {d d' : Nat} {u u' : U},
    tokens pre ++ .use d u :: post = tokens pre' ++ .use d' u' :: post' →
      pre = pre' ∧ d = d' ∧ u = u' ∧ post = post'
  | [], [], _, _, _, _, _, _, h => by
    simp only [tokens, List.map_nil, List.nil_append, List.cons.injEq, Item.use.injEq] at h
    exact ⟨rfl, h.1.1, h.1.2, h.2⟩
  | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, h => by
    simp [tokens] at h
  | t :: pre, t' :: pre', _, _, _, _, _, _, h => by
    simp only [tokens, List.map_cons, List.cons_append, List.cons.injEq, Item.tok.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h'⟩ := first_unique h
    exact ⟨rfl, h'⟩

theorem sourceStep_unique {s s₁ s₂ : State T U} (h₁ : SourceStep M s s₁) (h₂ : SourceStep M s s₂) :
    s₁ = s₂ := by
  obtain ⟨c, n⟩ := s
  generalize hc : c = c' at h₂
  cases h₁ with
  | expand =>
    cases h₂ with
    | expand =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := first_unique hc
      rfl

theorem not_step_of_fails {s s' : State T U} {ℓ : Limit} (h : SourceFails M s ℓ) :
    ¬SourceStep M s s' := by
  obtain ⟨c, n⟩ := s
  intro h'
  generalize hc : c = c' at h'
  cases h with
  | depth hd =>
    cases h' with | expand hd' => obtain ⟨-, rfl, -⟩ := first_unique hc; omega
  | size _ hn =>
    cases h' with | expand _ hn' => obtain ⟨-, -, rfl, -⟩ := first_unique hc; omega

theorem fails_unique {s : State T U} {ℓ₁ ℓ₂ : Limit} (f₁ : SourceFails M s ℓ₁)
    (f₂ : SourceFails M s ℓ₂) : ℓ₁ = ℓ₂ := by
  obtain ⟨c, n⟩ := s
  generalize hc : c = c' at f₂
  cases f₁ with
  | depth hd =>
    cases f₂ with
    | depth => rfl
    | size hd' => obtain ⟨-, rfl, -⟩ := first_unique hc; omega
  | size hd =>
    cases f₂ with
    | size => rfl
    | depth hd' => obtain ⟨-, rfl, -⟩ := first_unique hc; omega

/-- **In the order of the source, an expansion breaks one limit alone** (macros.expansion-size). -/
theorem source_error_unique {k k' : Nat} {s s₁ s₂ : State T U} {ℓ₁ ℓ₂ : Limit}
    (h₁ : SourceSteps M k s s₁) (f₁ : SourceFails M s₁ ℓ₁) (h₂ : SourceSteps M k' s s₂)
    (f₂ : SourceFails M s₂ ℓ₂) : ℓ₁ = ℓ₂ := by
  induction h₁ generalizing k' with
  | refl =>
    cases h₂ with
    | step h _ => exact absurd h (not_step_of_fails f₁)
    | refl => exact fails_unique f₁ f₂
  | step h _ ih =>
    cases h₂ with
    | refl => exact absurd h (not_step_of_fails f₂)
    | step h' hs => exact ih f₁ (sourceStep_unique h h' ▸ hs)

theorem first_or_done : ∀ c : List (Item T U),
    (∃ ts : List T, c = tokens ts) ∨ ∃ (pre : List T) (d : Nat) (u : U) (post : List (Item T U)),
      c = tokens pre ++ .use d u :: post
  | [] => .inl ⟨[], rfl⟩
  | .use d u :: c => .inr ⟨[], d, u, c, rfl⟩
  | .tok t :: c => by
    rcases first_or_done c with ⟨ts, rfl⟩ | ⟨pre, d, u, post, rfl⟩
    · exact .inl ⟨t :: ts, rfl⟩
    · exact .inr ⟨t :: pre, d, u, post, rfl⟩

/-- **In the order of the source, every use has an answer**: its expansions give code without a
use, or break a limit (macros.nested-expansions, macros.expansion-size). -/
theorem source_answers (M : Macros T U) (u : U) :
    ∃ k s, SourceSteps M k ([.use 0 u], 0) s ∧ ((∃ ts : List T, s.1 = tokens ts) ∨ ∃ ℓ, SourceFails M s ℓ) := by
  have go : ∀ j, (∃ k s, SourceSteps M k ([.use 0 u], 0) s ∧
      ((∃ ts : List T, s.1 = tokens ts) ∨ ∃ ℓ, SourceFails M s ℓ)) ∨
      ∃ s, SourceSteps M j ([.use 0 u], 0) s := by
    intro j
    induction j with
    | zero => exact .inr ⟨_, .refl⟩
    | succ j ih =>
      rcases ih with h | ⟨⟨c, n⟩, h⟩
      · exact .inl h
      · rcases first_or_done c with ⟨ts, rfl⟩ | ⟨pre, d, v, post, rfl⟩
        · exact .inl ⟨j, _, h, .inl ⟨ts, rfl⟩⟩
        · by_cases hd : d < maxDepth
          · by_cases hn : n + M.tokens (M.expand v) ≤ maxTokens
            · exact .inr ⟨_, h.snoc (.expand hd hn)⟩
            · exact .inl ⟨j, _, h, .inr ⟨.size, .size hd (Nat.lt_of_not_le hn)⟩⟩
          · exact .inl ⟨j, _, h, .inr ⟨.depth, .depth (Nat.le_of_not_lt hd)⟩⟩
  rcases go 25002 with h | ⟨s, h⟩
  · exact h
  · exact absurd (steps_bounded h.steps) (by decide)

/-- In the order of the source, `both!()` is E0224. -/
theorem both_is_too_deep : ∃ k s, SourceSteps orderMacros k ([.use 0 .both], 0) s ∧
    SourceFails orderMacros s .depth := by
  have deep : ∀ (j d n : Nat), d + j ≤ maxDepth → n + 4 * j ≤ maxTokens →
      SourceSteps orderMacros j ([.use d .deep, .use 1 .large], n)
        ([.use (d + j) .deep, .use 1 .large], n + 4 * j) := by
    intro j
    induction j with
    | zero => intro d n _ _; exact .refl
    | succ j ih =>
      intro d n hd hn
      have h : SourceStep orderMacros ([.use d .deep, .use 1 .large], n)
          ([.use (d + 1) .deep, .use 1 .large], n + 4) :=
        .expand (pre := []) (by omega) (show n + 4 ≤ maxTokens by omega)
      have := ih (d + 1) (n + 4) (by omega) (by omega)
      rw [show d + (j + 1) = d + 1 + j by omega, show n + 4 * (j + 1) = n + 4 + 4 * j by omega]
      exact .step h this
  have first : SourceStep orderMacros ([.use 0 .both], 0) ([.use 1 .deep, .use 1 .large], 8) :=
    .expand (pre := []) (post := []) (by decide) (by decide)
  exact ⟨128, _, .step first (deep 127 1 8 (by decide) (by decide)), .depth (pre := []) (Nat.le_refl _)⟩

end Stilt.Staging
