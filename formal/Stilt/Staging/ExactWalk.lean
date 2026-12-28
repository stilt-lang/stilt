import Stilt.Staging.TypeWalkEnds

/-!
# An alternative rule for types that grow, which is exact

This is not the rule of the language. The rule of meta.types-without-shape on a type that grows
counts: such a type fails at the fourth type of its declaration (`Stilt.Staging.TypeWalkEnds`). A
walk that an impl of a guard ends only after that is refused although it ends, as `late_refused`
shows on a guard's impl whose bound holds through three traits. This module proves that a rule
that refuses no such type exists. It accepts every type that the counting rule accepts and more,
so a language with the counting rule may take it and keep every program.

Whether a type has an impl depends on its symbol and on which traits its arguments have impls of,
since an impl is for a type constructor at the impl's own parameters. So take the graph of
tests.growth-test over the declarations **told apart by the traits that their arguments
implement**, leave out those with an impl of a guard, and let a type fail when its declaration
grows there. `exactParts` is that walk, and it takes no count:

* `exact_ends`: it ends on every type;
* `exact_iff`: it accepts a type exactly when the walk with no rule on growth does, so it refuses
  a type for growing only where that walk never ends.

The theorems ask that a type's class come from its symbol and its arguments' classes, and that its
label tell whether it has an impl of a guard. `Stilt.Staging.ExactImpls` gives such classes for
the impls of traits without parameters, whose bounds are such traits. It leaves out:

* a bound with arguments, `T: Convert<U>`, which compares types that may be of any size;
* the bounds of a `where` clause, which are on the types that an impl gives a trait's parameters;
* the structural impls of the prelude's traits, which follow the types that a type holds.
-/

namespace Stilt.Staging

open Recovery.Growth

variable {C : Type} [DecidableEq C]

/-- What a type goes into: nothing for one without a shape, or of a declaration that grows, told
apart by the classes of its arguments. -/
noncomputable def exactParts (K : Classing C) (D : Decls) (closed : Label C → Bool) (S : List Sym) (τ : Ty) :
    Option (List Ty) :=
  open Classical in if Grows (shutHeads K D closed S) (headOf K S τ) then none else D.shapeParts τ

variable {K : Classing C} {D : Decls} {closed : Label C → Bool} {S : List Sym} {guarded : Ty → Bool}

theorem exactParts_some {τ : Ty} {ps : List Ty} (h : exactParts K D closed S τ = some ps) :
    ¬Grows (shutHeads K D closed S) (headOf K S τ) ∧ D.shapeParts τ = some ps := by
  unfold exactParts at h
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

/-- What a type's head holds at once, where no impl of a guard stops the walk. -/
theorem part_code {τ ρ : Ty} (hτ : In S τ) (hc : closed (K.label τ) = false) {ps : List Ty}
    (hs : D.shapeParts τ = some ps) (hρ : ρ ∈ ps) :
    Part (shutHeads K D closed S) (K.code (K.labels S) τ) (K.code (K.labels S) ρ) := by
  obtain ⟨Sh, hSh, rfl⟩ := Option.map_eq_some_iff.1 hs
  have hf : (shutHeads K D closed S).fields (headOf K S τ) = (K.heads D (K.labels S)).fields (headOf K S τ) :=
    ite_eq_right (by rw [closed_head hτ, hc]; exact Bool.false_ne_true)
  have hm : K.code (K.labels S) ρ ∈ Sh.parts.map (K.code (K.labels S)) := List.mem_map_of_mem hρ
  rw [parts_code hSh (label_mem hτ)] at hm
  rw [code_eq τ]
  unfold children at hm
  change _ ∈ (((K.heads D (K.labels S)).fields (headOf K S τ)).map _).getD _ at hm
  rw [← hf] at hm
  cases hfs : (shutHeads K D closed S).fields (headOf K S τ) with
  | none => rw [hfs] at hm; exact .arg hfs hm
  | some fs =>
    rw [hfs] at hm
    obtain ⟨f, hf', he⟩ := mem_substAll hm
    rw [he]
    exact .field hfs hf'

theorem exact_holds (hS : ∀ s ∈ D.syms, s ∈ S) (hg : ∀ τ, guarded τ = closed (K.label τ)) {τ σ : Ty}
    (h : Reaches (exactParts K D closed S) guarded τ σ) (hτ : In S τ) : ∀ {g : GTy},
      Holds (still (shutHeads K D closed S)) g (K.code (K.labels S) τ) →
        In S σ ∧ Holds (still (shutHeads K D closed S)) g (K.code (K.labels S) σ) := by
  induction h with
  | refl => exact fun h => ⟨hτ, h⟩
  | @step τ ρ σ ps hu hp hρ _ ih =>
    intro g hh
    obtain ⟨hn, hs⟩ := exactParts_some hp
    obtain ⟨Sh, hSh, rfl⟩ := Option.map_eq_some_iff.1 hs
    refine ih (hτ.parts hS hSh hρ) (.part hh ?_)
    have hpart := part_code (K := K) (closed := closed) hτ (by rw [← hg, hu]) hs hρ
    have hf : (still (shutHeads K D closed S)).fields (headOf K S τ) =
        (shutHeads K D closed S).fields (headOf K S τ) := ite_eq_right hn
    rw [code_eq τ] at hpart ⊢
    generalize K.code (K.labels S) ρ = b at hpart ⊢
    cases hpart with
    | arg h ha => exact .arg (hf.trans h) ha
    | field h hm => exact .field (hf.trans h) hm

/-- The exact walk goes into finitely many types. -/
theorem exact_finite (hS : ∀ s ∈ D.syms, s ∈ S) (hg : ∀ τ, guarded τ = closed (K.label τ)) {τ : Ty}
    (hτ : In S τ) : FinitelyMany (exactParts K D closed S) guarded τ := by
  obtain ⟨l, hl⟩ := finite_of_no_growing_cycle
    (still_fine (shut_fine (closed := closedAt K closed S) (heads_fine (K := K) (D := D) hS)))
    (still_no_growing_cycle _) (fine_still (fine_shut (code_fine hτ)))
  obtain ⟨m, hm⟩ := finite_preimage (f := K.code (K.labels S)) (P := In S) (fun _ _ => code_inj) l
  refine ⟨m, fun σ hσ => .inr ?_⟩
  obtain ⟨hσ', hh⟩ := exact_holds hS hg hσ hτ .self
  exact hm σ hσ' (hl _ hh)

/-- **The exact walk ends on every type.** -/
theorem exact_ends (hS : ∀ s ∈ D.syms, s ∈ S) (hg : ∀ τ, guarded τ = closed (K.label τ)) {τ : Ty}
    (hτ : In S τ) : ∃ fuel, (walk (exactParts K D closed S) guarded fuel [τ] []).isSome = true :=
  walk_ends (exact_finite hS hg hτ)

/-- What a walk reaches is where it starts, or a part of a type that it goes into. -/
theorem reaches_last {α : Type} {parts : α → Option (List α)} {guarded : α → Bool} {a b : α}
    (h : Reaches parts guarded a b) : b = a ∨
      ∃ c ps, Reaches parts guarded a c ∧ guarded c = false ∧ parts c = some ps ∧ b ∈ ps := by
  induction h with
  | refl => exact .inl rfl
  | @step a r b ps hu hp hr _ ih =>
    refine .inr ?_
    rcases ih with rfl | ⟨c, qs, hc, h⟩
    · exact ⟨a, ps, .refl, hu, hp, hr⟩
    · exact ⟨c, qs, .step hu hp hr hc, h⟩

theorem exact_reaches {τ σ : Ty} (h : Reaches (exactParts K D closed S) guarded τ σ) :
    Reaches D.shapeParts guarded τ σ := by
  induction h with
  | refl => exact .refl
  | step hu hp hr _ ih => exact .step hu (exactParts_some hp).2 hr ih

/-- **The exact rule refuses a type for growing only where the walk without a rule never ends**:
the two walks accept the same types. -/
theorem exact_iff (hS : ∀ s ∈ D.syms, s ∈ S) (hg : ∀ τ, guarded τ = closed (K.label τ)) {τ : Ty}
    (hτ : In S τ) : (∃ fuel, walk (exactParts K D closed S) guarded fuel [τ] [] = some none) ↔
      ∃ fuel, walk D.shapeParts guarded fuel [τ] [] = some none := by
  constructor
  · rintro ⟨fuel, h⟩
    obtain ⟨ha, U, hU⟩ := walk_accepts h
    -- What the walk without a rule reaches, the exact one does.
    have same : ∀ {ρ σ}, Reaches D.shapeParts guarded ρ σ → Reaches (exactParts K D closed S) guarded τ ρ →
        Reaches (exactParts K D closed S) guarded τ σ := by
      intro ρ σ hr
      induction hr with
      | refl => exact id
      | @step ρ υ σ ps hu hs hυ _ ih =>
        intro hρ
        obtain ⟨qs, hq⟩ := Option.isSome_iff_exists.1 ((ha _ hρ).resolve_left (by simp [hu]))
        have := (exactParts_some hq).2
        rw [hs] at this
        cases this
        exact ih (hρ.trans (.step hu hq hυ .refl))
    obtain ⟨n, hn⟩ := walk_ends (parts := D.shapeParts) (guarded := guarded) (τ := τ)
      ⟨U, fun σ hσ => hU σ (same hσ .refl)⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hn
    cases r with
    | none => exact ⟨n, hr⟩
    | some σ =>
      exfalso
      obtain ⟨⟨_, hm, hσ⟩, hu, hs⟩ := walk_rejects hr
      rw [List.mem_singleton] at hm
      subst hm
      obtain ⟨qs, hq⟩ := Option.isSome_iff_exists.1 ((ha _ (same hσ .refl)).resolve_left (by simp [hu]))
      rw [(exactParts_some hq).2] at hs
      cases hs
  · rintro ⟨fuel, h⟩
    obtain ⟨ha, U, hU⟩ := walk_accepts h
    obtain ⟨n, hn⟩ := exact_ends (K := K) (closed := closed) hS hg hτ
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hn
    cases r with
    | none => exact ⟨n, hr⟩
    | some σ =>
      exfalso
      obtain ⟨⟨_, hm, hσ⟩, hu, hs⟩ := walk_rejects hr
      rw [List.mem_singleton] at hm
      subst hm
      have hr' := exact_reaches hσ
      unfold exactParts at hs
      split at hs
      · rename_i hgr
        refine grows_infinite (K := K) hS (exact_holds hS hg hσ hτ .self).1 hgr
          ⟨σ :: U.flatMap fun ρ => (D.shapeParts ρ).getD [], fun ρ hρ => ?_⟩
        rw [← funext hg] at hρ
        rcases reaches_last hρ with rfl | ⟨υ, ps, hυ, huυ, hps, hm⟩
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨υ, ?_, by rw [hps]; exact hm⟩)
          exact (hU υ (hr'.trans hυ)).resolve_left (by simp [huυ])
      · have := (ha σ hr').resolve_left (by simp [hu])
        rw [hs] at this
        cases this

end Stilt.Staging
