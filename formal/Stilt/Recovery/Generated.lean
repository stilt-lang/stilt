import Stilt.Recovery.Generate

/-!
# Generating a value ends

`gen_exists`: for each type that can be generated, at every size and budget, the table gives a
value of the type.
-/

namespace Stilt.Recovery

variable {D : Decls} {F : Floats}

/-- The values of components, when each has one. -/
theorem genAll_exists {s b : Nat} : ∀ {τs : List Ty},
    (∀ τ ∈ τs, ∀ g, ∃ v g', Gen D F s b τ g v g' ∧ Made D τ v) →
      ∀ g, ∃ vs g', GenAll D F s b τs g vs g' ∧ MadeAll D τs vs
  | [], _, g => ⟨[], g, .nil, .nil⟩
  | τ :: τs, h, g => by
    obtain ⟨v, g', h1, h2⟩ := h τ List.mem_cons_self g
    obtain ⟨vs, g'', h3, h4⟩ := genAll_exists (fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)) g'
    exact ⟨v :: vs, g'', .cons h1 h3, .cons h2 h4⟩

/-- A generated variant exists among those that the budget allows. -/
theorem choices_ne_nil {τ : Ty} {T : Name} {args : List Ty} {t : VariantDecl} (hτ : τ = .variant T args)
    (ht : D.variant? T = some t) (hg : Generable D τ) (b : Nat) :
    choices D τ b (t.ctorsAt args) ≠ [] := by
  subst hτ
  unfold choices
  by_cases hb : b = 0
  · obtain ⟨n, hn⟩ := exists_within (hg.inhabited _ .self) hg.built
    obtain ⟨d, hd⟩ := exists_depth hn
    cases d with
    | zero => exact absurd hd.1 (by simp [within, flat])
    | succ d =>
      have h := hd.1
      simp only [within, ht, Option.any_some, List.any_eq_true] at h
      obtain ⟨c, hc, h⟩ := h
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, by
        simp only [hb, ite_true, decide_eq_true_eq]; exact ⟨d, hd, h⟩⟩)
  · cases hg.inhabited _ .self with
    | variant ht' _ hc h =>
      cases ht.symm.trans ht'
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, by
        simp only [hb, ite_false, decide_eq_true_eq]; exact h⟩)

/-- **Generating a value ends, and the value has its type** (tests.minimal-values and
tests.composite-values): for a type that can be generated, at every size of a case and every
budget, whatever the generator draws. -/
theorem gen_exists {s : Nat} (hs : s ≤ 99) (b : Nat) :
    ∀ τ, Generable D τ → ∀ g, ∃ v g', Gen D F s b τ g v g' ∧ Made D τ v := by
  induction b using Nat.strongRecOn with
  | _ b ihb =>
    -- At budget 0, the depth decreases; otherwise the budget does.
    have key : ∀ d τ, within D d τ = true → Generable D τ →
        ∀ g, ∃ v g', Gen D F s b τ g v g' ∧ Made D τ v := by
      intro d
      induction d with
      | zero =>
        intro τ hw hg g
        cases τ <;> simp only [within, flat, Bool.false_eq_true] at hw
        case int k => exact ⟨_, _, .int, .int (genInt_contains k hs _ _)⟩
        case float k =>
          exact ⟨_, _, .float, .float (F.typed k s g)⟩
        case bool => exact ⟨_, _, .bool, .bool⟩
        case str => exact ⟨_, _, .str, .str⟩
        case unit => exact ⟨_, _, .unit, .unit⟩
        case list τ =>
          obtain ⟨vs, g', h1, h2⟩ := genAll_exists (D := D) (F := F) (s := s)
            (b := share b (below (b + 1) g).1) (τs := List.replicate (below (b + 1) g).1 τ) (by
              intro σ hσ g'
              obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hσ
              have := below_lt (n := b + 1) (by omega) g
              exact ihb _ (share_lt (by omega) _) _ (hg.part .list) g') (below (b + 1) g).2
          refine ⟨_, _, .list h1, .list ?_⟩
          rwa [← h2.length_eq, List.length_replicate]
        case map κ τ =>
          obtain ⟨vs, g', h1, h2⟩ := genAll_exists (D := D) (F := F) (s := s)
            (b := share b (2 * (below (b + 1) g).1))
            (τs := (List.replicate (below (b + 1) g).1 [κ, τ]).flatten) (by
              intro σ hσ g'
              obtain ⟨l, hl, hσ⟩ := List.mem_flatten.1 hσ
              obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hl
              have := below_lt (n := b + 1) (by omega) g
              refine ihb _ (share_lt (by omega) _) _ ?_ g'
              rcases List.mem_cons.1 hσ with rfl | hσ
              · exact hg.part .key
              · rw [List.mem_singleton.1 hσ]; exact hg.part .value) (below (b + 1) g).2
          exact ⟨_, _, .map h1, (entriesOf_made _ (es := []) (by simp [EntriesMade]) h2).map⟩
      | succ d ihd =>
        intro τ hw hg g
        -- A component has less budget, or budget 0 as its whole has, and is less deep.
        have comp : ∀ k σ, PartOf D τ σ → (b = 0 → within D d σ = true) →
            ∀ g, ∃ v g', Gen D F s (share b k) σ g v g' ∧ Made D σ v := by
          intro k σ hσ hw g'
          by_cases hb : b = 0
          · have : share b k = b := by simp [share, hb]
            rw [this]
            exact ihd σ (hw hb) (hg.part hσ) g'
          · exact ihb _ (share_lt (by omega) _) _ (hg.part hσ) g'
        by_cases hf : flat τ = true
        · exact ihd τ (within_flat hf d) hg g
        cases τ <;> simp only [flat, not_true_eq_false] at hf <;>
          simp only [within, flat, Bool.false_eq_true] at hw
        case tuple τs =>
          obtain ⟨vs, g', h1, h2⟩ := genAll_exists (fun σ hσ =>
            comp τs.length σ (.tuple hσ) fun _ => List.all_eq_true.1 hw σ hσ) g
          exact ⟨_, _, .tuple h1, .tuple h2⟩
        case record R args =>
          obtain ⟨r, hr, hw⟩ := (Option.any_eq_true ..).1 hw
          obtain ⟨vs, g', h1, h2⟩ := genAll_exists (τs := (r.fieldsAt args).map Prod.snd)
            (fun σ hσ => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
              exact comp (r.fieldsAt args).length f.2 (.field hr hf) fun _ =>
                List.all_eq_true.1 hw f hf) g
          exact ⟨_, _, .record hr h1, .record hr h2⟩
        case variant T args =>
          obtain ⟨t, ht, _⟩ := (Option.any_eq_true ..).1 hw
          have hne := choices_ne_nil rfl ht hg b
          have hi := below_lt (List.length_pos_iff.2 hne) g
          obtain ⟨⟨C, σs⟩, hget⟩ : ∃ c, (choices D (.variant T args) b (t.ctorsAt args))[
              (below (choices D (.variant T args) b (t.ctorsAt args)).length g).1]? = some c :=
            ⟨_, List.getElem?_eq_getElem hi⟩
          have hmem := List.mem_of_getElem? hget
          obtain ⟨hc, hp⟩ := List.mem_filter.1 hmem
          have hdep : b = 0 → ∀ σ ∈ σs, within D d σ = true := by
            intro hb σ hσ
            simp only [hb, ite_true, decide_eq_true_eq] at hp
            obtain ⟨e, he, hp⟩ := hp
            have := he.2 (d + 1) (by
              show (D.variant? T).any _ = true
              assumption)
            exact within_mono (by omega) (List.all_eq_true.1 hp σ hσ)
          obtain ⟨vs, g', h1, h2⟩ := genAll_exists (fun σ hσ =>
            comp σs.length σ (.payload ht hc hσ) fun hb => hdep hb σ hσ)
            (below (choices D (.variant T args) b (t.ctorsAt args)).length g).2
          exact ⟨_, _, .variant ht hget h1, .variant ht hc h2⟩
    intro τ hg
    obtain ⟨n, hn⟩ := exists_within (hg.inhabited τ .self) hg.built
    exact key n τ hn hg

end Stilt.Recovery
