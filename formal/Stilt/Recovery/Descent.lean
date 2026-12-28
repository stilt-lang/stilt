import Stilt.Recovery.Candidates

/-!
# Shrinking ends, at the minimal values if it can

`minimal_iff`: the values without a candidate are the minimal values of their types
(tests.minimal-values). `cand_ends`, in `Stilt.Recovery.Chains`: no chain of candidates goes on for
ever, so shrinking would end without the bound on its runs.

No count of a value's parts would show it. A variant type's minimal value nests the least, and may
yet hold more than the value it replaces: of `type T = | M(U, U, U) | N(V)`, it is `M(U, U, U)`,
which has more parts than `N(V(W))`. What makes the chain end is that a minimal value has no
candidate.
-/

namespace Stilt.Recovery

variable {D : Decls} {F : FloatCands}

/-! ## Minimal values have no candidate -/

theorem not_removal_nil {α : Type} {ws : List α} (h : Removal [] ws) : False := by
  have := h.length_lt; simp at this

mutual

theorem Minimal.no_cand (hD : CtorNames D) : ∀ {τ v}, Minimal D τ v → ∀ {c}, ¬Cand D F τ v c
  | _, _, .int, _, .int h => by rw [intCands_nil.2 rfl] at h; cases h
  | _, _, .float (k := k), _, .float h => by
    rw [(F.zero _).2 (by rw [zeroFloat_type])] at h; cases h
  | _, _, .str, _, .str h => by rw [charCands_nil.2 (by simp)] at h; cases h
  | _, _, .list, _, h => by
    generalize hv : Value.list [] = v at h
    cases h with
    | removal h => cases hv; exact not_removal_nil h
    | element h => simp at hv
  | _, _, .map, _, h => by
    generalize hv : Value.mapOf [] none = v at h
    cases h with
    | entries h => obtain ⟨rfl, _⟩ := mapOf_injective hv; exact not_removal_nil h
    | entry h => have := (mapOf_injective hv).1; simp at this
  | _, _, .tuple hm, _, h => by
    generalize hv : Value.tuple _ = v at h
    cases h with
    | tuple h => rw [← tuple_injective hv] at h; exact hm.no_cand hD h
  | _, _, .record hr hm, _, h => by
    have hl := hm.made.length_eq
    generalize hv : Value.record _ _ = v at h
    cases h with
    | record hr' hl' h =>
      cases hr.symm.trans hr'
      injection hv with _ hz
      rw [List.length_map] at hl
      rw [← zip_injective (by rw [List.length_map, hl]) (by rw [List.length_map, hl']) hz] at h
      exact hm.no_cand hD h
  | _, _, .variant ht hd he hb ha hm, _, .minimal h hne => hne (h.unique (.variant ht hd he hb ha hm))
  | _, _, .variant (T := T) (args := args) (C := C) (σs := σs) ht hd he _ ha _, _,
      .payload ht' hc hσ _ => by
    cases ht.symm.trans ht'
    cases ctor_unique hD ht (σs := σs) (by rw [he]; simp) hc
    have := hd.2 _ (List.all_eq_true.1 ha _ (List.mem_of_getElem? hσ))
    omega
  | _, _, .variant (σs := σs) ht _ he _ _ hm, _, .inPayload ht' hc h => by
    cases ht.symm.trans ht'
    cases ctor_unique hD ht (σs := σs) (by rw [he]; simp) hc
    exact hm.no_cand hD h

theorem MinimalAll.no_cand (hD : CtorNames D) : ∀ {τs vs}, MinimalAll D τs vs →
    ∀ {ws}, ¬PartCand D F τs vs ws
  | _, _, .cons h _, _, .here hc => h.no_cand hD hc
  | _, _, .cons _ hs, _, .there hc => hs.no_cand hD hc

end

/-! ## Values without a candidate are minimal -/

theorem removal_nil {α : Type} {vs : List α} (h : vs ≠ []) : Removal vs [] :=
  ⟨fun he => h he.symm, .inl rfl⟩

mutual

theorem Made.minimal (hD : CtorNames D) : ∀ {τ v}, Made D τ v → Generable D τ →
    (∀ c, ¬Cand D F τ v c) → Minimal D τ v
  | _, _, .int (n := n) _, _, h => by
    have : n = 0 := by
      by_cases h0 : n = 0
      · exact h0
      · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ fun he => h0 (intCands_nil.1 he)
        exact absurd (.int hc) (h _)
    subst this; exact .int
  | _, _, .float (x := x) hx, _, h => by
    have : x = zeroFloat x.type := (F.zero x).1 (by
      rw [List.eq_nil_iff_forall_not_mem]; exact fun c hc => h _ (.float hc))
    rw [hx] at this; rw [this]; exact .float
  | _, _, .bool (b := b), _, h => by
    cases b with
    | false => exact .bool
    | true => exact absurd .bool (h _)
  | _, _, .str (s := s), _, h => by
    have : s.toList = [] := charCands_nil.1 (by
      rw [List.eq_nil_iff_forall_not_mem]; exact fun c hc => h _ (.str hc))
    have : s = "" := by simpa using this
    rw [this]; exact .str
  | _, _, .unit, _, _ => .unit
  | _, _, .list (vs := vs) _, _, h => by
    by_cases h0 : vs = []
    · subst h0; exact .list
    · exact absurd (.removal (removal_nil h0)) (h _)
  | _, _, .map (es := es) _ _, _, h => by
    by_cases h0 : es = []
    · subst h0; exact .map
    · exact absurd (.entries (removal_nil h0)) (h _)
  | _, _, .tuple hm, hg, h =>
    .tuple (hm.minimal hD (fun σ hσ => hg.part (.tuple hσ)) fun ws hw => h _ (.tuple hw))
  | _, _, .record hr hm, hg, h => by
    refine .record hr (hm.minimal hD (fun σ hσ => ?_) fun ws hw => h _ (.record hr ?_ hw))
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ; exact hg.part (.field hr hf)
    · rw [← hm.length_eq, List.length_map]
  | _, _, .variant (T := T) (C := C) (vs := vs) _ _ _, hg, h => by
    obtain ⟨m, hm⟩ := exists_minimal hg
    by_cases he : m = .variant T C vs
    · rw [← he]; exact hm
    · exact absurd (.minimal hm he) (h _)

theorem MadeAll.minimal (hD : CtorNames D) : ∀ {τs vs}, MadeAll D τs vs →
    (∀ τ ∈ τs, Generable D τ) → (∀ ws, ¬PartCand D F τs vs ws) → MinimalAll D τs vs
  | _, _, .nil, _, _ => .nil
  | _, _, .cons h hs, hg, hn =>
    .cons (h.minimal hD (hg _ List.mem_cons_self) fun _ hc => hn _ (.here hc))
      (hs.minimal hD (fun σ hσ => hg σ (List.mem_cons_of_mem _ hσ)) fun _ hw => hn _ (.there hw))

end

/-- **The values without a candidate are the minimal values** (tests.shrink-candidates and
tests.minimal-values). So a property that fails in one way on every value shrinks to the minimal
values of its parameters' types. -/
theorem minimal_iff (hD : CtorNames D) {τ : Ty} {v : Value} (hg : Generable D τ)
    (hm : Made D τ v) : Minimal D τ v ↔ ∀ c, ¬Cand D F τ v c :=
  ⟨fun h _ => h.no_cand hD, hm.minimal hD hg⟩

/-! ## No chain goes on for ever -/

/-- No chain of candidates from the value goes on for ever. -/
def Ends (D : Decls) (F : FloatCands) (τ : Ty) (v : Value) : Prop :=
  Acc (fun c v => Cand D F τ v c) v

/-- One element replaced by one below it. -/
def Below {α : Type} (r : α → α → Prop) (ws vs : List α) : Prop :=
  ∃ xs v c ys, vs = xs ++ v :: ys ∧ ws = xs ++ c :: ys ∧ r c v

theorem below_acc {α : Type} {r : α → α → Prop} : ∀ vs : List α, (∀ v ∈ vs, Acc r v) →
    Acc (Below r) vs
  | [], _ => .intro _ fun ws h => by obtain ⟨xs, v, c, ys, h, _⟩ := h; simp at h
  | v :: vs, h => by
    have hv := h v List.mem_cons_self
    have hvs := below_acc vs fun w hw => h w (List.mem_cons_of_mem _ hw)
    clear h
    induction hv generalizing vs with
    | intro v _ ihv =>
      induction hvs with
      | intro vs hvs ihvs =>
        refine .intro _ fun ws hw => ?_
        obtain ⟨xs, u, c, ys, h1, rfl, hr⟩ := hw
        cases xs with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h1
          exact ihv c hr vs (.intro _ hvs)
        | cons x xs =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h1
          exact ihvs _ ⟨xs, u, c, ys, rfl, rfl, hr⟩

/-- A step of a list: some elements are removed, or one is replaced by one below it. -/
def ListStep {α : Type} (r : α → α → Prop) (ws vs : List α) : Prop := Removal vs ws ∨ Below r ws vs

theorem list_acc {α : Type} {r : α → α → Prop} : ∀ n (vs : List α), vs.length ≤ n →
    (∀ v ∈ vs, Acc r v) → Acc (ListStep r) vs := by
  intro n
  induction n with
  | zero =>
    intro vs hn _
    cases vs with
    | nil =>
      refine .intro _ fun ws h => ?_
      rcases h with h | ⟨xs, v, c, ys, h, _⟩
      · exact (not_removal_nil h).elim
      · simp at h
    | cons _ _ => simp at hn
  | succ n ih =>
    intro vs hn hv
    have hb := below_acc vs hv
    induction hb with
    | intro vs _ ihb =>
      refine .intro _ fun ws h => ?_
      rcases h with h | h
      · have := h.length_lt
        exact ih ws (by omega) fun w hw => hv w (h.sublist.subset hw)
      · refine ihb ws h ?_ ?_
        · obtain ⟨xs, v, c, ys, rfl, rfl, _⟩ := h; simpa using hn
        · obtain ⟨xs, v, c, ys, rfl, rfl, hr⟩ := h
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact hv w (List.mem_append_left _ hw)
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact (hv v (by simp)).inv hr
            · exact hv w (by simp [hw])

end Stilt.Recovery
