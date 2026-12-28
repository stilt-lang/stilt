import Stilt.Recovery.Descent

/-!
# No chain of candidates goes on for ever

`cand_ends`, by induction on the value: a component's chains end, so those of a tuple, a list, a
map or a variant do. A variant steps to its type's minimal value, which has no candidate; to a
payload, whose chains end; or to a variant with one payload less.

With `Stilt.Recovery.Shrink`, this says that shrinking ends for a property's values without the
bound of 1,000 runs, which only bounds how long it takes.
-/

namespace Stilt.Recovery

variable {D : Decls} {F : FloatCands}

/-- The chains of each component end. -/
inductive EndsAll (D : Decls) (F : FloatCands) : List Ty → List Value → Prop
  | nil : EndsAll D F [] []
  | cons {τ τs v vs} : Ends D F τ v → EndsAll D F τs vs → EndsAll D F (τ :: τs) (v :: vs)

theorem EndsAll.at : ∀ {τs vs}, EndsAll D F τs vs → ∀ {i : Nat} {τ v}, τs[i]? = some τ →
    vs[i]? = some v → Ends D F τ v
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h hs, i, _, _, h1, h2 => by
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact h
    | succ i => exact hs.at (by simpa using h1) (by simpa using h2)

theorem EndsAll.step : ∀ {τs vs ws}, EndsAll D F τs vs → PartCand D F τs vs ws →
    EndsAll D F τs ws
  | _, _, _, .cons h hs, .here hc => .cons (h.inv hc) hs
  | _, _, _, .cons h hs, .there hc => .cons h (hs.step hc)

theorem cons_acc {τ : Ty} {τs : List Ty} {v : Value} (hv : Ends D F τ v) :
    ∀ {vs}, Acc (fun ws vs => PartCand D F τs vs ws) vs →
      Acc (fun ws vs => PartCand D F (τ :: τs) vs ws) (v :: vs) := by
  induction hv with
  | intro v _ ihv =>
    intro vs hs
    induction hs with
    | intro vs hvs ihvs =>
      refine .intro _ fun ws hw => ?_
      cases hw with
      | here hc => exact ihv _ hc (.intro _ hvs)
      | there hc => exact ihvs _ hc

theorem EndsAll.acc : ∀ {τs vs}, EndsAll D F τs vs →
    Acc (fun ws vs => PartCand D F τs vs ws) vs
  | _, _, .nil => .intro _ fun _ h => nomatch h
  | _, _, .cons h hs => cons_acc h hs.acc

theorem endsAll_replicate {τ : Ty} : ∀ {n vs}, EndsAll D F (List.replicate n τ) vs →
    ∀ v ∈ vs, Ends D F τ v
  | 0, _, h, v, hv => by cases h; cases hv
  | n + 1, _, h, v, hv => by
    rw [List.replicate_succ] at h
    cases h with
    | cons h hs =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h
      · exact endsAll_replicate hs v hv

/-! ## Each kind of value -/

theorem ends_scalar {α : Type} {μ : α → Nat} {f : α → Value} {τ : Ty}
    (h : ∀ x c, Cand D F τ (f x) c → ∃ y, c = f y ∧ μ y < μ x) (x : α) : Ends D F τ (f x) := by
  have key : ∀ n x, μ x ≤ n → Ends D F τ (f x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact .intro _ fun c hc => by obtain ⟨y, _, hy⟩ := h x c hc; omega
    | succ n ih =>
      intro x hx
      exact .intro _ fun c hc => by obtain ⟨y, rfl, hy⟩ := h x c hc; exact ih y (by omega)
  exact key _ x (Nat.le_refl _)

/-- Every candidate of an integer is of its type, so the whole chain is. -/
theorem ends_int {k : IntTy} : ∀ n x, intSize x ≤ n → k.Contains x → Ends D F (.int k) (.int x) := by
  intro n
  induction n with
  | zero =>
    intro x hx hk
    refine .intro _ fun c hc => ?_
    cases hc with | int hc => have := (intCands_spec hk hc).2; omega
  | succ n ih =>
    intro x hx hk
    refine .intro _ fun c hc => ?_
    cases hc with
    | int hc =>
      have := intCands_spec hk hc
      exact ih _ (by omega) this.1

theorem ends_list {τ : Ty} {vs : List Value} (h : ∀ v ∈ vs, Ends D F τ v) :
    Ends D F (.list τ) (.list vs) := by
  have := list_acc (r := fun c v => Cand D F τ v c) _ vs (Nat.le_refl _) h
  clear h
  induction this with
  | intro vs _ ih =>
    refine .intro _ fun c hc => ?_
    generalize hv : Value.list vs = v at hc
    cases hc with
    | removal h => cases hv; exact ih _ (.inl h)
    | element h => cases hv; exact ih _ (.inr ⟨_, _, _, _, rfl, rfl, h⟩)

theorem ends_map {κ τ : Ty} {es : List (Value × Value)} (h : ∀ e ∈ es, Ends D F τ e.2) :
    Ends D F (.map κ τ) (.mapOf es none) := by
  have := list_acc (r := fun (c e : Value × Value) => c.1 = e.1 ∧ Cand D F τ e.2 c.2) _ es
    (Nat.le_refl _) (by
      intro e he
      obtain ⟨k, v⟩ := e
      have := h _ he
      clear he h
      induction (show Ends D F τ v from this) with
      | intro v _ ih =>
        refine .intro _ fun c hc => ?_
        obtain ⟨k', c⟩ := c
        obtain ⟨rfl, hc⟩ := hc
        exact ih c hc (this.inv hc))
  clear h
  induction this with
  | intro es _ ih =>
    refine .intro _ fun c hc => ?_
    generalize hv : Value.mapOf es none = v at hc
    cases hc with
    | entries h => obtain ⟨rfl, _⟩ := mapOf_injective hv; exact ih _ (.inl h)
    | entry h =>
      obtain ⟨rfl, _⟩ := mapOf_injective hv
      exact ih _ (.inr ⟨_, _, _, _, rfl, rfl, rfl, h⟩)

theorem ends_tuple {τs : List Ty} {vs : List Value} (h : EndsAll D F τs vs) :
    Ends D F (.tuple τs) (.tuple vs) := by
  induction h.acc with
  | intro vs _ ih =>
    refine .intro _ fun c hc => ?_
    generalize hv : Value.tuple vs = v at hc
    cases hc with
    | tuple hc =>
      rw [← tuple_injective hv] at hc
      exact ih _ hc (h.step hc)

theorem ends_record {R : Name} {args : List Ty} {r : RecordDecl} (hr : D.record? R = some r)
    {vs : List Value} (hl : vs.length = (r.fieldsAt args).length)
    (h : EndsAll D F ((r.fieldsAt args).map Prod.snd) vs) :
    Ends D F (.record R args) (.record R (((r.fieldsAt args).map Prod.fst).zip vs)) := by
  induction h.acc with
  | intro vs _ ih =>
    refine .intro _ fun c hc => ?_
    generalize hv : Value.record R _ = v at hc
    cases hc with
    | record hr' hl' hc =>
      cases hr.symm.trans hr'
      injection hv with _ hz
      rw [← zip_injective (by rw [List.length_map, hl]) (by rw [List.length_map, hl']) hz] at hc
      exact ih _ hc (hc.length_eq.symm.trans hl) (h.step hc)

theorem ends_variant (hD : CtorNames D) {T : Name} {args : List Ty} {t : VariantDecl}
    (ht : D.variant? T = some t) {C : Name} {σs : List Ty} (hc : (C, σs) ∈ t.ctorsAt args)
    {vs : List Value} (h : EndsAll D F σs vs) : Ends D F (.variant T args) (.variant T C vs) := by
  induction h.acc with
  | intro vs _ ih =>
    refine .intro _ fun c hcand => ?_
    cases hcand with
    | minimal hm _ => exact .intro _ fun _ hn => absurd hn (hm.no_cand hD)
    | payload ht' hc' hσ hw =>
      cases ht.symm.trans ht'
      cases ctor_unique hD ht hc hc'
      exact h.at hσ hw
    | inPayload ht' hc' hp =>
      cases ht.symm.trans ht'
      cases ctor_unique hD ht hc hc'
      exact ih _ hp (h.step hp)

mutual

/-- **No chain of candidates goes on for ever** (tests.shrinking), from any value of a type that
a property may have. -/
theorem cand_ends (hD : CtorNames D) : ∀ {τ v}, Made D τ v → Ends D F τ v
  | _, _, .int h => ends_int _ _ (Nat.le_refl _) h
  | _, _, .float (x := x) _ => ends_scalar (f := .float) (μ := F.size) (fun x c hc => by
      cases hc with | float hc => exact ⟨_, rfl, F.smaller _ _ hc⟩) x
  | _, _, .bool (b := b) => ends_scalar (f := .bool) (μ := fun b => if b then 1 else 0)
      (fun x c hc => by cases hc; exact ⟨false, rfl, by simp⟩) b
  | _, _, .str (s := s) => ends_scalar (f := .str) (μ := fun s => charsSize s.toList) (fun x c hc => by
      cases hc with | str hc => exact ⟨_, rfl, by simpa using charCands_smaller hc⟩) s
  | _, _, .unit => .intro _ fun _ h => nomatch h
  | _, _, .tuple h => ends_tuple (cands_end hD h)
  | _, _, .record hr h => ends_record hr (by rw [← h.length_eq, List.length_map]) (cands_end hD h)
  | _, _, .variant ht hc h => ends_variant hD ht hc (cands_end hD h)
  | _, _, .list h => ends_list (endsAll_replicate (cands_end hD h))
  | _, _, .map _ h => ends_map fun _ he =>
      endsAll_replicate (cands_end hD h) _ (List.mem_map_of_mem he)

theorem cands_end (hD : CtorNames D) : ∀ {τs vs}, MadeAll D τs vs → EndsAll D F τs vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (cand_ends hD h) (cands_end hD hs)

end

/-- **Shrinking ends without the bound on its runs** (tests.shrinking), whatever the closure
does. -/
theorem shrinking_ends (hD : CtorNames D) {τ : Ty} {v : Value} (hm : Made D τ v)
    {cands : Value → List Value} (hc : ∀ v, ∀ c ∈ cands v, Cand D F τ v c) (run : Value → Verdict) :
    ∃ N, ∀ n ≥ N, runs cands run (run v) n v (cands v) < n :=
  shrink_ends (Subrelation.accessible (q := fun c v => c ∈ cands v)
    (r := fun c v => Cand D F τ v c) (fun h => hc _ _ h) (cand_ends hD hm)) _

/-- **A counterexample isn't always the smallest failing value** (tests.shrinking). A property of
one `i64` that is false for 6 and 4 alone, and whose case is 6, has the counterexample 6: its
candidates are 0, 3 and 5. -/
theorem smaller_exists :
    let run : Int → Verdict := fun x => if x = 6 ∨ x = 4 then .isFalse else .holds
    intCands .i64 6 = [0, 3, 5] ∧ counterexample (intCands .i64) run 6 = 6 ∧ run 4 = .isFalse ∧
      intSize 4 < intSize 6 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have h : intCands .i64 6 = [0, 3, 5] := by decide
  simp [counterexample, h, shrink, sameWay]

end Stilt.Recovery
