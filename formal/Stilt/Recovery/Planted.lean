import Stilt.Recovery.Contained

/-!
# A mistake that blurs gives its own diagnostics, wherever it stands

`Plant.swap`, the induction whose cases `Stilt.Recovery.Contained` prepares.
-/

namespace Stilt.Recovery

variable {E : Env}

mutual

/-- **One mistake that blurs, in an expression without diagnostics, gives its own diagnostics, and
no other.** The expression keeps a type that the error type at most blurs. -/
theorem Plant.swap : ∀ {Γ w k m e ds}, Plant E Γ w k m e ds →
    (check E Γ w k m).Swap (check E Γ w k e) ds
  | _, _, _, _, _, _, .here ht hs hd => ⟨ht, hs, fun _ => hd⟩
  | Γ, w, k, _, e, ds, .insertLet (p := p) (x := x) (ann := ann) (m := m) (r := r) hx hr hs hd => by
    have h : check E ((x, (E.binding p x r.type).1) :: Γ) w k e = check E Γ w k e :=
      check_avoids E e w k (.bind x _ Γ) hx
    simp only [check, ← hr, h]
    refine ⟨.refl _, SitesBlur.prepend hs (.refl _), fun hc => ?_⟩
    dsimp only
    rw [hd, hc]; simp
  | Γ, w, k, _, e, ds, .insertStatement hr hs hd => by
    simp only [check, ← hr]
    refine ⟨.refl _, SitesBlur.prepend hs (.refl _), fun hc => ?_⟩
    dsimp only
    rw [hd, hc]; simp
  | _, _, _, _, _, _, .field h => field_swap rfl rfl h.swap
  | _, _, _, _, _, _, .addLeft h => addLeft_swap h.swap
  | _, _, _, _, _, _, .addRight h => addRight_swap h.swap
  | Γ, w, k, _, _, _, .interp h => by
    have h := h.swap
    simp only [check]
    exact ⟨.refl _, h.sites, (h.withDiags
      (sublist_if ((Env.Blurs.refl E).showable_blurs h.type))).diags⟩
  | _, _, _, _, _, _, .call h => by
    simp only [check, h.length_eq]
    exact callRes_swap h.swap
  | Γ, _, k, _, _, _, .receiver (n := n) (args := args) h => by
    have h := h.swap
    have hm := (Env.Blurs.refl E).methodOf_blurs n h.type
    have ha := checkArgs_mono (.refl E) k args (.refl Γ) (wantsOf_blurs hm)
    simp only [check]
    refine callRes_receiver hm ?_
    have := h.andThen ha
    exact ⟨.refl _, this.sites, this.diags⟩
  | _, _, _, _, _, _, .method h => by
    simp only [check, h.length_eq]
    refine callRes_swap ⟨.refl _, (SitesBlur.refl _).append h.swap.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    simp [hd.1, h.swap.diags hd.2]
  | Γ, w, k, _, _, _, .letInit (p := p) (x := x) (ann := ann) (m := m) (e := e) (body := body) h => by
    have h := h.swap.against .mismatch ((ann.map E.resolve).map Prod.fst) e.pos (q := m.pos)
    have hb := (Env.Blurs.refl E).binding_blurs p x h.type
    have hs := check_mono (.refl E) k body (.cons (x := x) hb.1 (.refl Γ)) (.refl w)
    simp only [check]
    refine ⟨hs.type, h.sites.append hs.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1.1, h.diags hd.1.1.2, hb.2, hd.1.2, hs.clean hd.2]; simp
  | _, _, _, _, _, _, .letBody hr h => by
    have h := h.swap
    simp only [check, ← hr]
    refine ⟨h.type, (SitesBlur.refl _).append h.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1.1, hd.1.1.2, hd.1.2, h.diags hd.2]; simp
  | _, _, _, _, _, _, .seqLeft (m := m) (e := e) h => by
    have h := h.swap.against .unused (some .unit) e.pos (q := m.pos)
    simp only [check]
    exact h.andThen (.refl _)
  | _, _, _, _, _, _, .seqRight h => by
    have h := h.swap
    simp only [check]
    refine ⟨h.type, (SitesBlur.refl _).append h.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1, h.diags hd.2]; simp
  | _, _, _, _, _, _, .cond (m := m) (e := e) h => by
    have h := h.swap.against .mismatch (some .bool) e.pos (q := m.pos)
    simp only [check]
    refine ⟨.refl _, (h.sites.append (.refl _)).append (.refl _), fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [h.diags hd.1.1, hd.1.2, hd.2]; simp
  | Γ, w, k, _, _, _, .thenBranch (m := m) (e := e) (b := b) h => by
    have h := h.swap.against .mismatch w e.pos (q := m.pos)
    have hu := nextWant_blurs (.refl w) h.type
    have hv := Res.against_blurs (c := .mismatch) (p := b.pos) hu
      (check_mono (.refl E) k b (.refl Γ) hu)
    simp only [check]
    refine ⟨getD_blurs (nextWant_blurs hu hv.type), ((SitesBlur.refl _).append h.sites).append hv.sites,
      fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1, h.diags hd.1.2, hv.clean hd.2]; simp
  | _, w, _, _, _, _, .elseBranch (m := m) (e := e) (r := r) hr h => by
    have h := h.swap.against .mismatch (nextWant w r.type) e.pos (q := m.pos)
    simp only [check, ← hr]
    refine ⟨getD_blurs (nextWant_blurs (.refl _) h.type), (SitesBlur.refl _).append h.sites,
      fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1, hd.1.2, h.diags hd.2]; simp
  | Γ, _, k, _, _, _, .raise (p := p) (m := m) (e := e) h => by
    have h := h.swap
    simp only [check]
    refine ⟨.refl _, h.sites.append ?_, h.diags⟩
    have ht := h.type
    generalize (check E Γ none k m).type = t' at ht
    generalize (check E Γ none k e).type = t at ht
    by_cases hn : t = .never
    · subst hn
      cases ht with
      | err => exact .err .nil
      | refl => exact .nil
    · have hn' : t' ≠ .never := by rintro rfl; cases ht; exact hn rfl
      rw [ite_eq_right hn, ite_eq_right hn']; exact .cons ht .nil
  | _, _, _, _, _, _, .tryE h => by
    have h := h.swap
    simp only [check]
    refine h.withDiags ?_
    split
    · rename_i hs
      split
      · exact List.Sublist.refl _
      · rename_i hs'; exact absurd hs (h.sites.ne_nil hs')
    · exact List.nil_sublist _
  | Γ, w, k, _, _, _, .operand (p := p) (m := m) (e := e) (x := x) (h := b) h => by
    have h := h.swap.against .mismatch w e.pos (q := m.pos)
    have hc := caught_blurs h.sites
    have hb := (Env.Blurs.refl E).binding_blurs p x hc
    have hu := nextWant_blurs (.refl w) h.type
    have hs := Res.against_blurs (c := .mismatch) (p := b.pos) hu
      (check_mono (.refl E) k b (.cons (x := x) hb.1 (.refl Γ)) hu)
    have h2 := twoErrors_blurs hc h.sites
    simp only [check]
    refine ⟨getD_blurs (nextWant_blurs hu hs.type), hs.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    have hn := h.sites.ne_nil (fun hs => by simp [hs] at hd)
    rw [hd.1.1.1.2] at h2
    rw [h.diags hd.1.1.1.1, List.sublist_nil.1 h2, ite_eq_right hn, hb.2, hd.1.2,
      hs.clean hd.2]; simp
  | _, w, _, _, _, _, .handler (m := m) (e := e) (r := r) hr h => by
    have h := h.swap.against .mismatch (nextWant w r.type) e.pos (q := m.pos)
    simp only [check, ← hr]
    refine ⟨getD_blurs (nextWant_blurs (.refl _) h.type), h.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1.1.1, hd.1.1.1.2, hd.1.1.2, hd.1.2, h.diags hd.2]; simp
  | Γ, w, k, _, _, _, .scrutinee (arms := arms) h => by
    have h := h.swap
    have hv := (Env.Blurs.refl E).variantsOf_blurs h.type
    have hs := checkArms_mono (.refl E) k arms [] (.refl Γ) (.refl w) hv
    simp only [check]
    exact (h.andThen hs).withDiags (uncovered_blurs hv)
  | _, _, _, _, _, _, .arm h => by
    have h' := h.swap
    simp only [check, h.names_eq]
    refine ⟨h'.type, (SitesBlur.refl _).append h'.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1, h'.diags hd.1.2, hd.2]; simp

theorem PlantArgs.swap : ∀ {Γ k ts args' args ds}, PlantArgs E Γ k ts args' args ds →
    (checkArgs E Γ k ts args').Swap (checkArgs E Γ k ts args) ds
  | _, _, ts, _, _, _, .here (m := m) (e := e) h => by
    have h := h.swap.against .mismatch (some (ts.headD .err)) e.pos (q := m.pos)
    simp only [checkArgs]
    exact ⟨.refl _, h.sites.append (.refl _), (h.andThen (.refl _)).diags⟩
  | _, _, _, _, _, _, .there h => by
    have h := h.swap
    simp only [checkArgs]
    refine ⟨.refl _, (SitesBlur.refl _).append h.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1, h.diags hd.2]; simp

theorem PlantArms.swap : ∀ {Γ w k cs seen arms' arms ds}, PlantArms E Γ w k cs seen arms' arms ds →
    (checkArms E Γ w k cs seen arms').Swap (checkArms E Γ w k cs seen arms) ds
  | Γ, w, k, cs, seen, _, _, _, .here (C := C) (m := m) (e := e) (rest := rest) h => by
    have h := h.swap.against .mismatch w e.pos (q := m.pos)
    have hs := checkArms_mono (.refl E) k rest (C :: seen) (.refl Γ)
      (nextWant_blurs (.refl w) h.type) (.refl VariantsBlur.refl cs)
    simp only [checkArms]
    refine ⟨hs.type, h.sites.append hs.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1.1, hd.1.1.2, h.diags hd.1.2, hs.clean hd.2]; simp
  | _, _, _, _, _, _, _, _, .there hr h => by
    have h := h.swap
    simp only [checkArms, ← hr]
    refine ⟨h.type, (SitesBlur.refl _).append h.sites, fun hd => ?_⟩
    simp only [List.append_eq_nil_iff] at hd ⊢
    rw [hd.1.1.1, hd.1.1.2, hd.1.2, h.diags hd.2]; simp

/-- The mistake leaves the number of arguments as it was. -/
theorem PlantArgs.length_eq : ∀ {Γ k ts args' args ds}, PlantArgs E Γ k ts args' args ds →
    args'.length = args.length
  | _, _, _, _, _, _, .here _ => rfl
  | _, _, _, _, _, _, .there h => congrArg (· + 1) h.length_eq

/-- The mistake leaves the variants that the arms name as they were. -/
theorem PlantArms.names_eq : ∀ {Γ w k cs seen arms' arms ds},
    PlantArms E Γ w k cs seen arms' arms ds → arms'.names = arms.names
  | _, _, _, _, _, _, _, _, .here _ => rfl
  | _, _, _, _, _, _, _, _, .there _ h => congrArg (_ :: ·) h.names_eq

end

end Stilt.Recovery
