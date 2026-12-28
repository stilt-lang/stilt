import Stilt.Recovery.Mistakes

/-!
# A mistake that blurs gives its own diagnostics

The induction of `Stilt.Recovery.Mistakes`: wherever a mistake that blurs stands in an
expression that had no diagnostic, the whole has the mistake's diagnostics and no other, a type
that the error type at most blurs, and no new raise but of the error type (`Plant.swap`).
What comes before the mistake is checked as it was, and what comes after it is checked under
types that it blurs, where no diagnostic arises (`check_mono`).
-/

namespace Stilt.Recovery

variable {E : Env}

/-- The same call, one of whose arguments holds the mistake. -/
theorem callRes_swap {p : Nat} {c : Found Sig} {u : Diag} {k : Bool} {n : Nat} {r' r : Res}
    {ds : List Diag} (h : r'.Swap r ds) : (callRes p c u k n r').Swap (callRes p c u k n r) ds := by
  cases c with
  | missing =>
    refine ⟨.refl _, (h.sites.append (.refl _)).append (.refl _), fun hd => ?_⟩
    simp [callRes, Res.at] at hd
  | broken => exact ⟨.refl _, (h.sites.append (.refl _)).append (.refl _), h.diags⟩
  | found s =>
    refine ⟨.refl _, (h.sites.append (.refl _)).append (.refl _), fun hd => ?_⟩
    simp only [callRes, Res.at, List.append_eq_nil_iff] at hd ⊢
    rw [h.diags hd.1.1, hd.1.2, hd.2]; simp

/-- The same method, whose receiver holds the mistake: the receiver may have the error type,
which has every method. -/
theorem callRes_receiver {p : Nat} {c' c : Found Sig} {u : Diag} {k : Bool} {n : Nat}
    {r' r : Res} {ds : List Diag} (hc : Found.Blurs Sig.Blurs c' c) (h : r'.Swap r ds) :
    (callRes p c' u k n r').Swap (callRes p c u k n r) ds := by
  -- Compared with the call whose receiver is clean but has the same type, only the
  -- diagnostics of the receiver differ.
  have hb : (callRes p c' u k n ⟨r'.type, r'.sites, []⟩).Blurs
      (callRes p c u k n ⟨r.type, r.sites, []⟩) :=
    callRes_blurs hc ⟨h.type, h.sites, List.Sublist.refl _⟩
  have split : ∀ (c : Found Sig) (r : Res), (callRes p c u k n r).type =
        (callRes p c u k n ⟨r.type, r.sites, []⟩).type ∧
      (callRes p c u k n r).sites = (callRes p c u k n ⟨r.type, r.sites, []⟩).sites ∧
      (callRes p c u k n r).diags = r.diags ++ (callRes p c u k n ⟨r.type, r.sites, []⟩).diags := by
    intro c r
    cases c <;> simp [callRes, Res.at]
  obtain ⟨t', s', d'⟩ := split c' r'
  obtain ⟨t, s, d''⟩ := split c r
  refine ⟨by rw [t', t]; exact hb.type, by rw [s', s]; exact hb.sites, fun hd => ?_⟩
  rw [d'', List.append_eq_nil_iff] at hd
  rw [d', h.diags hd.1, hb.clean hd.2]; simp

/-- The diagnostics that end a form, once the part before them holds the mistake. -/
theorem Res.Swap.withDiags {r' r : Res} {ds : List Diag} (h : r'.Swap r ds) {es' es : List Diag}
    (hs : es'.Sublist es) :
    Res.Swap ⟨r'.type, r'.sites, r'.diags ++ es'⟩ ⟨r.type, r.sites, r.diags ++ es⟩ ds := by
  refine ⟨h.type, h.sites, fun hd => ?_⟩
  simp only [List.append_eq_nil_iff] at hd ⊢
  simp [h.diags hd.1, List.sublist_nil.1 (hd.2 ▸ hs)]

/-- The result of the expression itself, at its place. -/
theorem Res.Swap.at {p : Nat} {t' t : ETy} {r' r : Res} {ds : List Diag} (h : r'.Swap r ds)
    (ht : ETy.Blurs t' t) : (Res.at p t' r'.sites r'.diags).Swap (Res.at p t r.sites r.diags) ds :=
  ⟨(Res.at_blurs (p := p) ht h.sites (List.nil_sublist [])).type,
    (Res.at_blurs (p := p) ht h.sites (List.nil_sublist [])).sites, h.diags⟩

/-- The field of a record's expression that holds the mistake. -/
theorem field_swap {p : Nat} {f : Name} {r' r : Res} {ds : List Diag} {e' e : Src} {Γ : Scope}
    {w : Option ETy} {k : Bool} (hr' : r' = check E Γ none k e') (hr : r = check E Γ none k e)
    (h : r'.Swap r ds) : (check E Γ w k (.field p e' f)).Swap (check E Γ w k (.field p e f)) ds := by
  -- As for the receiver of a method: only the diagnostics of the record differ.
  let F : Res → Res := fun r => match E.fieldsOf r.type with
    | .missing => .at p .err r.sites (r.diags ++ [⟨p, .noField, ""⟩])
    | .broken => .at p .err r.sites r.diags
    | .found fs =>
      match fs.lookup f with
      | none => .at p .err r.sites (r.diags ++ [⟨p, .noField, ""⟩])
      | some t => .at p t r.sites r.diags
  have hb : (F ⟨r'.type, r'.sites, []⟩).Blurs (F ⟨r.type, r.sites, []⟩) :=
    field_blurs (.refl E) ⟨h.type, h.sites, List.Sublist.refl _⟩
  have split : ∀ r : Res, (F r).type = (F ⟨r.type, r.sites, []⟩).type ∧
      (F r).sites = (F ⟨r.type, r.sites, []⟩).sites ∧
      (F r).diags = r.diags ++ (F ⟨r.type, r.sites, []⟩).diags := by
    intro r
    simp only [F]
    cases E.fieldsOf r.type with
    | missing => simp [Res.at]
    | broken => simp [Res.at]
    | found fs => dsimp only; split <;> simp [Res.at]
  obtain ⟨t', s', d'⟩ := split r'
  obtain ⟨t, s, d''⟩ := split r
  have h1 : check E Γ w k (.field p e' f) = F r' := by rw [hr']; rfl
  have h2 : check E Γ w k (.field p e f) = F r := by rw [hr]; rfl
  rw [h1, h2]
  refine ⟨by rw [t', t]; exact hb.type, by rw [s', s]; exact hb.sites, fun hd => ?_⟩
  rw [d'', List.append_eq_nil_iff] at hd
  rw [d', h.diags hd.1, hb.clean hd.2]; simp

/-- A left operand that holds the mistake: the right one is checked against its type, or
against the error type. -/
theorem addLeft_swap {p : Nat} {m e b : Src} {ds : List Diag} {Γ : Scope} {w : Option ETy} {k : Bool}
    (h : (check E Γ w k m).Swap (check E Γ w k e) ds) :
    (check E Γ w k (.add p m b)).Swap (check E Γ w k (.add p e b)) ds := by
  have hb : ∀ {u' u : ETy}, ETy.Blurs u' u →
      ((check E Γ (some u') k b).against .mismatch (some u') b.pos).Blurs
        ((check E Γ (some u) k b).against .mismatch (some u) b.pos) := fun hu =>
    Res.against_blurs (.type hu) (check_mono (.refl E) k b (.refl Γ) (.type hu))
  have ht := h.type
  simp only [check]
  generalize check E Γ w k m = r' at h ht
  generalize check E Γ w k e = r at h ht
  obtain ⟨t', s', d'⟩ := r'
  obtain ⟨t, s, d''⟩ := r
  simp only at ht ⊢
  cases ht with
  | err =>
    cases t <;> dsimp only
    case err => exact (h.andThen (hb (.refl _))).at (p := p) (.refl _)
    case int => exact (h.andThen (hb (.err _))).at (p := p) (.err _)
    case never => exact (h.andThen (hb (.err _))).at (p := p) (.err _)
    all_goals
      refine ⟨.refl _, ((h.sites).append ?_).append (.refl _), fun hd => ?_⟩
      · have := check_mono (.refl E) k b (.refl Γ) (WantBlurs.err)
        exact this.sites
      · simp [Res.at] at hd
  | refl =>
    cases t' <;> dsimp only
    case err => exact (h.andThen (hb (.refl _))).at (p := p) (.refl _)
    case int => exact (h.andThen (hb (.refl _))).at (p := p) (.refl _)
    case never => exact (h.andThen (hb (.refl _))).at (p := p) (.refl _)
    all_goals
      refine ⟨.refl _, ((h.sites).append (.refl _)).append (.refl _), fun hd => ?_⟩
      simp [Res.at] at hd
  | list =>
    refine ⟨.refl _, ((h.sites).append (.refl _)).append (.refl _), fun hd => ?_⟩
    simp [Res.at] at hd

/-- A right operand that holds the mistake. -/
theorem addRight_swap {p : Nat} {a m e : Src} {ds : List Diag} {Γ : Scope} {w : Option ETy} {k : Bool}
    (h : (check E Γ (rightWant (check E Γ w k a).type) k m).Swap
      (check E Γ (rightWant (check E Γ w k a).type) k e) ds) :
    (check E Γ w k (.add p a m)).Swap (check E Γ w k (.add p a e)) ds := by
  simp only [check]
  generalize check E Γ w k a = r at h
  have good : ∀ u : ETy, ((check E Γ (some u) k m).Swap (check E Γ (some u) k e) ds) →
      (Res.at p (match u with | .err => .err | u => u)
        (r.sites ++ ((check E Γ (some u) k m).against .mismatch (some u) m.pos).sites)
        (r.diags ++ ((check E Γ (some u) k m).against .mismatch (some u) m.pos).diags)).Swap
      (Res.at p (match u with | .err => .err | u => u)
        (r.sites ++ ((check E Γ (some u) k e).against .mismatch (some u) e.pos).sites)
        (r.diags ++ ((check E Γ (some u) k e).against .mismatch (some u) e.pos).diags)) ds := by
    intro u hu
    have hu := hu.against .mismatch (some u) e.pos (q := m.pos)
    refine ⟨.refl _, ((SitesBlur.refl _).append hu.sites).append (.refl _), fun hd => ?_⟩
    simp only [Res.at, List.append_eq_nil_iff] at hd ⊢
    simp [hd.1, hu.diags hd.2]
  obtain ⟨t, s, d'⟩ := r
  simp only at h ⊢
  cases t <;> dsimp only [rightWant] at h ⊢
  case err => exact good _ h
  case int => exact good _ h
  case never => exact good _ h
  all_goals
    refine ⟨.refl _, ((SitesBlur.refl _).append h.sites).append (.refl _), fun hd => ?_⟩
    simp [Res.at] at hd

end Stilt.Recovery
