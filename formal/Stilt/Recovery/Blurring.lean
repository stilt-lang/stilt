import Stilt.Recovery.Precision

/-!
# Blurring adds no diagnostic

The induction of `Stilt.Recovery.Precision`: the whole checker, on one program under
declarations, a scope and an expected type that are blurred, gives a blurred type and no
diagnostic that it didn't give before (`check_mono`), and so does a function's body
(`FnSrc.found_mono`).
-/

namespace Stilt.Recovery

variable {E' E : Env}

/-- The checker of a field, once the record's expression is checked. -/
theorem field_blurs (hE : E'.Blurs E) {p : Nat} {f : Name} {r' r : Res} (h : r'.Blurs r) :
    (match E'.fieldsOf r'.type with
      | .missing => Res.at p .err r'.sites (r'.diags ++ [(⟨p, .noField, ""⟩ : Diag)])
      | .broken => .at p .err r'.sites r'.diags
      | .found fs =>
        match fs.lookup f with
        | none => .at p .err r'.sites (r'.diags ++ [(⟨p, .noField, ""⟩ : Diag)])
        | some t => .at p t r'.sites r'.diags).Blurs
    (match E.fieldsOf r.type with
      | .missing => Res.at p .err r.sites (r.diags ++ [(⟨p, .noField, ""⟩ : Diag)])
      | .broken => .at p .err r.sites r.diags
      | .found fs =>
        match fs.lookup f with
        | none => .at p .err r.sites (r.diags ++ [(⟨p, .noField, ""⟩ : Diag)])
        | some t => .at p t r.sites r.diags) := by
  have hf := hE.fieldsOf_blurs h.type
  generalize E'.fieldsOf r'.type = c' at hf
  generalize E.fieldsOf r.type = c at hf
  have more : r'.diags.Sublist (r.diags ++ [(⟨p, .noField, ""⟩ : Diag)]) :=
    h.diags.trans (List.sublist_append_left _ _)
  have both : (r'.diags ++ [(⟨p, .noField, ""⟩ : Diag)]).Sublist (r.diags ++ [(⟨p, .noField, ""⟩ : Diag)]) :=
    h.diags.append (List.Sublist.refl _)
  cases hf with
  | missing => exact Res.at_blurs (.refl _) h.sites both
  | broken =>
    cases c with
    | missing => exact Res.at_blurs (.refl _) h.sites more
    | broken => exact Res.at_blurs (.refl _) h.sites h.diags
    | found fs =>
      dsimp only
      split
      · exact Res.at_blurs (.refl _) h.sites more
      · exact Res.at_blurs (.err _) h.sites h.diags
  | found hfs =>
    rcases hfs.lookup f with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · simp only [h1, h2]; exact Res.at_blurs (.refl _) h.sites both
    · simp only [h1, h2]; exact Res.at_blurs hab h.sites h.diags

mutual

/-- **No diagnostic arises from the error type** (errors.error-type, errors.error-type-raises,
effects.error-type-raises). Under declarations, a scope and an expected
type blurred by the error type, an expression has a blurred type, may raise what it could or
the error type, and has no new diagnostic.

Missing from errors.error-type: bounds other than `Show`, visibility, and the syntax that the
checker of the model doesn't have. -/
theorem check_mono (hE : E'.Blurs E) (k : Bool) :
    ∀ (e : Src) {Γ' Γ : Scope} {w' w : Option ETy}, NamedBlur Γ' Γ → WantBlurs w' w →
      (check E' Γ' w' k e).Blurs (check E Γ w k e)
  | .int p n, _, _, w', w, _, hw => by
    have lit : ∀ i : IntTy, (⟨.int i, [], if i.Contains n then [] else [⟨p, .range, ""⟩]⟩ : Res).Blurs
        ⟨.int i, [], if i.Contains n then [] else [⟨p, .range, ""⟩]⟩ := fun _ => .refl _
    have err : ∀ r : Res, r.sites = [] → (Res.at p .err [] []).Blurs r := fun r hr =>
      ⟨.err _, by rw [hr]; exact .err .nil, List.nil_sublist _⟩
    cases hw with
    | nothing => exact .refl _
    | err => simp only [check]; exact err _ rfl
    | @type a b hab =>
      cases hab with
      | err => simp only [check]; cases b <;> first | exact .refl _ | exact err _ rfl
      | refl => exact .refl _
      | list => simp only [check]; exact .refl _
  | .bool _ _, _, _, _, _, _, _ => .refl _
  | .str _ _, _, _, _, _, _, _ => .refl _
  | .unit _, _, _, _, _, _, _ => .refl _
  | .nil p, _, _, w', w, _, hw => by
    have err : ∀ r : Res, r.sites = [] → (Res.at p .err [] []).Blurs r := fun r hr =>
      ⟨.err _, by rw [hr]; exact .err .nil, List.nil_sublist _⟩
    cases hw with
    | nothing => exact .refl _
    | err => simp only [check]; exact err _ rfl
    | @type a b hab =>
      cases hab with
      | err => simp only [check]; cases b <;> first | exact .refl _ | exact err _ rfl
      | refl => exact .refl _
      | list h => simp only [check]; exact ⟨.list h, .nil, List.Sublist.refl _⟩
  | .var p x, Γ', Γ, _, _, hΓ, _ => by
    simp only [check]
    rcases hΓ.lookup x with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · simp only [h1, h2]
      have h := hE.const x
      generalize E'.const x = c' at h
      generalize E.const x = c at h
      cases h with
      | missing => exact .refl _
      | broken =>
        cases c with
        | missing => exact Res.at_blurs (.refl _) .nil (List.nil_sublist _)
        | broken => exact .refl _
        | found t => exact Res.at_blurs (.err _) .nil (List.Sublist.refl _)
      | found h => exact Res.at_blurs h .nil (List.Sublist.refl _)
    · simp only [h1, h2]; exact Res.at_blurs hab .nil (List.Sublist.refl _)
  | .field p e f, _, _, _, _, hΓ, _ => by
    simp only [check]
    exact field_blurs hE (check_mono hE k e hΓ .nothing)
  | .add p a b, Γ', Γ, w', w, hΓ, hw => by
    have ha := check_mono hE k a hΓ hw
    have hb : ∀ {u' u}, WantBlurs u' u → _ := fun hu => check_mono hE k b hΓ hu
    have against : ∀ {u' u : ETy}, ETy.Blurs u' u →
        (((check E' Γ' (some u') k b).against .mismatch (some u') b.pos)).Blurs
          ((check E Γ (some u) k b).against .mismatch (some u) b.pos) :=
      fun h => Res.against_blurs (.type h) (hb (.type h))
    have bare : (((check E' Γ' (some .err) k b).against .mismatch (some .err) b.pos)).Blurs
        (check E Γ none k b) := by
      simpa [Res.against] using Res.against_blurs (c := .mismatch) (p := b.pos) .err (hb .err)
    have ht := ha.type
    simp only [check]
    generalize check E' Γ' w' k a = r' at ha ht
    generalize check E Γ w k a = r at ha ht
    obtain ⟨t', s', d'⟩ := r'
    obtain ⟨t, s, d⟩ := r
    simp only at ht ha ⊢
    cases ht with
    | err =>
      have more : ∀ {l' l : List Diag} (q : Diag), l'.Sublist l → l'.Sublist (l ++ [q]) :=
        fun _ h => h.trans (List.sublist_append_left _ _)
      cases t <;> dsimp only
      case err =>
        exact Res.at_blurs (.err _) (ha.sites.append (against (.refl _)).sites)
          (ha.diags.append (against (.refl _)).diags)
      case int i =>
        exact Res.at_blurs (.err _) (ha.sites.append (against (.err _)).sites)
          (ha.diags.append (against (.err _)).diags)
      case never =>
        exact Res.at_blurs (.err _) (ha.sites.append (against (.err _)).sites)
          (ha.diags.append (against (.err _)).diags)
      all_goals
        exact Res.at_blurs (.err _) (ha.sites.append bare.sites)
          (more _ (ha.diags.append bare.diags))
    | refl =>
      cases t' <;> dsimp only
      case err | int | never =>
        exact Res.at_blurs (.refl _) (ha.sites.append (against (.refl _)).sites)
          (ha.diags.append (against (.refl _)).diags)
      all_goals
        exact Res.at_blurs (.refl _) (ha.sites.append (hb .nothing).sites)
          ((ha.diags.append (hb .nothing).diags).append (List.Sublist.refl _))
    | list h =>
      exact Res.at_blurs (.refl _) (ha.sites.append (hb .nothing).sites)
        ((ha.diags.append (hb .nothing).diags).append (List.Sublist.refl _))
  | .interp p e, _, _, _, _, hΓ, _ => by
    have h := check_mono hE k e hΓ .nothing
    exact ⟨.refl _, h.sites, h.diags.append (sublist_if (hE.showable_blurs h.type))⟩
  | .call p f args, _, _, _, _, hΓ, _ =>
    callRes_blurs (hE.fn f) (checkArgs_mono hE k args hΓ (wantsOf_blurs (hE.fn f)))
  | .method p e m args, _, _, _, _, hΓ, _ => by
    have h := check_mono hE k e hΓ .nothing
    have hm := hE.methodOf_blurs m h.type
    have ha := checkArgs_mono hE k args hΓ (wantsOf_blurs hm)
    exact callRes_blurs hm ⟨.refl _, h.sites.append ha.sites, h.diags.append ha.diags⟩
  | .letIn p x ann e body, Γ', Γ, w', w, hΓ, hw => by
    have ha : WantBlurs ((ann.map E'.resolve).map Prod.fst) ((ann.map E.resolve).map Prod.fst) ∧
        ((((ann.map E'.resolve).map Prod.snd).getD []).Sublist
          (((ann.map E.resolve).map Prod.snd).getD [])) := by
      cases ann with
      | none => exact ⟨.nothing, List.Sublist.refl _⟩
      | some a => exact ⟨.type (hE.resolve_blurs a).1, (hE.resolve_blurs a).2⟩
    have h := Res.against_blurs (c := .mismatch) (p := e.pos) ha.1 (check_mono hE k e hΓ ha.1)
    have hb := hE.binding_blurs p x h.type
    have hs := check_mono hE k body (.cons (x := x) hb.1 hΓ) hw
    refine ⟨hs.type, h.sites.append hs.sites, ((ha.2.append h.diags).append ?_).append hs.diags⟩
    rw [hb.2]; exact List.Sublist.refl _
  | .seq _ a b, _, _, _, _, hΓ, hw => by
    have h := Res.against_blurs (c := .unused) (p := a.pos) (.type (.refl .unit))
      (check_mono hE k a hΓ (.type (.refl .unit)))
    have hs := check_mono hE k b hΓ hw
    exact ⟨hs.type, h.sites.append hs.sites, h.diags.append hs.diags⟩
  | .ite _ c a b, _, _, _, _, hΓ, hw => by
    have h := Res.against_blurs (c := .mismatch) (p := c.pos) (.type (.refl .bool))
      (check_mono hE k c hΓ (.type (.refl .bool)))
    have hs := Res.against_blurs (c := .mismatch) (p := a.pos) hw (check_mono hE k a hΓ hw)
    have hu := nextWant_blurs hw hs.type
    have hv := Res.against_blurs (c := .mismatch) (p := b.pos) hu (check_mono hE k b hΓ hu)
    exact ⟨getD_blurs (nextWant_blurs hu hv.type), (h.sites.append hs.sites).append hv.sites,
      (h.diags.append hs.diags).append hv.diags⟩
  | .raise p e, Γ', Γ, _, _, hΓ, _ => by
    have h := check_mono hE k e hΓ .nothing
    refine ⟨.refl _, h.sites.append ?_, h.diags⟩
    have ht := h.type
    generalize (check E' Γ' none k e).type = t' at ht
    generalize (check E Γ none k e).type = t at ht
    by_cases hn : t = .never
    · subst hn
      cases ht with
      | err => exact .err .nil
      | refl => exact .nil
    · have hn' : t' ≠ .never := by rintro rfl; cases ht; exact hn rfl
      rw [ite_eq_right hn, ite_eq_right hn']; exact .cons ht .nil
  | .tryE p e, Γ', Γ, w', w, hΓ, hw => by
    have h := check_mono hE true e hΓ hw
    refine ⟨h.type, h.sites, h.diags.append ?_⟩
    by_cases hs : (check E Γ w true e).sites = []
    · simp only [hs, ite_true]
      split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · simp only [hs, h.sites.ne_nil hs, ite_false]; exact List.Sublist.refl _
  | .catchE p e x b, Γ', Γ, w', w, hΓ, hw => by
    have h := Res.against_blurs (c := .mismatch) (p := e.pos) hw (check_mono hE true e hΓ hw)
    have hc := caught_blurs h.sites
    have hb := hE.binding_blurs p x hc
    have hu := nextWant_blurs hw h.type
    have hs := Res.against_blurs (c := .mismatch) (p := b.pos) hu
      (check_mono hE k b (.cons (x := x) hb.1 hΓ) hu)
    refine ⟨getD_blurs (nextWant_blurs hu hs.type), hs.sites,
      (((h.diags.append (twoErrors_blurs hc h.sites)).append ?_).append ?_).append hs.diags⟩
    · by_cases hn : ((check E Γ w true e).against .mismatch w e.pos).sites = []
      · simp only [hn, ite_true]
        split
        · exact List.Sublist.refl _
        · exact List.nil_sublist _
      · simp only [hn, h.sites.ne_nil hn, ite_false]; exact List.Sublist.refl _
    · rw [hb.2]; exact List.Sublist.refl _
  | .matchE p e arms, _, _, _, _, hΓ, hw => by
    have h := check_mono hE k e hΓ .nothing
    have hv := hE.variantsOf_blurs h.type
    have hs := checkArms_mono hE k arms [] hΓ hw hv
    exact ⟨hs.type, h.sites.append hs.sites, (h.diags.append hs.diags).append (uncovered_blurs hv)⟩

theorem checkArgs_mono (hE : E'.Blurs E) (k : Bool) :
    ∀ (args : Args) {Γ' Γ : Scope} {ts' ts : List ETy}, NamedBlur Γ' Γ →
      (AllBlur ts' ts ∨ ts' = []) → (checkArgs E' Γ' k ts' args).Blurs (checkArgs E Γ k ts args)
  | .nil, _, _, _, _, _, _ => .refl _
  | .cons e rest, _, _, _, _, hΓ, ht => by
    have hh := headD_blurs ht
    have h := Res.against_blurs (c := .mismatch) (p := e.pos) (.type hh.1)
      (check_mono hE k e hΓ (.type hh.1))
    have hs := checkArgs_mono hE k rest hΓ hh.2
    exact ⟨.refl _, h.sites.append hs.sites, h.diags.append hs.diags⟩

theorem checkArms_mono (hE : E'.Blurs E) (k : Bool) :
    ∀ (arms : Arms) (seen : List Name) {Γ' Γ : Scope} {w' w : Option ETy}
      {cs' cs : Found (List (Name × List ETy))}, NamedBlur Γ' Γ → WantBlurs w' w →
      Found.Blurs VariantsBlur cs' cs →
      (checkArms E' Γ' w' k cs' seen arms).Blurs (checkArms E Γ w k cs seen arms)
  | .nil, _, _, _, _, _, _, _, _, hw, _ => ⟨getD_blurs hw, .nil, List.Sublist.refl _⟩
  | .cons q C xs body rest, seen, _, _, _, _, _, _, hΓ, hw, hc => by
    have hp := payload_blurs (q := q) (C := C) (n := xs.length) hc
    have h := Res.against_blurs (c := .mismatch) (p := body.pos) hw
      (check_mono hE k body (NamedBlur.zip_append hp.1 hΓ xs) hw)
    have hs := checkArms_mono hE k rest (C :: seen) hΓ (nextWant_blurs hw h.type) hc
    exact ⟨hs.type, h.sites.append hs.sites,
      ((hp.2.append (unreachable_blurs hc)).append h.diags).append hs.diags⟩

end

/-- A function whose signature has blurred types, and the same body. -/
structure FnSrc.Blurs (d' d : FnSrc) : Prop where
  pos : d'.pos = d.pos
  params : NamedBlur d'.params d.params
  result : ETy.Blurs d'.result d.result
  raises : (d'.raises = none ∧ d.raises = none) ∨
    ∃ a b, d'.raises = some a ∧ d.raises = some b ∧ ETy.Blurs a b
  body : d'.body = d.body

/-- **An error outside a body adds no diagnostic in it** (errors.root-causes): in a function's
body, the error type in its own signature, or in any declaration it uses, gives rise to none. -/
theorem FnSrc.found_mono (hE : E'.Blurs E) {d' d : FnSrc} (hd : d'.Blurs d) :
    (d'.found E').Sublist (d.found E) := by
  have h := Res.against_blurs (c := .mismatch) (p := d.pos) (.type hd.result)
    (check_mono hE false d.body hd.params (.type hd.result))
  unfold FnSrc.found
  rw [hd.pos, hd.body]
  exact h.diags.append (rowDiags_blurs hd.raises h.sites)

/-- **A binding with a name that none may have is one mistake** (errors.primitive-type-bindings):
its diagnostic is reported once, where it is bound, and its uses, which have the error type, add
none to what the rest of the body would have with another name. -/
theorem clash_once {E : Env} {Γ : Scope} {w : Option ETy} {k : Bool} {p : Nat} {x : Name}
    {e b : Src} {c : Code} (h : E.clash x = some c) :
    ∃ ds, (check E Γ w k (.letIn p x none e b)).diags =
        (check E Γ none k e).diags ++ [⟨p, c, ""⟩] ++ ds ∧
      ds.Sublist (check E ((x, (check E Γ none k e).type) :: Γ) w k b).diags :=
  ⟨(check E ((x, .err) :: Γ) w k b).diags, by simp [check, Env.binding, h, Res.against],
    (check_mono (.refl E) k b (.cons (.err _) (.refl _)) (.refl _)).diags⟩

end Stilt.Recovery
