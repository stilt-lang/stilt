import Stilt.Staging.FillFree
import Stilt.Strengthen
import Stilt.Weakening

/-!
# An expansion is typed as its template and its fragments are

`fill_typed`: a template typed with each hole a variable of some type gives an expansion of the
same type, when each fragment has the type of its hole where the use is. The template is typed
once, where the names that it binds are its own, and each fragment once, in the scope of the
use, so neither can change what the other's names mean (macros.hygiene, macros.quote-hygiene).

A fragment is asked to have its type in any row and in a closure, since a template may put it
under a `try`, in a loop or in a closure literal. For a fragment that raises or assigns, the
expansion is typed as the code it is, as macros.expansion has it: the checker types the whole
expansion, and accepts no expansion for its template's sake.
-/

namespace Stilt.Staging

variable {D : Decls} {s : RowScope} {ρ : Fragments}

/-- A template's scope `Γt` and the scope `Γ` of its expansion: they give each name but the
holes the same binding, and each fragment has the type of its hole in `Γ`, in any row, in a
closure too. -/
structure Scoped (D : Decls) (s : RowScope) (ρ : Fragments) (Γt Γ : Ctx) : Prop where
  names : ∀ z, ρ.lookup z = none → Γt.lookup z = Γ.lookup z
  holes : ∀ z e b, ρ.lookup z = some e → Γt.lookup z = some b →
    (∀ fx, HasType D s Γ fx e b.type) ∧ ∀ fx, HasType D s Γ.freeze fx e b.type

namespace Scoped

theorem bind {Γt Γ : Ctx} {y : Name} (h : Scoped D s ρ Γt Γ) (hy : own ρ y = true) (b : Binding) :
    Scoped D s ρ (Γt.bind y b) (Γ.bind y b) where
  names := Ctx.agree_bind b (P := fun z => ρ.lookup z = none) fun z _ hz => h.names z hz
  holes z e c hz hc := by
    obtain ⟨hne, hf⟩ := own_spec hy hz
    rw [Ctx.lookup_bind_ne _ _ hne] at hc
    obtain ⟨h₁, h₂⟩ := h.holes z e c hz hc
    have fresh : ∀ {Γ : Ctx} {b : Binding}, Ctx.AgreeOn (e.free ·) Γ (Γ.bind y b) := fun w hw => by
      rw [Ctx.lookup_bind_ne]
      rintro rfl
      have hw : e.free w = true := hw
      rw [hf] at hw; cases hw
    exact ⟨fun fx => (h₁ fx).strengthen fresh, fun fx => (h₂ fx).strengthen fresh⟩

theorem freeze {Γt Γ : Ctx} (h : Scoped D s ρ Γt Γ) : Scoped D s ρ Γt.freeze Γ.freeze where
  names := Ctx.agree_freeze (P := fun z => ρ.lookup z = none) h.names
  holes z e c hz hc := by
    rw [Ctx.lookup_freeze] at hc
    cases hl : Γt.lookup z with
    | none => rw [hl] at hc; cases hc
    | some b =>
      rw [hl] at hc
      injection hc with hc
      subst hc
      have hff : Γ.freeze.freeze = Γ.freeze := by simp [Ctx.freeze]
      obtain ⟨_, h₂⟩ := h.holes z e b hz hl
      exact ⟨h₂, by rw [hff]; exact h₂⟩

theorem params : ∀ {ps : List Param} {Γt Γ : Ctx}, Scoped D s ρ Γt Γ →
    ps.all (fun p => own ρ p.name) = true → Scoped D s ρ (Γt.params ps) (Γ.params ps)
  | [], _, _, h, _ => h
  | _ :: ps, _, _, h, hp => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    exact params (ps := ps) (h.bind hp.1 _) hp.2

theorem bindAll : ∀ {xs : List Name} {τs : List Ty} {Γt Γ : Ctx}, Scoped D s ρ Γt Γ →
    xs.all (own ρ) = true → Scoped D s ρ (Γt.bindAll xs τs) (Γ.bindAll xs τs)
  | [], _, _, _, h, _ => h
  | _ :: _, [], _, _, h, _ => h
  | _ :: xs, _ :: τs, _, _, h, hp => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    exact bindAll (xs := xs) (τs := τs) (h.bind hp.1 _) hp.2

/-- The scopes agree on code without a hole. -/
theorem whole {Γt Γ : Ctx} {P : Name → Bool} (h : Scoped D s ρ Γt Γ)
    (hP : (ρ.all fun p => !P p.1) = true) : Ctx.AgreeOn P Γt Γ := fun z hz => by
  refine h.names z ?_
  cases hl : ρ.lookup z with
  | none => rfl
  | some e =>
    have : P z = false := by simpa using List.all_eq_true.1 hP (z, e) (mem_of_lookup hl)
    rw [this] at hz; cases hz

end Scoped

theorem fillFields_names : ∀ fs : List (Name × Expr), (fillFields ρ fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | _ :: fs => by simp [fillFields, fillFields_names fs]

theorem fillAll_length : ∀ es : List Expr, (fillAll ρ es).length = es.length
  | [] => rfl
  | _ :: es => by simp [fillAll, fillAll_length es]

theorem fillArms_rows : ∀ arms : List Stilt.Arm, armRows (fillArms ρ arms) = armRows arms
  | [] => rfl
  | ⟨_, _, g, _⟩ :: arms => by
    have ih := fillArms_rows arms
    cases g <;> simp_all [armRows, fillArms, fillGuard, List.filter_cons, Arm.counts] <;> split <;> simp_all

local macro "hy" h:ident : tactic =>
  `(tactic| simp only [hygienic, allHygienic, fieldsHygienic, argsHygienic, pathHygienic,
    armsHygienic, guardHygienic, Bool.and_eq_true, Option.isNone_iff_eq_none] at $h:ident)

mutual

/-- **An expansion has the type of its template**, each fragment one form in the place of its hole,
whose type it has (macros.expansion, macros.splices). -/
theorem fill_typed : ∀ {Γt fx t τ}, HasType D s Γt fx t τ → hygienic ρ t = true → ∀ {Γ},
    Scoped D s ρ Γt Γ → HasType D s Γ fx (fill ρ t) τ
  | _, fx, _, _, .var (x := x) hl, _, Γ, hs => by
    simp only [fill]
    cases hx : ρ.lookup x with
    | none => exact .var (by rw [← hs.names x hx]; exact hl)
    | some e => exact (hs.holes x e _ hx hl).1 fx
  | _, _, _, _, .int hk, _, _, _ => .int hk
  | _, _, _, _, .bool, _, _, _ => .bool
  | _, _, _, _, .unit, _, _, _ => .unit
  | _, _, _, _, .record hr hl hw hp hfs, h, _, hs =>
    .record hr hl hw (by rw [fillFields_names]; exact hp) (fillFields_fit hfs h hs)
  | _, _, _, _, .variant ht hl hw hc hes, h, _, hs => .variant ht hl hw hc (fillAll_fit hes h hs)
  | _, _, _, _, .list hwf hes, h, _, hs => .list hwf (by rw [fillAll_length]; exact fillAll_fit hes h hs)
  | _, _, _, _, .op ho hes hk hb hio, h, _, hs => .op ho (fillAll_fit hes h hs) hk hb hio
  | _, _, _, _, .view ho hes, h, _, hs => .view ho (fillAll_fit hes h hs)
  | _, _, _, _, .field he hr hl hf, h, _, hs => .field (fill_typed he h hs) hr hl hf
  | _, _, _, _, .elem he hf, h, _, hs => .elem (fill_typed he h hs) hf
  | _, _, _, _, .boundField hp he hf, h, _, hs => .boundField hp (fill_typed he h hs) hf
  | _, _, _, _, .index he hi hfit, h, _, hs => by
    hy h; exact .index (fill_typed he h.1 hs) (fill_typed hi h.2 hs) hfit
  | _, _, _, _, .fnRef hf hl hi hr hwf hp ht, _, _, _ => .fnRef hf hl hi hr hwf hp ht
  | _, _, _, _, .method ht hm hc hwf hl hf, _, _, _ => .method ht hm hc hwf hl hf
  | _, _, _, _, .closure hnd hpt hwf hb hfit, h, _, hs => by
    hy h; exact .closure hnd hpt hwf (fill_typed hb h.2 (hs.freeze.params h.1)) hfit
  | _, _, _, _, .call hf has hcall, h, _, hs => by
    hy h; exact .call (fill_typed hf h.1 hs) (fillArgs_fit has h.2 hs) hcall
  | _, _, _, _, .letIn hwf he hfit hb, h, _, hs => by
    hy h; exact .letIn hwf (fill_typed he h.1.2 hs) hfit (fill_typed hb h.2 (hs.bind h.1.1 _))
  | _, _, _, _, .varIn hwf he hfit hb, h, _, hs => by
    hy h; exact .varIn hwf (fill_typed he h.1.2 hs) hfit (fill_typed hb h.2 (hs.bind h.1.1 _))
  | _, _, _, _, .held hnd hwf hes hb hvar, h, _, hs =>
    HasType.strengthen (.held hnd hwf hes hb hvar) (hs.whole h)
  | _, _, _, _, .letElse hr hx hm, h, _, hs => HasType.strengthen (.letElse hr hx hm) (hs.whole h)
  | _, _, _, _, .orElse ho h₁ h₂ hf hm, h, _, hs =>
    HasType.strengthen (.orElse ho h₁ h₂ hf hm) (hs.whole h)
  | _, _, _, _, .form hk hm, h, _, hs => HasType.strengthen (.form hk hm) (hs.whole h)
  | _, _, _, _, .shaped hk hm, h, _, hs => HasType.strengthen (.shaped hk hm) (hs.whole h)
  | _, _, _, _, .task hk hm, h, _, hs => HasType.strengthen (.task hk hm) (hs.whole h)
  | _, _, _, _, .assign (p := ⟨_, _⟩) hp he hfit, h, _, hs => by
    hy h; exact .assign (fillPlace_fit hp h.1.1 h.1.2 hs) (fill_typed he h.2 hs) hfit
  | _, _, _, _, .seq ha hfit hb, h, _, hs => by
    hy h; exact .seq (fill_typed ha h.1 hs) hfit (fill_typed hb h.2 hs)
  | _, _, _, _, .if hwf hc hfc ha hfa hb hfb, h, _, hs => by
    hy h
    exact .if hwf (fill_typed hc h.1.1 hs) hfc (fill_typed ha h.1.2 hs) hfa (fill_typed hb h.2 hs) hfb
  | _, _, _, _, .match hwf he ht harms, h, _, hs => by
    hy h
    exact .match hwf (fill_typed he h.1 hs) (by rw [fillArms_rows]; exact ht) (fillArms_fit harms h.2 hs)
  | _, _, _, _, .for hwf he hb hfit, h, _, hs => by
    hy h; exact .for hwf (fill_typed he h.1.2 hs) (fill_typed hb h.2 (hs.bind h.1.1 _)) hfit
  | _, _, _, _, .raise hE he hfit, h, _, hs => .raise hE (fill_typed he h hs) hfit
  | _, _, _, _, .try he, h, _, hs => .try (fill_typed he h hs)
  | _, _, _, _, .tryCatch hwfE hwf he hfe hh hfh, h, _, hs => by
    hy h
    exact .tryCatch hwfE hwf (fill_typed he h.1.2 hs) hfe (fill_typed hh h.2 (hs.bind h.1.1 _)) hfh
  | _, _, _, _, .while hc hfc hb hfb, h, _, hs => by
    hy h; exact .while (fill_typed hc h.1 hs) hfc (fill_typed hb h.2 hs) hfb
  | _, _, _, _, .loopBreaks hb hfb, h, _, hs => .loopBreaks (fill_typed hb h hs) hfb
  | _, _, _, _, .loopForever hb hfb, h, _, hs => .loopForever (fill_typed hb h hs) hfb
  | _, _, _, _, .break hb, _, _, _ => .break hb
  | _, _, _, _, .continue hc, _, _, _ => .continue hc
  | _, _, _, _, .return he hfit, h, _, hs => .return (fill_typed he h hs) hfit
  | _, _, _, _, .perform hne hop hA hB hr hm he hfit, h, _, hs =>
    .perform hne hop hA hB hr hm (fill_typed he h hs) hfit
  | _, _, _, _, .resume hr hB hR he hfit, h, _, hs => .resume hr hB hR (fill_typed he h hs) hfit
  | _, _, _, _, .withH hne heff hh hr hfs hb hops, h, _, hs => by
    hy h; exact .withH hne heff (fill_typed hh h.1 hs) hr hfs (fill_typed hb h.2 hs) hops
  | _, _, _, _, .withControl hne heff hh hr hfs hb hfit hg hops, h, _, hs => by
    hy h; exact .withControl hne heff (fill_typed hh h.1 hs) hr hfs (fill_typed hb h.2 hs) hfit hg hops

theorem fillAll_fit : ∀ {Γt fx es τs}, ExprsFit D s Γt fx es τs → allHygienic ρ es = true → ∀ {Γ},
    Scoped D s ρ Γt Γ → ExprsFit D s Γ fx (fillAll ρ es) τs
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .cons he hfit hes, h, _, hs => by
    hy h; exact .cons (fill_typed he h.1 hs) hfit (fillAll_fit hes h.2 hs)

theorem fillFields_fit : ∀ {Γt fx fs declared}, FieldsFit D s Γt fx fs declared →
    fieldsHygienic ρ fs = true → ∀ {Γ}, Scoped D s ρ Γt Γ →
    FieldsFit D s Γ fx (fillFields ρ fs) declared
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .cons hl he hfit hfs, h, _, hs => by
    hy h; exact .cons hl (fill_typed he h.1 hs) hfit (fillFields_fit hfs h.2 hs)

theorem fillArgs_fit : ∀ {Γt fx args ps}, ArgsFit D s Γt fx args ps → argsHygienic ρ args = true →
    ∀ {Γ}, Scoped D s ρ Γt Γ → ArgsFit D s Γ fx (fillArgs ρ args) ps
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .value hm he hfit has, h, _, hs => by
    hy h; exact .value hm (fill_typed he h.1 hs) hfit (fillArgs_fit has h.2 hs)
  | _, _, _, _, .inout (p := ⟨_, _⟩) hp has, h, _, hs => by
    hy h; exact .inout (fillPlace_fit hp h.1.1 h.1.2 hs) (fillArgs_fit has h.2 hs)

theorem fillPlace_fit : ∀ {Γt fx p τ}, PlaceFits D s Γt fx p τ → ρ.lookup p.root = none →
    pathHygienic ρ p.path = true → ∀ {Γ}, Scoped D s ρ Γt Γ →
    PlaceFits D s Γ fx ⟨p.root, fillPath ρ p.path⟩ τ
  | _, _, _, _, .mk hl hp, hx, h, _, hs => .mk (by rw [← hs.names _ hx]; exact hl) (fillPath_fit hp h hs)

theorem fillPath_fit : ∀ {Γt fx σ path τ}, PathFits D s Γt fx σ path τ → pathHygienic ρ path = true →
    ∀ {Γ}, Scoped D s ρ Γt Γ → PathFits D s Γ fx σ (fillPath ρ path) τ
  | _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, .field hr hl hf hp, h, _, hs => .field hr hl hf (fillPath_fit hp h hs)
  | _, _, _, _, _, .elem hf hp, h, _, hs => .elem hf (fillPath_fit hp h hs)
  | _, _, _, _, _, .boundField hq hf hp, h, _, hs => .boundField hq hf (fillPath_fit hp h hs)
  | _, _, _, _, _, .index hi hfit hp, h, _, hs => by
    hy h; exact .index (fill_typed hi h.1 hs) hfit (fillPath_fit hp h.2 hs)

theorem fillArms_fit : ∀ {Γt fx arms σ τ}, ArmsFit D s Γt fx arms σ τ → armsHygienic ρ arms = true →
    ∀ {Γ}, Scoped D s ρ Γt Γ → ArmsFit D s Γ fx (fillArms ρ arms) σ τ
  | _, _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, _, .cons (arm := ⟨_, _, _, _⟩) hc hb hnd hg hbody hfit harms, h, _, hs => by
    hy h
    exact .cons hc hb hnd (fillGuard_fit hg h.1.1.2 (hs.bindAll h.1.1.1))
      (fill_typed hbody h.1.2 (hs.bindAll h.1.1.1)) hfit (fillArms_fit harms h.2 hs)

theorem fillGuard_fit : ∀ {Γt fx g}, GuardFits D s Γt fx g → guardHygienic ρ g = true → ∀ {Γ},
    Scoped D s ρ Γt Γ → GuardFits D s Γ fx (fillGuard ρ g)
  | _, _, _, .none, _, _, _ => .none
  | _, _, _, .some hg hfit, h, _, hs => .some (fill_typed hg h hs) hfit

end

/-- **The expansion of a template is typed where the use is.** The template is typed on its own,
in a scope that has its holes and nothing else, so no name of the use can change what it means;
and each fragment in the scope of the use, so no name of the template can change what that means
(macros.hygiene, macros.quote-hygiene). -/
theorem expansion_typed {Γh Γ : Ctx} {fx : Effects} {t : Expr} {τ : Ty} (ht : HasType D s Γh fx t τ)
    (hh : hygienic ρ t = true) (holes : ∀ z, (ρ.lookup z).isSome = (Γh.lookup z).isSome)
    (frags : ∀ z e b, ρ.lookup z = some e → Γh.lookup z = some b →
      (∀ fx, HasType D s Γ fx e b.type) ∧ ∀ fx, HasType D s Γ.freeze fx e b.type) :
    HasType D s Γ fx (fill ρ t) τ := by
  have app : ∀ z, (Γh ++ Γ : Ctx).lookup z = (Γh.lookup z).or (Γ.lookup z) := fun z => by
    simp only [Ctx.lookup, List.lookup_append]
  refine fill_typed (ht.weaken Γ) hh ⟨fun z hz => ?_, fun z e b hz hb => ?_⟩
  · have := holes z
    rw [hz] at this
    rw [app]
    cases hl : Γh.lookup z with
    | none => rfl
    | some _ => rw [hl] at this; cases this
  · have := holes z
    rw [hz] at this
    rw [app] at hb
    cases hl : Γh.lookup z with
    | none => rw [hl] at this; cases this
    | some c =>
      rw [hl] at hb
      injection hb with hb
      exact hb ▸ frags z e c hz hl

end Stilt.Staging
