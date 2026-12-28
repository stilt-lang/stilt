import Stilt.Projections.Exits
import Stilt.Typing

/-!
# A turn of a loop outside it

The body of a loop is typed where `break` and `continue` may stand. When it has none of its own
(`Expr.exits`), it has the same type anywhere else in its function (`HasType.outOfLoop`), so a
`comptime for` may be written out as one block for each turn and stay well typed.
-/

namespace Stilt.Staging

/-- The same place, but for whether a `break` or a `continue` may stand there. -/
def Effects.jumping (fx : Effects) (b c : Bool) : Effects := { fx with breaks := b, continues := c }

theorem CallAllowed.jumping {s : RowScope} {fx : Effects} {σ : Row} (h : CallAllowed s fx σ) (b c : Bool) :
    CallAllowed s (Effects.jumping fx b c) σ := ⟨h.within, h.marked, h.paired, h.resume⟩

theorem HandlerFits.jumping {s : RowScope} {fx : Effects} {eff : EffectDecl}
    {fields : List (Name × Ty)} {control : Option Ty} (h : HandlerFits s fx eff fields control)
    (b c : Bool) : HandlerFits s (Effects.jumping fx b c) eff fields control := fun o A B r ho =>
  let ⟨ρ, h₁, h₂, h₃, h₄⟩ := h o A B r ho
  ⟨ρ, h₁, h₂, h₃, CallAllowed.jumping h₄ b c⟩

section

variable {D : Decls} {s : RowScope} {r : Bool} (b c : Bool)

local macro "ex" h:ident : tactic =>
  `(tactic| simp only [Expr.exits, exprsExit, fieldsExit, argsExit, pathExits, armsExit, guardExits,
    Bool.and_eq_true] at $h:ident)

mutual

/-- Code without a `break` or a `continue` of an enclosing loop has the same type out of it. -/
theorem HasType.outOfLoop : ∀ {Γ fx e τ}, HasType D s Γ fx e τ → e.exits false r = true →
    HasType D s Γ (Effects.jumping fx b c) e τ
  | _, _, _, _, .var hl, _ => .var hl
  | _, _, _, _, .int hk, _ => .int hk
  | _, _, _, _, .bool, _ => .bool
  | _, _, _, _, .unit, _ => .unit
  | _, _, _, _, .record hr hl hw hp hfs, h => .record hr hl hw hp (FieldsFit.outOfLoop hfs h)
  | _, _, _, _, .variant ht hl hw hc hes, h => .variant ht hl hw hc (ExprsFit.outOfLoop hes h)
  | _, _, _, _, .list hwf hes, h => .list hwf (ExprsFit.outOfLoop hes h)
  | _, _, _, _, .op ho hes hk hb hio, h => .op ho (ExprsFit.outOfLoop hes h) hk hb hio
  | _, _, _, _, .view ho hes, h => .view ho (ExprsFit.outOfLoop hes h)
  | _, _, _, _, .field he hr hl hf, h => .field (HasType.outOfLoop he h) hr hl hf
  | _, _, _, _, .elem he hf, h => .elem (HasType.outOfLoop he h) hf
  | _, _, _, _, .boundField hp he hf, h => .boundField hp (HasType.outOfLoop he h) hf
  | _, _, _, _, .index he hi hfit, h => by
    ex h; exact .index (HasType.outOfLoop he h.1) (HasType.outOfLoop hi h.2) hfit
  | _, _, _, _, .fnRef hf hl hi hr hwf hp ht, _ => .fnRef hf hl hi hr hwf hp ht
  | _, _, _, _, .method ht hm hc hwf hl hf, _ => .method ht hm hc hwf hl hf
  | _, _, _, _, .closure hnd hpt hwf hb hfit, _ => .closure hnd hpt hwf hb hfit
  | _, _, _, _, .call hf has hcall, h => by
    ex h
    exact .call (HasType.outOfLoop hf h.1) (ArgsFit.outOfLoop has h.2) (CallAllowed.jumping hcall b c)
  | _, _, _, _, .letIn hwf he hfit hb, h => by
    ex h; exact .letIn hwf (HasType.outOfLoop he h.1) hfit (HasType.outOfLoop hb h.2)
  | _, _, _, _, .varIn hwf he hfit hb, h => by
    ex h; exact .varIn hwf (HasType.outOfLoop he h.1) hfit (HasType.outOfLoop hb h.2)
  | _, _, _, _, .held hnd hwf hes hb hvar, h => by
    ex h; exact .held hnd hwf (ExprsFit.outOfLoop hes h.1) (HasType.outOfLoop hb h.2) hvar
  | _, _, _, _, .letElse hr hx hm, h => by
    have hm' := HasType.outOfLoop hm h
    ex h
    exact .letElse hr (HasType.outOfLoop hx h.2.2.1.2) hm'
  | _, _, _, _, .orElse ho h₁ h₂ hf hm, h => by
    have hm' := HasType.outOfLoop hm h
    ex h
    exact .orElse ho (HasType.outOfLoop h₁ h.1) (HasType.outOfLoop h₂ h.2.2.1.2) hf hm'
  | _, _, _, _, .form hk hm, h => .form hk (HasType.outOfLoop hm h)
  | _, _, _, _, .shaped hk hm, h => .shaped hk (HasType.outOfLoop hm h)
  | _, _, _, _, .task hk hm, h => .task hk (HasType.outOfLoop hm h)
  | _, _, _, _, .assign (p := ⟨_, _⟩) hp he hfit, h => by
    ex h; exact .assign (PlaceFits.outOfLoop hp h.1) (HasType.outOfLoop he h.2) hfit
  | _, _, _, _, .seq ha hfit hb, h => by
    ex h; exact .seq (HasType.outOfLoop ha h.1) hfit (HasType.outOfLoop hb h.2)
  | _, _, _, _, .if hwf hc hfc ha hfa hb hfb, h => by
    ex h
    exact .if hwf (HasType.outOfLoop hc h.1.1) hfc (HasType.outOfLoop ha h.1.2) hfa
      (HasType.outOfLoop hb h.2) hfb
  | _, _, _, _, .match hwf he ht harms, h => by
    ex h; exact .match hwf (HasType.outOfLoop he h.1) ht (ArmsFit.outOfLoop harms h.2)
  | _, _, _, _, .for hwf he hb hfit, h => by
    ex h; exact .for hwf (HasType.outOfLoop he h.1) hb hfit
  | _, _, _, _, .raise hE he hfit, h => .raise hE (HasType.outOfLoop he h) hfit
  | _, _, _, _, .try he, h => .try (HasType.outOfLoop he h)
  | _, _, _, _, .tryCatch hwfE hwf he hfe hh hfh, h => by
    ex h
    exact .tryCatch hwfE hwf (HasType.outOfLoop he h.1) hfe (HasType.outOfLoop hh h.2) hfh
  | _, _, _, _, .while hc hfc hb hfb, h => by
    ex h; exact .while (HasType.outOfLoop hc h.1) hfc hb hfb
  | _, _, _, _, .loopBreaks hb hfb, _ => .loopBreaks hb hfb
  | _, _, _, _, .loopForever hb hfb, _ => .loopForever hb hfb
  | _, _, _, _, .break _, h => Bool.noConfusion h
  | _, _, _, _, .continue _, h => Bool.noConfusion h
  | _, _, _, _, .return he hfit, h => by ex h; exact .return (HasType.outOfLoop he h.2) hfit
  | _, _, _, _, .perform hne hop hA hB hr hm he hfit, h =>
    .perform hne hop hA hB hr (CallAllowed.jumping hm b c) (HasType.outOfLoop he h) hfit
  | _, _, _, _, .resume hr hB hR he hfit, h => .resume hr hB hR (HasType.outOfLoop he h) hfit
  | _, _, _, _, .withH hne heff hh hr hfs hb hops, h => by
    ex h
    exact .withH hne heff (HasType.outOfLoop hh h.1) hr (HandlerFits.jumping hfs b c)
      (HasType.outOfLoop hb h.2) hops
  | _, _, _, _, .withControl hne heff hh hr hfs hb hfit hg hops, h => by
    ex h
    exact .withControl hne heff (HasType.outOfLoop hh h.1) hr (HandlerFits.jumping hfs b c)
      (HasType.outOfLoop hb h.2) hfit hg hops

theorem ExprsFit.outOfLoop : ∀ {Γ fx es τs}, ExprsFit D s Γ fx es τs → exprsExit false r es = true →
    ExprsFit D s Γ (Effects.jumping fx b c) es τs
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons he hfit hes, h => by
    ex h; exact .cons (HasType.outOfLoop he h.1) hfit (ExprsFit.outOfLoop hes h.2)

theorem FieldsFit.outOfLoop : ∀ {Γ fx fields declared}, FieldsFit D s Γ fx fields declared →
    fieldsExit false r fields = true → FieldsFit D s Γ (Effects.jumping fx b c) fields declared
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons hl he hfit hfs, h => by
    ex h; exact .cons hl (HasType.outOfLoop he h.1) hfit (FieldsFit.outOfLoop hfs h.2)

theorem ArgsFit.outOfLoop : ∀ {Γ fx args ps}, ArgsFit D s Γ fx args ps → argsExit false r args = true →
    ArgsFit D s Γ (Effects.jumping fx b c) args ps
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .value hm he hfit has, h => by
    ex h; exact .value hm (HasType.outOfLoop he h.1) hfit (ArgsFit.outOfLoop has h.2)
  | _, _, _, _, .inout (p := ⟨_, _⟩) hp has, h => by
    ex h; exact .inout (PlaceFits.outOfLoop hp h.1) (ArgsFit.outOfLoop has h.2)

theorem PlaceFits.outOfLoop : ∀ {Γ fx p τ}, PlaceFits D s Γ fx p τ →
    pathExits false r p.path = true → PlaceFits D s Γ (Effects.jumping fx b c) p τ
  | _, _, _, _, .mk hl hp, h => .mk hl (PathFits.outOfLoop hp h)

theorem PathFits.outOfLoop : ∀ {Γ fx σ path τ}, PathFits D s Γ fx σ path τ →
    pathExits false r path = true → PathFits D s Γ (Effects.jumping fx b c) σ path τ
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .field hr hl hf hp, h => .field hr hl hf (PathFits.outOfLoop hp h)
  | _, _, _, _, _, .elem hf hp, h => .elem hf (PathFits.outOfLoop hp h)
  | _, _, _, _, _, .boundField hq hf hp, h => .boundField hq hf (PathFits.outOfLoop hp h)
  | _, _, _, _, _, .index hi hfit hp, h => by
    ex h; exact .index (HasType.outOfLoop hi h.1) hfit (PathFits.outOfLoop hp h.2)

theorem ArmsFit.outOfLoop : ∀ {Γ fx arms σ τ}, ArmsFit D s Γ fx arms σ τ →
    armsExit false r arms = true → ArmsFit D s Γ (Effects.jumping fx b c) arms σ τ
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons (arm := ⟨_, _, _, _⟩) hc hb hnd hg hbody hfit harms, h => by
    ex h
    exact .cons hc hb hnd (GuardFits.outOfLoop hg h.1.1) (HasType.outOfLoop hbody h.1.2) hfit
      (ArmsFit.outOfLoop harms h.2)

theorem GuardFits.outOfLoop : ∀ {Γ fx g}, GuardFits D s Γ fx g → guardExits false r g = true →
    GuardFits D s Γ (Effects.jumping fx b c) g
  | _, _, _, .none, _ => .none
  | _, _, _, .some hg hfit, h => .some (HasType.outOfLoop hg h) hfit

end

/-- The body of a loop, typed as code of the block that holds the loop. -/
theorem HasType.ofLoop {Γ : Ctx} {fx : Effects} {e : Expr} {τ : Ty}
    (h : HasType D s Γ fx.inLoop e τ) (he : e.exits false r = true) : HasType D s Γ fx e τ :=
  HasType.outOfLoop (fx := fx.inLoop) fx.breaks fx.continues h he

end

end Stilt.Staging
