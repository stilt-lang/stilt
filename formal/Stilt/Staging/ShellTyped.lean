import Stilt.Staging.Shell
import Stilt.WellTyped

/-!
# A program typed at declarations that differ only in bodies

`HasType.shell` types an expression at any declarations with the same `Shell`, and `Decls.WellFormed.shell`
says that they are well formed when the first are. So a program whose bodies are replaced by bodies of
the same types is typed at its own declarations.
-/

namespace Stilt

open Staging (Shell KeepsStd)

section

variable {D D' : Decls} {s : RowScope}

mutual

/-- **An expression has its type at any declarations that differ only in bodies.** -/
theorem HasType.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx e τ}, HasType D s Γ fx e τ → HasType D' s Γ fx e τ
  | _, _, _, _, .var h => .var h
  | _, _, _, _, .int h => .int h
  | _, _, _, _, .bool => .bool
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .record hr hl hw hperm hfs => .record ((h.record? _).trans hr) hl hw hperm (FieldsFit.shell h hs hfs)
  | _, _, _, _, .variant ht hl hw hc hes => .variant ((h.variant? _).trans ht) hl hw hc (ExprsFit.shell h hs hes)
  | _, _, _, _, .list hwf hes => .list hwf (ExprsFit.shell h hs hes)
  | _, _, _, _, .op ho hes hk hb hio => .op ho (ExprsFit.shell h hs hes) (h.keysIn hk) (h.boundsIn hb) hio
  | _, _, _, _, .view ho hes => .view ho (ExprsFit.shell h hs hes)
  | _, _, _, _, .field he hr hl hf => .field (HasType.shell h hs he) ((h.record? _).trans hr) hl hf
  | _, _, _, _, .elem he hf => .elem (HasType.shell h hs he) hf
  | _, _, _, _, .boundField hp he hf => .boundField hp (HasType.shell h hs he) hf
  | _, _, _, _, .index he hi hfit => .index (HasType.shell h hs he) (HasType.shell h hs hi) hfit
  | _, _, _, _, .fnRef (d := d) hf hlen hinst hres hwf hpass htys =>
    let ⟨b, hf'⟩ := h.fn? hf
    HasType.fnRef (d := { d with body := b }) hf' hlen hinst hres hwf hpass (h.typeArgsFit htys)
  | _, _, _, _, .method ht hm hc hwf hl hf => .method ((h.trait? _).trans ht) hm hc hwf hl (h.methodAt hf)
  | _, _, _, _, .closure hnd hpt hwf hb hfit =>
    .closure hnd hpt hwf (HasType.shell h hs hb) hfit
  | _, _, _, _, .call hf has hcall =>
    .call (HasType.shell h hs hf) (ArgsFit.shell h hs has) hcall
  | _, _, _, _, .letIn hwf he hfit hb =>
    .letIn hwf (HasType.shell h hs he) hfit (HasType.shell h hs hb)
  | _, _, _, _, .varIn hwf he hfit hb =>
    .varIn hwf (HasType.shell h hs he) hfit (HasType.shell h hs hb)
  | _, _, _, _, .held hnd hwf hes hb hv =>
    .held hnd hwf (ExprsFit.shell h hs hes) (HasType.shell h hs hb) hv
  | _, _, _, _, .letElse hr hx hm => .letElse (fun hr' => hr (h.symm.irrefutable hr')) (HasType.shell h hs hx) (HasType.shell h hs hm)
  | _, _, _, _, .orElse ho h₁ h₂ hf hm =>
    .orElse (h.isOption ho) (HasType.shell h hs h₁) (HasType.shell h hs h₂) hf (HasType.shell h hs hm)
  | _, _, _, _, .form hk hm => .form hk (HasType.shell h hs hm)
  | _, _, _, _, .shaped hk hm => .shaped hk (HasType.shell h hs hm)
  | _, _, _, _, .task hk hm => .task (h.taskForm hs hk) (HasType.shell h hs hm)
  | _, _, _, _, .assign hp he hfit => .assign (PlaceFits.shell h hs hp) (HasType.shell h hs he) hfit
  | _, _, _, _, .seq ha hfit hb => .seq (HasType.shell h hs ha) hfit (HasType.shell h hs hb)
  | _, _, _, _, .if hwf hc hfc ha hfa hb hfb =>
    .if hwf (HasType.shell h hs hc) hfc (HasType.shell h hs ha) hfa
      (HasType.shell h hs hb) hfb
  | _, _, _, _, .match hwf he ht harms =>
    .match hwf (HasType.shell h hs he) (h.exhaustive ht) (ArmsFit.shell h hs harms)
  | _, _, _, _, .for hwf he hb hfit =>
    .for hwf (HasType.shell h hs he) (HasType.shell h hs hb) hfit
  | _, _, _, _, .raise hE he hfit => .raise hE (HasType.shell h hs he) hfit
  | _, _, _, _, .try he => .try (HasType.shell h hs he)
  | _, _, _, _, .tryCatch hwfE hwf he hfe hh hfh =>
    .tryCatch hwfE hwf (HasType.shell h hs he) hfe
      (HasType.shell h hs hh) hfh
  | _, _, _, _, .while hc hfc hb hfb => .while (HasType.shell h hs hc) hfc (HasType.shell h hs hb) hfb
  | _, _, _, _, .loopBreaks hb hfb => .loopBreaks (HasType.shell h hs hb) hfb
  | _, _, _, _, .loopForever hb hfb => .loopForever (HasType.shell h hs hb) hfb
  | _, _, _, _, .break h => .break h
  | _, _, _, _, .continue h => .continue h
  | _, _, _, _, .return he hfit => .return (HasType.shell h hs he) hfit
  | _, _, _, _, .perform hne hop hA hB hr hm he hfit =>
    .perform hne ((h.operation? _).trans hop) hA hB hr hm (HasType.shell h hs he) hfit
  | _, _, _, _, .resume hr hB hR he hfit => .resume hr hB hR (HasType.shell h hs he) hfit
  | _, _, _, _, .withH hne heff hh hr hfs hb hops =>
    .withH hne ((h.effect? _).trans heff) (HasType.shell h hs hh) ((h.record? _).trans hr) hfs (HasType.shell h hs hb) hops
  | _, _, _, _, .withControl hne heff hh hr hfs hb hfit hg hops =>
    .withControl hne ((h.effect? _).trans heff) (HasType.shell h hs hh) ((h.record? _).trans hr) hfs (HasType.shell h hs hb) hfit hg hops

theorem ExprsFit.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx es τs}, ExprsFit D s Γ fx es τs → ExprsFit D' s Γ fx es τs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons he hfit hes => .cons (HasType.shell h hs he) hfit (ExprsFit.shell h hs hes)

theorem FieldsFit.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx fields declared}, FieldsFit D s Γ fx fields declared →
      FieldsFit D' s Γ fx fields declared
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hl he hfit hfs =>
    .cons hl (HasType.shell h hs he) hfit (FieldsFit.shell h hs hfs)

theorem ArgsFit.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx args ps}, ArgsFit D s Γ fx args ps → ArgsFit D' s Γ fx args ps
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .value hm he hfit has =>
    .value hm (HasType.shell h hs he) hfit (ArgsFit.shell h hs has)
  | _, _, _, _, .inout hp has => .inout (PlaceFits.shell h hs hp) (ArgsFit.shell h hs has)

theorem PlaceFits.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx p τ}, PlaceFits D s Γ fx p τ → PlaceFits D' s Γ fx p τ
  | _, _, _, _, .mk hl hp => .mk hl (PathFits.shell h hs hp)

theorem PathFits.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx σ path τ}, PathFits D s Γ fx σ path τ → PathFits D' s Γ fx σ path τ
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .field hr hl hf hp => .field ((h.record? _).trans hr) hl hf (PathFits.shell h hs hp)
  | _, _, _, _, _, .elem hf hp => .elem hf (PathFits.shell h hs hp)
  | _, _, _, _, _, .boundField hq hf hp => .boundField hq hf (PathFits.shell h hs hp)
  | _, _, _, _, _, .index hi hfit hp => .index (HasType.shell h hs hi) hfit (PathFits.shell h hs hp)

theorem ArmsFit.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx arms σ τ}, ArmsFit D s Γ fx arms σ τ → ArmsFit D' s Γ fx arms σ τ
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons hc hlen hnd hg hb hfit harms =>
    .cons (h.patFits hc) hlen hnd (GuardFits.shell h hs hg) (HasType.shell h hs hb) hfit (ArmsFit.shell h hs harms)

theorem GuardFits.shell (h : Shell D D') (hs : KeepsStd D D') :
    ∀ {Γ fx g}, GuardFits D s Γ fx g → GuardFits D' s Γ fx g
  | _, _, _, .none => .none
  | _, _, _, .some hg hfit => .some (HasType.shell h hs hg) hfit

end

end

end Stilt
