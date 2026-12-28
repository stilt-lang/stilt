import Stilt.ValueParams.Theorem
import Stilt.Instances

/-!
# What a typed body uses

Each part of a typed body is typed, so what a body names is what the rule of its expression asks:
a function at arguments that its parameters take and whose bounds they meet, and a trait's method
at a type with that trait. `HasType.gather_all` says it of anything read from a body's expressions,
and `HasType.uses` of the functions that it names (`Expr.written`).
-/

namespace Stilt

variable {D : Decls} {s : RowScope}

section

variable {κ β : Type} (child : κ → Expr → Nat → κ) (visit : κ → Expr → List β) (P : β → Prop)
  (hv : ∀ {k Γ fx e τ}, HasType D s Γ fx e τ → ∀ b ∈ visit k e, P b)
include hv

mutual

/-- **Everything gathered from a typed body is found at a typed expression.** -/
theorem HasType.gather_from : ∀ {Γ fx e τ}, HasType D s Γ fx e τ →
    ∀ k, (∀ b ∈ visit k e, P b) → ∀ b ∈ e.gather child visit k, P b
  | _, _, _, _, .var _, _, here, b, hb | _, _, _, _, .int _, _, here, b, hb | _, _, _, _, .bool, _, here, b, hb
  | _, _, _, _, .unit, _, here, b, hb | _, _, _, _, .fnRef .., _, here, b, hb
  | _, _, _, _, .method .., _, here, b, hb | _, _, _, _, .break _, _, here, b, hb
  | _, _, _, _, .continue _, _, here, b, hb => by
    simp only [Expr.gather, List.append_nil] at hb
    exact here b hb
  | _, _, _, _, .record _ _ _ _ h, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    exact hb.elim (here b) (FieldsFit.gather_all h _ _ b)
  | _, _, _, _, .variant _ _ _ _ h, _, here, b, hb | _, _, _, _, .list _ h, _, here, b, hb
  | _, _, _, _, .op _ h _ _ _, _, here, b, hb | _, _, _, _, .view _ h, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    exact hb.elim (here b) (ExprsFit.gather_all h _ _ b)
  | _, _, _, _, .field h _ _ _, _, here, b, hb | _, _, _, _, .elem h _, _, here, b, hb
  | _, _, _, _, .boundField _ h _, _, here, b, hb | _, _, _, _, .raise _ h _, _, here, b, hb
  | _, _, _, _, .try h, _, here, b, hb | _, _, _, _, .loopBreaks h _, _, here, b, hb
  | _, _, _, _, .loopForever h _, _, here, b, hb | _, _, _, _, .return h _, _, here, b, hb
  | _, _, _, _, .perform _ _ _ _ _ _ h _, _, here, b, hb | _, _, _, _, .resume _ _ _ h _, _, here, b, hb
  | _, _, _, _, .closure _ _ _ h _, _, here, b, hb | _, _, _, _, .letElse _ _ h, _, here, b, hb
  | _, _, _, _, .orElse _ _ _ _ h, _, here, b, hb | _, _, _, _, .form _ h, _, here, b, hb
  | _, _, _, _, .shaped _ h, _, here, b, hb | _, _, _, _, .task _ h, _, here, b, hb => by
    rw [Expr.gather, List.mem_append] at hb
    exact hb.elim (here b) (HasType.gather_from h _ (hv h) b)
  | _, _, _, _, .withH _ _ h₁ _ _ h₂ _, _, here, b, hb
  | _, _, _, _, .withControl _ _ h₁ _ _ h₂ _ _ _, _, here, b, hb
  | _, _, _, _, .index h₁ h₂ _, _, here, b, hb | _, _, _, _, .seq h₁ _ h₂, _, here, b, hb
  | _, _, _, _, .letIn _ h₁ _ h₂, _, here, b, hb | _, _, _, _, .varIn _ h₁ _ h₂, _, here, b, hb
  | _, _, _, _, .for _ h₁ h₂ _, _, here, b, hb | _, _, _, _, .while h₁ _ h₂ _, _, here, b, hb
  | _, _, _, _, .tryCatch _ _ h₁ _ h₂ _, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact here b hb
    · exact HasType.gather_from h₁ _ (hv h₁) b hb
    · exact HasType.gather_from h₂ _ (hv h₂) b hb
  | _, _, _, _, .held _ _ h₁ h₂ _, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact here b hb
    · exact ExprsFit.gather_all h₁ _ _ b hb
    · exact HasType.gather_from h₂ _ (hv h₂) b hb
  | _, _, _, _, .call h₁ h₂ _, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact here b hb
    · exact HasType.gather_from h₁ _ (hv h₁) b hb
    · exact ArgsFit.gather_all h₂ _ _ b hb
  | _, _, .assign ⟨_, _⟩ _, _, .assign (.mk _ h₁) h₂ _, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact here b hb
    · exact PathFits.gather_all h₁ _ b hb
    · exact HasType.gather_from h₂ _ (hv h₂) b hb
  | _, _, _, _, .if _ h₁ _ h₂ _ h₃ _, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | (hb | hb) | hb
    · exact here b hb
    · exact HasType.gather_from h₁ _ (hv h₁) b hb
    · exact HasType.gather_from h₂ _ (hv h₂) b hb
    · exact HasType.gather_from h₃ _ (hv h₃) b hb
  | _, _, _, _, .match _ h₁ _ h₂, _, here, b, hb => by
    simp only [Expr.gather, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact here b hb
    · exact HasType.gather_from h₁ _ (hv h₁) b hb
    · exact ArmsFit.gather_all h₂ _ _ b hb

theorem ExprsFit.gather_all : ∀ {Γ fx es τs}, ExprsFit D s Γ fx es τs →
    ∀ kf n, ∀ b ∈ gatherExprs child visit kf n es, P b
  | _, _, _, _, .nil, _, _, _, hb => nomatch hb
  | _, _, _, _, .cons h _ hs, _, _, b, hb => by
    simp only [gatherExprs, List.mem_append] at hb
    exact hb.elim (HasType.gather_from h _ (hv h) b) (ExprsFit.gather_all hs _ _ b)

theorem FieldsFit.gather_all : ∀ {Γ fx fields declared}, FieldsFit D s Γ fx fields declared →
    ∀ kf n, ∀ b ∈ gatherFields child visit kf n fields, P b
  | _, _, _, _, .nil, _, _, _, hb => nomatch hb
  | _, _, _, _, .cons _ h _ hs, _, _, b, hb => by
    simp only [gatherFields, List.mem_append] at hb
    exact hb.elim (HasType.gather_from h _ (hv h) b) (FieldsFit.gather_all hs _ _ b)

theorem ArgsFit.gather_all : ∀ {Γ fx args ps}, ArgsFit D s Γ fx args ps →
    ∀ kf n, ∀ b ∈ gatherArgs child visit kf n args, P b
  | _, _, _, _, .nil, _, _, _, hb => nomatch hb
  | _, _, _, _, .value _ h _ hs, _, _, b, hb => by
    simp only [gatherArgs, List.mem_append] at hb
    exact hb.elim (HasType.gather_from h _ (hv h) b) (ArgsFit.gather_all hs _ _ b)
  | _, _, .inout ⟨_, _⟩ :: _, _, .inout (.mk _ h) hs, _, _, b, hb => by
    simp only [gatherArgs, List.mem_append] at hb
    exact hb.elim (PathFits.gather_all h _ b) (ArgsFit.gather_all hs _ _ b)

theorem PathFits.gather_all : ∀ {Γ fx σ path τ}, PathFits D s Γ fx σ path τ →
    ∀ k, ∀ b ∈ gatherPath child visit k path, P b
  | _, _, _, _, _, .nil, _, _, hb => nomatch hb
  | _, _, _, _, _, .field _ _ _ h, _, b, hb | _, _, _, _, _, .elem _ h, _, b, hb
  | _, _, _, _, _, .boundField _ _ h, _, b, hb => PathFits.gather_all h _ b (by simpa only [gatherPath] using hb)
  | _, _, _, _, _, .index h₁ _ h₂, _, b, hb => by
    simp only [gatherPath, List.mem_append] at hb
    exact hb.elim (HasType.gather_from h₁ _ (hv h₁) b) (PathFits.gather_all h₂ _ b)

theorem ArmsFit.gather_all : ∀ {Γ fx arms σ τ}, ArmsFit D s Γ fx arms σ τ →
    ∀ kf n, ∀ b ∈ gatherArms child visit kf n arms, P b
  | _, _, _, _, _, .nil, _, _, _, hb => nomatch hb
  | _, _, ⟨_, _, _, _⟩ :: _, _, _, .cons _ _ _ hg h _ hs, _, _, b, hb => by
    simp only [gatherArms, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact GuardFits.gather_all hg _ b hb
    · exact HasType.gather_from h _ (hv h) b hb
    · exact ArmsFit.gather_all hs _ _ b hb

theorem GuardFits.gather_all : ∀ {Γ fx g}, GuardFits D s Γ fx g →
    ∀ k, ∀ b ∈ gatherGuard child visit k g, P b
  | _, _, _, .none, _, _, hb => nomatch hb
  | _, _, _, .some h _, _, b, hb => HasType.gather_from h _ (hv h) b hb

end

/-- What holds of whatever is read at a typed expression holds of all that a typed body gathers. -/
theorem HasType.gather_all {Γ : Ctx} {fx : Effects} {e : Expr} {τ : Ty} (h : HasType D s Γ fx e τ) (k : κ) :
    ∀ b ∈ e.gather child visit k, P b :=
  HasType.gather_from child visit P hv h k (hv h)

end

/-- What a typed body asks of what it names. -/
def Written.Fits (D : Decls) (s : RowScope) : Written → Prop
  | .uses f τs _ => ∃ d, D.fn? f = some d ∧ TypeArgsFit D s d.typeParams τs
  | .method t m τ => (∃ tr σ, D.trait? t = some tr ∧ tr.methods.lookup m = some σ) ∧ τ.Closed ∧
      τ.WellFormed s ∧ ∃ args, MethodAt D s τ t args
  | _ => True

/-- **A typed body names functions at arguments that meet their bounds**, and the methods of a
trait at types that have it (traits.unsatisfied-bounds). -/
theorem HasType.uses {Γ : Ctx} {fx : Effects} {e : Expr} {τ : Ty} (h : HasType D s Γ fx e τ) :
    ∀ w ∈ e.written, w.Fits D s := by
  unfold Expr.written
  refine HasType.gather_all _ _ (Written.Fits D s) (fun {_ _ _ e _} h b hb => ?_) h ()
  cases h with
  | fnRef hf _ _ _ _ _ ht => cases List.mem_singleton.1 hb; exact ⟨_, hf, ht⟩
  | method ht hl hc hw _ hm => cases List.mem_singleton.1 hb; exact ⟨⟨_, _, ht, hl⟩, hc, hw, _, hm⟩
  | held => obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb; trivial
  | _ =>
    first
      | cases hb; done
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
         first | (obtain rfl := hb; trivial) | (rcases hb with rfl | rfl <;> trivial))
      | (split at hb <;> first
          | (cases hb; done)
          | (cases List.mem_singleton.1 hb; trivial)
          | (obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; trivial)
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
             rcases hb with rfl | rfl <;> trivial))

end Stilt
