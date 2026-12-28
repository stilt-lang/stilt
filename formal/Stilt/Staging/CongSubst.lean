import Stilt.Staging.Cong
import Stilt.Panics.RowShapes
import Stilt.Panics.Shapes

/-!
# Rewriting and instantiation

A call runs a function's body with its type parameters and row variables instantiated
(`Eval.call`). When a rewriting of a body rewrites each of its instances the same way, a call
runs the rewriting of what it ran (`Cong.substTys`, `Cong.substRows`).
-/

namespace Stilt.Staging

variable {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop}

/-- What is known of an initializer, and each rewriting, holds of what `f` makes of the code. -/
structure Stable (S : Known → Expr → Value → Prop) (B : Known → Expr → Expr → Prop)
    (f : Expr → Expr) : Prop where
  init : ∀ σ i v, S σ i v → S σ (f i) v
  step : ∀ σ e e', B σ e e' → B σ (f e) (f e')

section

variable (s : TySubst)

theorem ofArg_substTys (e : Expr) (v : Value) : Passed.ofArg (e.substTys s) v = Passed.ofArg e v := by
  cases e <;> first | rfl | (rename_i p _; cases p; rfl)

mutual

/-- Instantiating both sides keeps a rewriting. -/
theorem Cong.substTys (H : Stable S B (Expr.substTys s)) : ∀ {σ : Known} {e e' : Expr},
    Cong S B σ e e' →
    Cong S B σ (e.substTys s) (e'.substTys s)
  | _, _, _, .base h => .base (H.step _ _ _ h)
  | _, _, _, .leaf (e := e) h => .leaf (by cases e <;> first | rfl | exact Bool.noConfusion h)
  | _, _, _, .form h => .form (h.substTys H)
  | _, _, _, .record h => .record (h.substTys H)
  | _, _, _, .variant h => .variant (h.substTys H)
  | _, _, _, .list h => .list (h.substTys H)
  | _, _, _, .op h => .op (h.substTys H)
  | _, _, _, .view h => .view (h.substTys H)
  | _, _, _, .field h => .field (h.substTys H)
  | _, _, _, .index h h' => .index (h.substTys H) (h'.substTys H)
  | _, _, _, .call h h' => .call (h.substTys H) (h'.substTys H)
  | _, _, _, .letIn h h' => .letIn (h.substTys H) (h'.substTys H)
  | _, _, _, .letKnown hs hi hw hw' h => .letKnown (H.init _ _ _ hs) (hi.substTys H)
      (by rwa [Expr.writes_substTys]) (by rwa [Expr.writes_substTys]) (h.substTys H)
  | _, _, _, .varIn h h' => .varIn (h.substTys H) (h'.substTys H)
  | _, _, _, .assign h h' => .assign (h.substTys H) (h'.substTys H)
  | _, _, _, .seq h h' => .seq (h.substTys H) (h'.substTys H)
  | _, _, _, .ite h h' h'' => .ite (h.substTys H) (h'.substTys H) (h''.substTys H)
  | _, _, _, .match h h' => .match (h.substTys H) (h'.substTys H)
  | _, _, _, .for h h' => .for (h.substTys H) (h'.substTys H)
  | _, _, _, .raise h => .raise (h.substTys H)
  | _, _, _, .try h => .try (h.substTys H)
  | _, _, _, .tryCatch h h' => .tryCatch (h.substTys H) (h'.substTys H)
  | _, _, _, .while h h' => .while (h.substTys H) (h'.substTys H)
  | _, _, _, .loop h => .loop (h.substTys H)
  | _, _, _, .return h => .return (h.substTys H)
  | _, _, _, .perform h => .perform (h.substTys H)
  | _, _, _, .withH h h' => .withH (h.substTys H) (h'.substTys H)
  | σ, _, _, .held (ns := ns) h h' => .held (h.substTys H) (by
      have : (ns.map fun p => (p.1, p.2.substTys s)).map Prod.fst = ns.map Prod.fst := by simp
      rw [this]; exact h'.substTys H)

theorem CongAll.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {es es' : List Expr}, CongAll S B σ es es' →
    CongAll S B σ (substExprTys s es) (substExprTys s es')
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.substTys H) (h'.substTys H)

theorem CongFields.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' →
    CongFields S B σ (substFieldTys s fs) (substFieldTys s fs')
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.substTys H) (h'.substTys H)

theorem CongArgs.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {as as' : List Arg}, CongArgs S B σ as as' →
    CongArgs S B σ (substArgTys s as) (substArgTys s as')
  | _, _, _, .nil => .nil
  | _, _, _, .value hv h h' => .value
      (fun v => by rw [ofArg_substTys, ofArg_substTys]; exact hv v) (h.substTys H) (h'.substTys H)
  | _, _, _, .inout h h' => .inout (h.substTys H) (h'.substTys H)

theorem CongPath.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {p p' : List Projection}, CongPath S B σ p p' →
    CongPath S B σ (substPathTys s p) (substPathTys s p')
  | _, _, _, .nil => .nil
  | _, _, _, .field h => .field (h.substTys H)
  | _, _, _, .index h h' => .index (h.substTys H) (h'.substTys H)

theorem CongArms.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {as as' : List Stilt.Arm}, CongArms S B σ as as' →
    CongArms S B σ (substArmTys s as) (substArmTys s as')
  | _, _, _, .nil => .nil
  | _, _, _, .cons hg h h' => .cons (hg.substTys H) (h.substTys H) (h'.substTys H)

theorem CongGuard.substTys (H : Stable S B (Expr.substTys s)) :
    ∀ {σ : Known} {g g' : Option Expr}, CongGuard S B σ g g' →
    CongGuard S B σ (substGuardTys s g) (substGuardTys s g')
  | _, _, _, .none => .none
  | _, _, _, .some h => .some (h.substTys H)

end

end

section

variable (s : RowSubst)

theorem ofArg_substRows (e : Expr) (v : Value) : Passed.ofArg (e.substRows s) v = Passed.ofArg e v := by
  cases e <;> first | rfl | (rename_i p _; cases p; rfl)

mutual

/-- Instantiating both sides keeps a rewriting. -/
theorem Cong.substRows (H : Stable S B (Expr.substRows s)) : ∀ {σ : Known} {e e' : Expr},
    Cong S B σ e e' →
    Cong S B σ (e.substRows s) (e'.substRows s)
  | _, _, _, .base h => .base (H.step _ _ _ h)
  | _, _, _, .leaf (e := e) h => .leaf (by cases e <;> first | rfl | exact Bool.noConfusion h)
  | _, _, _, .form h => .form (h.substRows H)
  | _, _, _, .record h => .record (h.substRows H)
  | _, _, _, .variant h => .variant (h.substRows H)
  | _, _, _, .list h => .list (h.substRows H)
  | _, _, _, .op h => .op (h.substRows H)
  | _, _, _, .view h => .view (h.substRows H)
  | _, _, _, .field h => .field (h.substRows H)
  | _, _, _, .index h h' => .index (h.substRows H) (h'.substRows H)
  | _, _, _, .call h h' => .call (h.substRows H) (h'.substRows H)
  | _, _, _, .letIn h h' => .letIn (h.substRows H) (h'.substRows H)
  | _, _, _, .letKnown hs hi hw hw' h => .letKnown (H.init _ _ _ hs) (hi.substRows H)
      (by rwa [Expr.writes_substRows]) (by rwa [Expr.writes_substRows]) (h.substRows H)
  | _, _, _, .varIn h h' => .varIn (h.substRows H) (h'.substRows H)
  | _, _, _, .assign h h' => .assign (h.substRows H) (h'.substRows H)
  | _, _, _, .seq h h' => .seq (h.substRows H) (h'.substRows H)
  | _, _, _, .ite h h' h'' => .ite (h.substRows H) (h'.substRows H) (h''.substRows H)
  | _, _, _, .match h h' => .match (h.substRows H) (h'.substRows H)
  | _, _, _, .for h h' => .for (h.substRows H) (h'.substRows H)
  | _, _, _, .raise h => .raise (h.substRows H)
  | _, _, _, .try h => .try (h.substRows H)
  | _, _, _, .tryCatch h h' => .tryCatch (h.substRows H) (h'.substRows H)
  | _, _, _, .while h h' => .while (h.substRows H) (h'.substRows H)
  | _, _, _, .loop h => .loop (h.substRows H)
  | _, _, _, .return h => .return (h.substRows H)
  | _, _, _, .perform h => .perform (h.substRows H)
  | _, _, _, .withH h h' => .withH (h.substRows H) (h'.substRows H)
  | σ, _, _, .held (ns := ns) h h' => .held (h.substRows H) (by
      have : (ns.map fun p => (p.1, p.2.substRows s)).map Prod.fst = ns.map Prod.fst := by simp
      rw [this]; exact h'.substRows H)

theorem CongAll.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {es es' : List Expr}, CongAll S B σ es es' →
    CongAll S B σ (substExprRows s es) (substExprRows s es')
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.substRows H) (h'.substRows H)

theorem CongFields.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' →
    CongFields S B σ (substFieldRows s fs) (substFieldRows s fs')
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.substRows H) (h'.substRows H)

theorem CongArgs.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {as as' : List Arg}, CongArgs S B σ as as' →
    CongArgs S B σ (substArgRows s as) (substArgRows s as')
  | _, _, _, .nil => .nil
  | _, _, _, .value hv h h' => .value
      (fun v => by rw [ofArg_substRows, ofArg_substRows]; exact hv v) (h.substRows H) (h'.substRows H)
  | _, _, _, .inout h h' => .inout (h.substRows H) (h'.substRows H)

theorem CongPath.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {p p' : List Projection}, CongPath S B σ p p' →
    CongPath S B σ (substPathRows s p) (substPathRows s p')
  | _, _, _, .nil => .nil
  | _, _, _, .field h => .field (h.substRows H)
  | _, _, _, .index h h' => .index (h.substRows H) (h'.substRows H)

theorem CongArms.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {as as' : List Stilt.Arm}, CongArms S B σ as as' →
    CongArms S B σ (substArmRows s as) (substArmRows s as')
  | _, _, _, .nil => .nil
  | _, _, _, .cons hg h h' => .cons (hg.substRows H) (h.substRows H) (h'.substRows H)

theorem CongGuard.substRows (H : Stable S B (Expr.substRows s)) :
    ∀ {σ : Known} {g g' : Option Expr}, CongGuard S B σ g g' →
    CongGuard S B σ (substGuardRows s g) (substGuardRows s g')
  | _, _, _, .none => .none
  | _, _, _, .some h => .some (h.substRows H)

end

end

end Stilt.Staging
