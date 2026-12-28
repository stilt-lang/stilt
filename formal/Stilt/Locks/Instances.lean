import Stilt.Locks.Syntax

/-!
# Instantiation keeps the fact

Instantiation rewrites types and rows alone, and a site of `locks` or of a capability is an
operation, a form, a `when`, a name of a function or a method's name, none of which it makes or
removes: an instantiated body holds a site exactly when the body does (facts.inference).
-/

namespace Stilt

variable (S : Site) (D : Decls) (L : List Name)

section

variable (s : TySubst)

mutual

theorem Expr.clear_substTys : ∀ e : Expr, (e.substTys s).clear S D L = e.clear S D L
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => rfl
  | .closure _ _ _ b => by simp only [Expr.substTys, Expr.clear, Expr.clear_substTys b]
  | .record _ _ fs => by simp [Expr.substTys, Expr.clear, fieldsClear_substTys fs]
  | .variant _ _ _ es | .list _ es | .view es => by
    simp [Expr.substTys, Expr.clear, exprsClear_substTys es]
  | .op _ es => by simp [Expr.substTys, Expr.clear, S.op_substTys, exprsClear_substTys es]
  | .held _ hs b => by
    simp [Expr.substTys, Expr.clear, exprsClear_substTys hs, Expr.clear_substTys b]
  | .field e _ | .raise e | .perform _ e | .try e | .form _ e | .loop e | .return e => by
    simp [Expr.substTys, Expr.clear, Expr.clear_substTys e]
  | .index a b | .seq a b | .withH _ _ a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ | .while a b => by
    simp [Expr.substTys, Expr.clear, Expr.clear_substTys a, Expr.clear_substTys b]
  | .call f args _ => by
    simp [Expr.substTys, Expr.clear, Expr.clear_substTys f, argsClear_substTys args]
  | .assign ⟨_, p⟩ v => by
    simp [Expr.substTys, Expr.clear, pathClear_substTys p, Expr.clear_substTys v]
  | .if c _ a b => by
    simp [Expr.substTys, Expr.clear, Expr.clear_substTys c, Expr.clear_substTys a,
      Expr.clear_substTys b]
  | .match e _ arms => by
    simp [Expr.substTys, Expr.clear, Expr.clear_substTys e, armsClear_substTys arms]

theorem exprsClear_substTys : ∀ es : List Expr,
    exprsClear S D L (substExprTys s es) = exprsClear S D L es
  | [] => rfl
  | e :: es => by
    simp [substExprTys, exprsClear, Expr.clear_substTys e, exprsClear_substTys es]

theorem fieldsClear_substTys : ∀ fs : List (Name × Expr),
    fieldsClear S D L (substFieldTys s fs) = fieldsClear S D L fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [substFieldTys, fieldsClear, Expr.clear_substTys e, fieldsClear_substTys fs]

theorem argsClear_substTys : ∀ args : List Arg,
    argsClear S D L (substArgTys s args) = argsClear S D L args
  | [] => rfl
  | .value e :: args => by
    simp [substArgTys, argsClear, Expr.clear_substTys e, argsClear_substTys args]
  | .inout ⟨_, p⟩ :: args => by
    simp [substArgTys, argsClear, pathClear_substTys p, argsClear_substTys args]

theorem pathClear_substTys : ∀ p : List Projection,
    pathClear S D L (substPathTys s p) = pathClear S D L p
  | [] => rfl
  | .field _ :: p => by simpa [substPathTys, pathClear] using pathClear_substTys p
  | .index i :: p => by
    simp [substPathTys, pathClear, Expr.clear_substTys i, pathClear_substTys p]

theorem armsClear_substTys : ∀ arms : List Arm,
    armsClear S D L (substArmTys s arms) = armsClear S D L arms
  | [] => rfl
  | ⟨_, _, g, b⟩ :: arms => by
    simp [substArmTys, armsClear, guardClear_substTys g, Expr.clear_substTys b,
      armsClear_substTys arms]

theorem guardClear_substTys : ∀ g : Option Expr,
    guardClear S D L (substGuardTys s g) = guardClear S D L g
  | none => rfl
  | some g => by simp [substGuardTys, guardClear, Expr.clear_substTys g]

end

end

section

variable (s : RowSubst)

mutual

theorem Expr.clear_substRows : ∀ e : Expr, (e.substRows s).clear S D L = e.clear S D L
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => rfl
  | .closure _ _ _ b => by simp only [Expr.substRows, Expr.clear, Expr.clear_substRows b]
  | .record _ _ fs => by simp [Expr.substRows, Expr.clear, fieldsClear_substRows fs]
  | .variant _ _ _ es | .list _ es | .view es => by
    simp [Expr.substRows, Expr.clear, exprsClear_substRows es]
  | .op _ es => by simp [Expr.substRows, Expr.clear, exprsClear_substRows es]
  | .held _ hs b => by
    simp [Expr.substRows, Expr.clear, exprsClear_substRows hs, Expr.clear_substRows b]
  | .field e _ | .raise e | .perform _ e | .try e | .form _ e | .loop e | .return e => by
    simp [Expr.substRows, Expr.clear, Expr.clear_substRows e]
  | .index a b | .seq a b | .withH _ _ a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ | .while a b => by
    simp [Expr.substRows, Expr.clear, Expr.clear_substRows a, Expr.clear_substRows b]
  | .call f args _ => by
    simp [Expr.substRows, Expr.clear, Expr.clear_substRows f, argsClear_substRows args]
  | .assign ⟨_, p⟩ v => by
    simp [Expr.substRows, Expr.clear, pathClear_substRows p, Expr.clear_substRows v]
  | .if c _ a b => by
    simp [Expr.substRows, Expr.clear, Expr.clear_substRows c, Expr.clear_substRows a,
      Expr.clear_substRows b]
  | .match e _ arms => by
    simp [Expr.substRows, Expr.clear, Expr.clear_substRows e, armsClear_substRows arms]

theorem exprsClear_substRows : ∀ es : List Expr,
    exprsClear S D L (substExprRows s es) = exprsClear S D L es
  | [] => rfl
  | e :: es => by
    simp [substExprRows, exprsClear, Expr.clear_substRows e, exprsClear_substRows es]

theorem fieldsClear_substRows : ∀ fs : List (Name × Expr),
    fieldsClear S D L (substFieldRows s fs) = fieldsClear S D L fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [substFieldRows, fieldsClear, Expr.clear_substRows e, fieldsClear_substRows fs]

theorem argsClear_substRows : ∀ args : List Arg,
    argsClear S D L (substArgRows s args) = argsClear S D L args
  | [] => rfl
  | .value e :: args => by
    simp [substArgRows, argsClear, Expr.clear_substRows e, argsClear_substRows args]
  | .inout ⟨_, p⟩ :: args => by
    simp [substArgRows, argsClear, pathClear_substRows p, argsClear_substRows args]

theorem pathClear_substRows : ∀ p : List Projection,
    pathClear S D L (substPathRows s p) = pathClear S D L p
  | [] => rfl
  | .field _ :: p => by simpa [substPathRows, pathClear] using pathClear_substRows p
  | .index i :: p => by
    simp [substPathRows, pathClear, Expr.clear_substRows i, pathClear_substRows p]

theorem armsClear_substRows : ∀ arms : List Arm,
    armsClear S D L (substArmRows s arms) = armsClear S D L arms
  | [] => rfl
  | ⟨_, _, g, b⟩ :: arms => by
    simp [substArmRows, armsClear, guardClear_substRows g, Expr.clear_substRows b,
      armsClear_substRows arms]

theorem guardClear_substRows : ∀ g : Option Expr,
    guardClear S D L (substGuardRows s g) = guardClear S D L g
  | none => rfl
  | some g => by simp [substGuardRows, guardClear, Expr.clear_substRows g]

end

end

end Stilt
