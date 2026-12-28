import Stilt.Modes.Traverse
import Stilt.Generics.Commute

/-!
# Gathering in an instance

A gathering (`Expr.gather`) that reads each expression alone finds in an instance of a body, whose
type parameters or row variables are replaced, what it finds in the body with them replaced
(`Expr.gather_substTys`, `Expr.gather_substRows`).
-/

namespace Stilt

section

variable {β β' : Type} (visit : Expr → List β) (visit' : Expr → List β') (f : β → β') (s : TySubst)

local notation "one" => fun _ _ _ => ()

mutual

/-- What a gathering that reads each expression alone finds in an instance is the instances of
what it finds in the body, when it is so at each expression. -/
theorem Expr.gather_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ e : Expr, (e.substTys s).gather one (fun _ => visit') () = (e.gather one (fun _ => visit) ()).map f
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => by
    simp only [Expr.gather, ← h, Expr.substTys, List.map_append, List.map_nil]
  | .record _ _ fs => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherFields_substTys h fs, Expr.substTys]
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherExprs_substTys h es, Expr.substTys]
  | .field a _ | .closure _ _ _ a | .raise a | .try a | .form _ a | .loop a | .return a
  | .perform _ a => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substTys h a, Expr.substTys]
  | .index a c | .letIn _ _ a c | .varIn _ _ a c | .seq a c | .for _ _ a c | .while a c
  | .tryCatch a _ _ c _ | .withH _ _ a c => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substTys h a,
      ← Expr.gather_substTys h c, Expr.substTys]
  | .call g args _ => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substTys h g,
      ← gatherArgs_substTys h args, Expr.substTys]
  | .held _ hs c => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherExprs_substTys h hs,
      ← Expr.gather_substTys h c, Expr.substTys]
  | .assign ⟨_, p⟩ v => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherPath_substTys h p,
      ← Expr.gather_substTys h v, Expr.substTys]
  | .if c _ a d => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substTys h c,
      ← Expr.gather_substTys h a, ← Expr.gather_substTys h d, Expr.substTys]
  | .match e _ arms => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substTys h e,
      ← gatherArms_substTys h arms, Expr.substTys]

theorem gatherExprs_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ (es : List Expr) {n : Nat}, gatherExprs one (fun _ => visit') (fun _ => ()) n (substExprTys s es) =
      (gatherExprs one (fun _ => visit) (fun _ => ()) n es).map f
  | [], _ => rfl
  | e :: es, n => by
    simp only [substExprTys, gatherExprs, List.map_append, Expr.gather_substTys h e,
      gatherExprs_substTys h es (n := n + 1)]

theorem gatherFields_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ (fs : List (Name × Expr)) {n : Nat},
      gatherFields one (fun _ => visit') (fun _ => ()) n (substFieldTys s fs) =
        (gatherFields one (fun _ => visit) (fun _ => ()) n fs).map f
  | [], _ => rfl
  | (_, e) :: fs, n => by
    simp only [substFieldTys, gatherFields, List.map_append, Expr.gather_substTys h e,
      gatherFields_substTys h fs (n := n + 1)]

theorem gatherArgs_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ (args : List Arg) {n : Nat},
      gatherArgs one (fun _ => visit') (fun _ => ()) n (substArgTys s args) =
        (gatherArgs one (fun _ => visit) (fun _ => ()) n args).map f
  | [], _ => rfl
  | .value e :: args, n => by
    simp only [substArgTys, gatherArgs, List.map_append, Expr.gather_substTys h e,
      gatherArgs_substTys h args (n := n + 1)]
  | .inout ⟨_, p⟩ :: args, n => by
    simp only [substArgTys, gatherArgs, List.map_append, gatherPath_substTys h p,
      gatherArgs_substTys h args (n := n + 1)]

theorem gatherPath_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ p : List Projection, gatherPath one (fun _ => visit') () (substPathTys s p) =
      (gatherPath one (fun _ => visit) () p).map f
  | [] => rfl
  | .field _ :: p => by simp only [substPathTys, gatherPath, gatherPath_substTys h p]
  | .index i :: p => by
    simp only [substPathTys, gatherPath, List.map_append, Expr.gather_substTys h i,
      gatherPath_substTys h p]

theorem gatherArms_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ (arms : List Arm) {n : Nat},
      gatherArms one (fun _ => visit') (fun _ => ()) n (substArmTys s arms) =
        (gatherArms one (fun _ => visit) (fun _ => ()) n arms).map f
  | [], _ => rfl
  | ⟨_, _, g, b⟩ :: arms, n => by
    simp only [substArmTys, gatherArms, List.map_append, gatherGuard_substTys h g,
      Expr.gather_substTys h b, gatherArms_substTys h arms (n := n + 1)]

theorem gatherGuard_substTys (h : ∀ e, visit' (e.substTys s) = (visit e).map f) :
    ∀ g : Option Expr, gatherGuard one (fun _ => visit') () (substGuardTys s g) =
      (gatherGuard one (fun _ => visit) () g).map f
  | none => rfl
  | some g => by simp only [substGuardTys, gatherGuard, Expr.gather_substTys h g]

end

end

section

variable {β β' : Type} (visit : Expr → List β) (visit' : Expr → List β') (f : β → β') (s : RowSubst)

local notation "one" => fun _ _ _ => ()

mutual

/-- What a gathering finds once row variables are replaced is what it finds in the body with them
replaced, when it is so at each expression. -/
theorem Expr.gather_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ e : Expr, (e.substRows s).gather one (fun _ => visit') () = (e.gather one (fun _ => visit) ()).map f
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => by
    simp only [Expr.gather, ← h, Expr.substRows, List.map_append, List.map_nil]
  | .record _ _ fs => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherFields_substRows h fs, Expr.substRows]
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherExprs_substRows h es, Expr.substRows]
  | .field a _ | .closure _ _ _ a | .raise a | .try a | .form _ a | .loop a | .return a
  | .perform _ a => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substRows h a, Expr.substRows]
  | .index a c | .letIn _ _ a c | .varIn _ _ a c | .seq a c | .for _ _ a c | .while a c
  | .tryCatch a _ _ c _ | .withH _ _ a c => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substRows h a,
      ← Expr.gather_substRows h c, Expr.substRows]
  | .call g args _ => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substRows h g,
      ← gatherArgs_substRows h args, Expr.substRows]
  | .held _ hs c => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherExprs_substRows h hs,
      ← Expr.gather_substRows h c, Expr.substRows]
  | .assign ⟨_, p⟩ v => by
    simp only [Expr.gather, List.map_append, ← h, ← gatherPath_substRows h p,
      ← Expr.gather_substRows h v, Expr.substRows]
  | .if c _ a d => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substRows h c,
      ← Expr.gather_substRows h a, ← Expr.gather_substRows h d, Expr.substRows]
  | .match e _ arms => by
    simp only [Expr.gather, List.map_append, ← h, ← Expr.gather_substRows h e,
      ← gatherArms_substRows h arms, Expr.substRows]

theorem gatherExprs_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ (es : List Expr) {n : Nat}, gatherExprs one (fun _ => visit') (fun _ => ()) n (substExprRows s es) =
      (gatherExprs one (fun _ => visit) (fun _ => ()) n es).map f
  | [], _ => rfl
  | e :: es, n => by
    simp only [substExprRows, gatherExprs, List.map_append, Expr.gather_substRows h e,
      gatherExprs_substRows h es (n := n + 1)]

theorem gatherFields_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ (fs : List (Name × Expr)) {n : Nat},
      gatherFields one (fun _ => visit') (fun _ => ()) n (substFieldRows s fs) =
        (gatherFields one (fun _ => visit) (fun _ => ()) n fs).map f
  | [], _ => rfl
  | (_, e) :: fs, n => by
    simp only [substFieldRows, gatherFields, List.map_append, Expr.gather_substRows h e,
      gatherFields_substRows h fs (n := n + 1)]

theorem gatherArgs_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ (args : List Arg) {n : Nat},
      gatherArgs one (fun _ => visit') (fun _ => ()) n (substArgRows s args) =
        (gatherArgs one (fun _ => visit) (fun _ => ()) n args).map f
  | [], _ => rfl
  | .value e :: args, n => by
    simp only [substArgRows, gatherArgs, List.map_append, Expr.gather_substRows h e,
      gatherArgs_substRows h args (n := n + 1)]
  | .inout ⟨_, p⟩ :: args, n => by
    simp only [substArgRows, gatherArgs, List.map_append, gatherPath_substRows h p,
      gatherArgs_substRows h args (n := n + 1)]

theorem gatherPath_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ p : List Projection, gatherPath one (fun _ => visit') () (substPathRows s p) =
      (gatherPath one (fun _ => visit) () p).map f
  | [] => rfl
  | .field _ :: p => by simp only [substPathRows, gatherPath, gatherPath_substRows h p]
  | .index i :: p => by
    simp only [substPathRows, gatherPath, List.map_append, Expr.gather_substRows h i,
      gatherPath_substRows h p]

theorem gatherArms_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ (arms : List Arm) {n : Nat},
      gatherArms one (fun _ => visit') (fun _ => ()) n (substArmRows s arms) =
        (gatherArms one (fun _ => visit) (fun _ => ()) n arms).map f
  | [], _ => rfl
  | ⟨_, _, g, b⟩ :: arms, n => by
    simp only [substArmRows, gatherArms, List.map_append, gatherGuard_substRows h g,
      Expr.gather_substRows h b, gatherArms_substRows h arms (n := n + 1)]

theorem gatherGuard_substRows (h : ∀ e, visit' (e.substRows s) = (visit e).map f) :
    ∀ g : Option Expr, gatherGuard one (fun _ => visit') () (substGuardRows s g) =
      (gatherGuard one (fun _ => visit) () g).map f
  | none => rfl
  | some g => by simp only [substGuardRows, gatherGuard, Expr.gather_substRows h g]

end

end

end Stilt
