import Stilt.Locks.Theorem

/-!
# Code that doesn't look at the world

A static call runs a function whose row is empty (meta.static-expressions), so a compiler may
run it while it builds. That is right only if the run would find the same value, whatever the
program has read and written by then. `blind_eval` proves it for first-order code: `isBlind`
holds of code that names no operation on the world, performs nothing, takes no value out of a
`Shared` and calls only functions, named directly, that are blind too. Evaluating it from one
frame ends the same way in every world, and leaves the world as it is.

A blind function's row is empty but for what it raises. The converse isn't claimed: code with
an empty row may also handle its own effects or call a function value, and the model doesn't
follow either.
-/

namespace Stilt.Staging

variable (D : Decls) (F : List Name)

/-- Whether a callee names functions of `F`: a function, or a method, any of whose impls the
call may pick. -/
def calleeIn : Expr → Bool
  | .fnRef f _ _ => decide (f ∈ F)
  | .method t m _ => D.traitImpls.all fun i => i.trait != t || decide (implName i.trait i.type m ∈ F)
  | _ => false

/-- Whether an operation leaves the world alone. -/
def isPure : Op → Bool
  | .world _ => false
  | _ => true

mutual

/-- Whether code reads and writes nothing of the world, the functions of `F` being those that do
neither. -/
def isBlind : Expr → Bool
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef _ _ _
  | .method _ _ _ | .closure _ _ _ _ => true
  | .held _ _ _ | .withH _ _ _ _ | .perform _ _ => false
  | .record _ _ fields => fieldsBlind fields
  | .variant _ _ _ es | .list _ es | .view es => exprsBlind es
  | .op o es => isPure o && exprsBlind es
  | .field e _ | .raise e | .try e | .form _ e | .return e | .loop e => isBlind e
  | .index a b | .seq a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b | .while a b
  | .tryCatch a _ _ b _ => isBlind a && isBlind b
  | .call callee args _ => calleeIn D F callee && argsBlind args
  | .assign ⟨_, path⟩ value => pathBlind path && isBlind value
  | .if c _ a b => isBlind c && isBlind a && isBlind b
  | .match e _ arms => isBlind e && armsBlind arms

def exprsBlind : List Expr → Bool
  | [] => true
  | e :: es => isBlind e && exprsBlind es

def fieldsBlind : List (Name × Expr) → Bool
  | [] => true
  | (_, e) :: fields => isBlind e && fieldsBlind fields

def argsBlind : List Arg → Bool
  | [] => true
  | .value e :: args => isBlind e && argsBlind args
  | .inout ⟨_, path⟩ :: args => pathBlind path && argsBlind args

def pathBlind : List Projection → Bool
  | [] => true
  | .field _ :: path => pathBlind path
  | .index i :: path => isBlind i && pathBlind path

def armsBlind : List Arm → Bool
  | [] => true
  | ⟨_, _, guard, body⟩ :: arms => guardBlind guard && isBlind body && armsBlind arms

def guardBlind : Option Expr → Bool
  | none => true
  | some g => isBlind g

end

/-- Every function of `F` has a blind body. -/
def BlindFns : Prop := ∀ d ∈ D.fns, d.name ∈ F → isBlind D F d.body = true

/-! ## Instances of blind code are blind -/

section

variable (s : TySubst)

theorem isPure_substTys (o : Op) : isPure (o.substTys s) = isPure o := by cases o <;> rfl

theorem calleeIn_substTys (e : Expr) : calleeIn D F (e.substTys s) = calleeIn D F e := by
  cases e <;> first | rfl | (rename_i p _; cases p; rfl)

mutual

theorem isBlind_substTys : ∀ e : Expr, isBlind D F (e.substTys s) = isBlind D F e
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method ..
  | .held .. | .closure .. | .withH .. | .perform .. => rfl
  | .record _ _ fs => by simp [Expr.substTys, isBlind, fieldsBlind_substTys fs]
  | .op o es => by simp [Expr.substTys, isBlind, isPure_substTys s o, exprsBlind_substTys es]
  | .variant _ _ _ es | .list _ es | .view es => by
    simp [Expr.substTys, isBlind, exprsBlind_substTys es]
  | .field e _ | .raise e | .try e | .form _ e | .loop e | .return e => by
    simp [Expr.substTys, isBlind, isBlind_substTys e]
  | .index a b | .seq a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ | .while a b => by
    simp [Expr.substTys, isBlind, isBlind_substTys a, isBlind_substTys b]
  | .call f args _ => by
    simp [Expr.substTys, isBlind, calleeIn_substTys D F s f, argsBlind_substTys args]
  | .assign ⟨_, p⟩ v => by
    simp [Expr.substTys, isBlind, pathBlind_substTys p, isBlind_substTys v]
  | .if c _ a b => by
    simp [Expr.substTys, isBlind, isBlind_substTys c, isBlind_substTys a,
      isBlind_substTys b]
  | .match e _ arms => by
    simp [Expr.substTys, isBlind, isBlind_substTys e, armsBlind_substTys arms]

theorem exprsBlind_substTys : ∀ es : List Expr,
    exprsBlind D F (substExprTys s es) = exprsBlind D F es
  | [] => rfl
  | e :: es => by
    simp [substExprTys, exprsBlind, isBlind_substTys e, exprsBlind_substTys es]

theorem fieldsBlind_substTys : ∀ fs : List (Name × Expr),
    fieldsBlind D F (substFieldTys s fs) = fieldsBlind D F fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [substFieldTys, fieldsBlind, isBlind_substTys e, fieldsBlind_substTys fs]

theorem argsBlind_substTys : ∀ args : List Arg,
    argsBlind D F (substArgTys s args) = argsBlind D F args
  | [] => rfl
  | .value e :: args => by
    simp [substArgTys, argsBlind, isBlind_substTys e, argsBlind_substTys args]
  | .inout ⟨_, p⟩ :: args => by
    simp [substArgTys, argsBlind, pathBlind_substTys p, argsBlind_substTys args]

theorem pathBlind_substTys : ∀ p : List Projection,
    pathBlind D F (substPathTys s p) = pathBlind D F p
  | [] => rfl
  | .field _ :: p => by simpa [substPathTys, pathBlind] using pathBlind_substTys p
  | .index i :: p => by
    simp [substPathTys, pathBlind, isBlind_substTys i, pathBlind_substTys p]

theorem armsBlind_substTys : ∀ arms : List Arm,
    armsBlind D F (substArmTys s arms) = armsBlind D F arms
  | [] => rfl
  | ⟨_, _, g, b⟩ :: arms => by
    simp [substArmTys, armsBlind, guardBlind_substTys g, isBlind_substTys b,
      armsBlind_substTys arms]

theorem guardBlind_substTys : ∀ g : Option Expr,
    guardBlind D F (substGuardTys s g) = guardBlind D F g
  | none => rfl
  | some g => by simp [substGuardTys, guardBlind, isBlind_substTys g]

end

end

section

variable (s : RowSubst)

theorem calleeIn_substRows (e : Expr) : calleeIn D F (e.substRows s) = calleeIn D F e := by
  cases e <;> first | rfl | (rename_i p _; cases p; rfl)

mutual

theorem isBlind_substRows : ∀ e : Expr, isBlind D F (e.substRows s) = isBlind D F e
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method ..
  | .held .. | .closure .. | .withH .. | .perform .. => rfl
  | .record _ _ fs => by simp [Expr.substRows, isBlind, fieldsBlind_substRows fs]
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => by
    simp [Expr.substRows, isBlind, exprsBlind_substRows es]
  | .field e _ | .raise e | .try e | .form _ e | .loop e | .return e => by
    simp [Expr.substRows, isBlind, isBlind_substRows e]
  | .index a b | .seq a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ | .while a b => by
    simp [Expr.substRows, isBlind, isBlind_substRows a, isBlind_substRows b]
  | .call f args _ => by
    simp [Expr.substRows, isBlind, calleeIn_substRows D F s f, argsBlind_substRows args]
  | .assign ⟨_, p⟩ v => by
    simp [Expr.substRows, isBlind, pathBlind_substRows p, isBlind_substRows v]
  | .if c _ a b => by
    simp [Expr.substRows, isBlind, isBlind_substRows c, isBlind_substRows a,
      isBlind_substRows b]
  | .match e _ arms => by
    simp [Expr.substRows, isBlind, isBlind_substRows e, armsBlind_substRows arms]

theorem exprsBlind_substRows : ∀ es : List Expr,
    exprsBlind D F (substExprRows s es) = exprsBlind D F es
  | [] => rfl
  | e :: es => by
    simp [substExprRows, exprsBlind, isBlind_substRows e, exprsBlind_substRows es]

theorem fieldsBlind_substRows : ∀ fs : List (Name × Expr),
    fieldsBlind D F (substFieldRows s fs) = fieldsBlind D F fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [substFieldRows, fieldsBlind, isBlind_substRows e, fieldsBlind_substRows fs]

theorem argsBlind_substRows : ∀ args : List Arg,
    argsBlind D F (substArgRows s args) = argsBlind D F args
  | [] => rfl
  | .value e :: args => by
    simp [substArgRows, argsBlind, isBlind_substRows e, argsBlind_substRows args]
  | .inout ⟨_, p⟩ :: args => by
    simp [substArgRows, argsBlind, pathBlind_substRows p, argsBlind_substRows args]

theorem pathBlind_substRows : ∀ p : List Projection,
    pathBlind D F (substPathRows s p) = pathBlind D F p
  | [] => rfl
  | .field _ :: p => by simpa [substPathRows, pathBlind] using pathBlind_substRows p
  | .index i :: p => by
    simp [substPathRows, pathBlind, isBlind_substRows i, pathBlind_substRows p]

theorem armsBlind_substRows : ∀ arms : List Arm,
    armsBlind D F (substArmRows s arms) = armsBlind D F arms
  | [] => rfl
  | ⟨_, _, g, b⟩ :: arms => by
    simp [substArmRows, armsBlind, guardBlind_substRows g, isBlind_substRows b,
      armsBlind_substRows arms]

theorem guardBlind_substRows : ∀ g : Option Expr,
    guardBlind D F (substGuardRows s g) = guardBlind D F g
  | none => rfl
  | some g => by simp [substGuardRows, guardBlind, isBlind_substRows g]

end

end

end Stilt.Staging
