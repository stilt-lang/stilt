import Stilt.Staging.Folding

/-!
# Folding and instantiation

Folding a generic function's body once folds each of its instances (`stable_substTys` and
`stable_substRows`), since what is folded names no type parameter.
-/

namespace Stilt.Staging

variable {D D' : Decls} {wb : WriteBack}

theorem Literals.fixed {C : Nat} {es : List Expr} {vs : List Value} (h : Literals D wb C es vs) :
    ∀ e ∈ es, Fixed e := by
  induction h with
  | nil => intro e he; cases he
  | cons _ hf _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hf
    · exact ih e he

mutual

theorem exits_substTys (s : TySubst) : ∀ (e : Expr) (l r : Bool),
    (e.substTys s).exits l r = e.exits l r
  | .var _, _, _ | .move _, _, _ | .int _, _, _ | .bool _, _, _ | .unit, _, _ | .break, _, _
  | .continue, _, _ | .fnRef .., _, _ | .method .., _, _ | .closure .., _, _ => rfl
  | .record _ _ fs, l, r => by simp [Expr.substTys, Expr.exits, fieldsExit_substTys s fs]
  | .variant _ _ _ es, l, r | .list _ es, l, r | .op _ es, l, r | .view es, l, r => by
    simp [Expr.substTys, Expr.exits, exprsExit_substTys s es]
  | .field e _, l, r | .raise e, l, r | .perform _ e, l, r | .try e, l, r | .form _ e, l, r
  | .loop e, l, r | .return e, l, r => by simp [Expr.substTys, Expr.exits, exits_substTys s e]
  | .index a b, l, r | .seq a b, l, r | .withH _ _ a b, l, r | .letIn _ _ a b, l, r
  | .varIn _ _ a b, l, r | .for _ _ a b, l, r | .while a b, l, r | .tryCatch a _ _ b _, l, r => by
    simp [Expr.substTys, Expr.exits, exits_substTys s a, exits_substTys s b]
  | .call c args _, l, r => by simp [Expr.substTys, Expr.exits, exits_substTys s c, argsExit_substTys s args]
  | .assign ⟨_, p⟩ v, l, r => by simp [Expr.substTys, Expr.exits, pathExits_substTys s p, exits_substTys s v]
  | .if c _ a b, l, r => by
    simp [Expr.substTys, Expr.exits, exits_substTys s c, exits_substTys s a, exits_substTys s b]
  | .match e _ arms, l, r => by simp [Expr.substTys, Expr.exits, exits_substTys s e, armsExit_substTys s arms]
  | .held _ hs b, l, r => by simp [Expr.substTys, Expr.exits, exprsExit_substTys s hs, exits_substTys s b]

theorem exprsExit_substTys (s) : ∀ (es : List Expr) (l r : Bool),
    exprsExit l r (substExprTys s es) = exprsExit l r es
  | [], _, _ => rfl
  | e :: es, l, r => by simp [substExprTys, exprsExit, exits_substTys s e, exprsExit_substTys s es]

theorem fieldsExit_substTys (s) : ∀ (fs : List (Name × Expr)) (l r : Bool),
    fieldsExit l r (substFieldTys s fs) = fieldsExit l r fs
  | [], _, _ => rfl
  | (_, e) :: fs, l, r => by simp [substFieldTys, fieldsExit, exits_substTys s e, fieldsExit_substTys s fs]

theorem argsExit_substTys (s) : ∀ (args : List Arg) (l r : Bool),
    argsExit l r (substArgTys s args) = argsExit l r args
  | [], _, _ => rfl
  | .value e :: args, l, r => by simp [substArgTys, argsExit, exits_substTys s e, argsExit_substTys s args]
  | .inout ⟨_, p⟩ :: args, l, r => by
    simp [substArgTys, argsExit, pathExits_substTys s p, argsExit_substTys s args]

theorem pathExits_substTys (s) : ∀ (p : List Projection) (l r : Bool),
    pathExits l r (substPathTys s p) = pathExits l r p
  | [], _, _ => rfl
  | .field _ :: p, l, r => by simpa [substPathTys, pathExits] using pathExits_substTys s p l r
  | .index i :: p, l, r => by simp [substPathTys, pathExits, exits_substTys s i, pathExits_substTys s p]

theorem armsExit_substTys (s) : ∀ (arms : List Stilt.Arm) (l r : Bool),
    armsExit l r (substArmTys s arms) = armsExit l r arms
  | [], _, _ => rfl
  | ⟨_, _, g, b⟩ :: arms, l, r => by
    simp [substArmTys, armsExit, guardExits_substTys s g, exits_substTys s b, armsExit_substTys s arms]

theorem guardExits_substTys (s) : ∀ (g : Option Expr) (l r : Bool),
    guardExits l r (substGuardTys s g) = guardExits l r g
  | none, _, _ => rfl
  | some g, l, r => by simp [substGuardTys, guardExits, exits_substTys s g]

end

theorem unroll_substTys (s) (x : Name) (τ : Ty) (b : Expr) : ∀ {es : List Expr},
    (∀ e ∈ es, Fixed e) →
    (unroll x τ b es).substTys s = unroll x (τ.substTys s) (b.substTys s) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [unroll, Expr.substTys]
    rw [(h e (by simp)).1 s, unroll_substTys s x τ b fun e he => h e (List.mem_cons_of_mem _ he)]

theorem lets_substTys (s) (b : Expr) : ∀ {xs : List Name} {es : List (Ty × Expr)},
    (∀ e ∈ es.map Prod.snd, Fixed e) →
    (lets xs es b).substTys s = lets xs (es.map fun p => (p.1.substTys s, p.2)) (b.substTys s)
  | [], _, _ | _ :: _, [], _ => by simp [lets]
  | x :: xs, (τ, e) :: es, h => by
    simp only [lets, Expr.substTys, List.map_cons]
    rw [(h e (by simp)).1 s, lets_substTys s b fun e he => h e (List.mem_cons_of_mem _ he)]

theorem Takes.substTys (s) {v : Value} {arms : List Stilt.Arm} {xs : List Name} {us : List Value}
    {b : Expr} (h : Takes v arms xs us b) :
    Takes v (substArmTys s arms) xs us (b.substTys s) := by
  induction h with
  | here hq hl => exact .here hq hl
  | next hq _ ih => exact .next hq ih

theorem Fold.substTys (s) {C : Nat} {σ : Known} {e e' : Expr} (h : Fold D D' wb C σ e e') :
    Fold D D' wb C σ (e.substTys s) (e'.substTys s) := by
  cases h with
  | ifTrue hc hf => simp only [Expr.substTys, hf.1 s]; exact .ifTrue hc hf
  | ifFalse hc hf => simp only [Expr.substTys, hf.1 s]; exact .ifFalse hc hf
  | «for» he hf hes hl hb =>
    rw [unroll_substTys s _ _ _ hes.fixed]
    simp only [Expr.substTys, hf.1 s]
    exact .for he hf hes hl (by rw [exits_substTys]; exact hb)
  | «match» he hf ht hes hl =>
    simp only [Expr.substTys, hf.1 s]
    rw [lets_substTys s _ hes.fixed]
    exact .match he hf (ht.substTys s) (by rwa [List.map_map]) (by rwa [List.length_map])

theorem stable_substTys (s) (C : Nat) :
    Stable (KnownInit D wb C) (Fold D D' wb C) (Expr.substTys s) where
  init _ _ _ h := by rw [h.2.1 s]; exact h
  step _ _ _ h := h.substTys s

mutual

theorem exits_substRows (s : RowSubst) : ∀ (e : Expr) (l r : Bool),
    (e.substRows s).exits l r = e.exits l r
  | .var _, _, _ | .move _, _, _ | .int _, _, _ | .bool _, _, _ | .unit, _, _ | .break, _, _
  | .continue, _, _ | .fnRef .., _, _ | .method .., _, _ | .closure .., _, _ => rfl
  | .record _ _ fs, l, r => by simp [Expr.substRows, Expr.exits, fieldsExit_substRows s fs]
  | .variant _ _ _ es, l, r | .list _ es, l, r | .op _ es, l, r | .view es, l, r => by
    simp [Expr.substRows, Expr.exits, exprsExit_substRows s es]
  | .field e _, l, r | .raise e, l, r | .perform _ e, l, r | .try e, l, r | .form _ e, l, r
  | .loop e, l, r | .return e, l, r => by simp [Expr.substRows, Expr.exits, exits_substRows s e]
  | .index a b, l, r | .seq a b, l, r | .withH _ _ a b, l, r | .letIn _ _ a b, l, r
  | .varIn _ _ a b, l, r | .for _ _ a b, l, r | .while a b, l, r | .tryCatch a _ _ b _, l, r => by
    simp [Expr.substRows, Expr.exits, exits_substRows s a, exits_substRows s b]
  | .call c args _, l, r => by simp [Expr.substRows, Expr.exits, exits_substRows s c, argsExit_substRows s args]
  | .assign ⟨_, p⟩ v, l, r => by simp [Expr.substRows, Expr.exits, pathExits_substRows s p, exits_substRows s v]
  | .if c _ a b, l, r => by
    simp [Expr.substRows, Expr.exits, exits_substRows s c, exits_substRows s a, exits_substRows s b]
  | .match e _ arms, l, r => by simp [Expr.substRows, Expr.exits, exits_substRows s e, armsExit_substRows s arms]
  | .held _ hs b, l, r => by simp [Expr.substRows, Expr.exits, exprsExit_substRows s hs, exits_substRows s b]

theorem exprsExit_substRows (s) : ∀ (es : List Expr) (l r : Bool),
    exprsExit l r (substExprRows s es) = exprsExit l r es
  | [], _, _ => rfl
  | e :: es, l, r => by simp [substExprRows, exprsExit, exits_substRows s e, exprsExit_substRows s es]

theorem fieldsExit_substRows (s) : ∀ (fs : List (Name × Expr)) (l r : Bool),
    fieldsExit l r (substFieldRows s fs) = fieldsExit l r fs
  | [], _, _ => rfl
  | (_, e) :: fs, l, r => by simp [substFieldRows, fieldsExit, exits_substRows s e, fieldsExit_substRows s fs]

theorem argsExit_substRows (s) : ∀ (args : List Arg) (l r : Bool),
    argsExit l r (substArgRows s args) = argsExit l r args
  | [], _, _ => rfl
  | .value e :: args, l, r => by simp [substArgRows, argsExit, exits_substRows s e, argsExit_substRows s args]
  | .inout ⟨_, p⟩ :: args, l, r => by
    simp [substArgRows, argsExit, pathExits_substRows s p, argsExit_substRows s args]

theorem pathExits_substRows (s) : ∀ (p : List Projection) (l r : Bool),
    pathExits l r (substPathRows s p) = pathExits l r p
  | [], _, _ => rfl
  | .field _ :: p, l, r => by simpa [substPathRows, pathExits] using pathExits_substRows s p l r
  | .index i :: p, l, r => by simp [substPathRows, pathExits, exits_substRows s i, pathExits_substRows s p]

theorem armsExit_substRows (s) : ∀ (arms : List Stilt.Arm) (l r : Bool),
    armsExit l r (substArmRows s arms) = armsExit l r arms
  | [], _, _ => rfl
  | ⟨_, _, g, b⟩ :: arms, l, r => by
    simp [substArmRows, armsExit, guardExits_substRows s g, exits_substRows s b, armsExit_substRows s arms]

theorem guardExits_substRows (s) : ∀ (g : Option Expr) (l r : Bool),
    guardExits l r (substGuardRows s g) = guardExits l r g
  | none, _, _ => rfl
  | some g, l, r => by simp [substGuardRows, guardExits, exits_substRows s g]

end

theorem unroll_substRows (s) (x : Name) (τ : Ty) (b : Expr) : ∀ {es : List Expr},
    (∀ e ∈ es, Fixed e) →
    (unroll x τ b es).substRows s = unroll x (τ.substRows s) (b.substRows s) es
  | [], _ => rfl
  | e :: es, h => by
    simp only [unroll, Expr.substRows]
    rw [(h e (by simp)).2 s, unroll_substRows s x τ b fun e he => h e (List.mem_cons_of_mem _ he)]

theorem lets_substRows (s) (b : Expr) : ∀ {xs : List Name} {es : List (Ty × Expr)},
    (∀ e ∈ es.map Prod.snd, Fixed e) →
    (lets xs es b).substRows s = lets xs (es.map fun p => (p.1.substRows s, p.2)) (b.substRows s)
  | [], _, _ | _ :: _, [], _ => by simp [lets]
  | x :: xs, (τ, e) :: es, h => by
    simp only [lets, Expr.substRows, List.map_cons]
    rw [(h e (by simp)).2 s, lets_substRows s b fun e he => h e (List.mem_cons_of_mem _ he)]

theorem Takes.substRows (s) {v : Value} {arms : List Stilt.Arm} {xs : List Name} {us : List Value}
    {b : Expr} (h : Takes v arms xs us b) :
    Takes v (substArmRows s arms) xs us (b.substRows s) := by
  induction h with
  | here hq hl => exact .here hq hl
  | next hq _ ih => exact .next hq ih

theorem Fold.substRows (s) {C : Nat} {σ : Known} {e e' : Expr} (h : Fold D D' wb C σ e e') :
    Fold D D' wb C σ (e.substRows s) (e'.substRows s) := by
  cases h with
  | ifTrue hc hf => simp only [Expr.substRows, hf.2 s]; exact .ifTrue hc hf
  | ifFalse hc hf => simp only [Expr.substRows, hf.2 s]; exact .ifFalse hc hf
  | «for» he hf hes hl hb =>
    rw [unroll_substRows s _ _ _ hes.fixed]
    simp only [Expr.substRows, hf.2 s]
    exact .for he hf hes hl (by rw [exits_substRows]; exact hb)
  | «match» he hf ht hes hl =>
    simp only [Expr.substRows, hf.2 s]
    rw [lets_substRows s _ hes.fixed]
    exact .match he hf (ht.substRows s) (by rwa [List.map_map]) (by rwa [List.length_map])

theorem stable_substRows (s) (C : Nat) :
    Stable (KnownInit D wb C) (Fold D D' wb C) (Expr.substRows s) where
  init _ _ _ h := by rw [h.2.2 s]; exact h
  step _ _ _ h := h.substRows s

end Stilt.Staging
