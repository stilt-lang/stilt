import Stilt.Staging.Folding
import Stilt.Windows.Let

/-!
# A folded program runs as it did

`fold_sim` and `unfold_sim`: with `C` bounding how deep static code goes and how long what it
folds is, each run of a program is a run of its folding given `C + 4` times the fuel, and each
run of the folding is a run of the program given as much. Fuel is the model's only measure of a
run's length, and no program can see it.
-/

namespace Stilt.Staging

variable {D D' : Decls} {wb : WriteBack} {C : Nat} {σ : Known}

/-! ## The blocks that a folding writes -/

theorem withVar_read (x : Name) (v : Value) (s : Copy.State) :
    Eval.withVar (Copy.memoryWith wb) x v (Eval.inspect fun s => (Copy.memoryWith wb).read s x []) s =
      .done v s := by
  obtain ⟨fr, w⟩ := s
  have : Copy.read ((x, v) :: fr) x [] = .ok v := by simp [Copy.read, Value.get]
  show (Eval.ofExcept (Copy.read ((x, v) :: fr) x []) ((x, v) :: fr, w)).unbind _ = _
  rw [this]; rfl

theorem bind_pure : ∀ o : Outcome Copy.State Value, (o.bind fun v s => .done v s) = o
  | .performed _ _ _ k => by
    simp only [Outcome.bind]
    congr 1
    funext w x
    exact bind_pure (k w x)
  | .jumped _ _ | .done _ _ | .raised _ _ | .panicked _ _ | .outOfFuel | .stuck => rfl

/-- `let x: T = a; x` is `a`. -/
theorem eval_letIt (D : Decls) (n : Nat) (x : Name) (τ : Ty) (a : Expr) :
    eval D (Copy.memoryWith wb) (n + 2) (.letIn x τ a (.var x)) =
      eval D (Copy.memoryWith wb) (n + 1) a := by
  funext s
  show (eval D (Copy.memoryWith wb) (n + 1) a s).bind (fun v => Eval.withInit _ x a v _) = _
  have : (fun v => Eval.withInit (Copy.memoryWith wb) x a v
      (eval D (Copy.memoryWith wb) (n + 1) (.var x))) = (Pure.pure : Value → Eval Copy.State Value) := by
    funext v s'
    rw [Same.withInit_eq]
    exact withVar_read x v s'
  rw [this]
  exact bind_pure _

theorem below_letIt (D : Decls) (n : Nat) (x : Name) (τ : Ty) (a : Expr) :
    (eval D (Copy.memoryWith wb) (n + 1) (.letIn x τ a (.var x))).Below
      (eval D (Copy.memoryWith wb) n a) := by
  cases n with
  | zero => exact fun s => trivial
  | succ n => rw [eval_letIt]; exact Eval.Below.refl _

/-- A `let` of a literal binds its value. -/
theorem letIn_lit {D : Decls} {e : Expr} {v : Value} (h : Settles D wb [] e v C) {n : Nat}
    (hn : C ≤ n) (x : Name) (τ : Ty) (b : Expr) :
    eval D (Copy.memoryWith wb) (n + 1) (.letIn x τ e b) =
      Eval.withVar (Copy.memoryWith wb) x v (eval D (Copy.memoryWith wb) n b) := by
  funext s
  show (eval D (Copy.memoryWith wb) n e s).bind (fun v => Eval.withInit _ x e v _) = _
  rw [h n hn s Holds.nil]
  show Eval.withInit _ x e v _ s = _
  rw [Same.withInit_eq]

theorem below_lit {D : Decls} {e : Expr} {v : Value} (h : Settles D wb [] e v C) (n : Nat)
    (s : Copy.State) : (eval D (Copy.memoryWith wb) n e s).Below (.done v s) := by
  have := eval_mono D (Copy.memoryWith wb) (Nat.le_add_right n C) e s
  rwa [h (n + C) (by omega) s Holds.nil] at this

theorem below_letIn_lit {D : Decls} {e : Expr} {v : Value} (h : Settles D wb [] e v C) (n : Nat)
    (x : Name) (τ : Ty) (b : Expr) :
    (eval D (Copy.memoryWith wb) (n + 1) (.letIn x τ e b)).Below
      (Eval.withVar (Copy.memoryWith wb) x v (eval D (Copy.memoryWith wb) n b)) := fun s => by
  show ((eval D (Copy.memoryWith wb) n e s).bind (fun v => Eval.withInit _ x e v _)).Below _
  rcases below_done (below_lit h n s) with ho | ho
  · rw [ho]; trivial
  · rw [ho]
    show (Eval.withInit _ x e v _ s).Below _
    rw [Same.withInit_eq]; exact Outcome.Below.refl _

/-- An arm's names, bound by nested `let`s, are bound as the arm binds them. -/
theorem eval_lets {D : Decls} (b : Expr) {n : Nat} (hn : C ≤ n) :
    ∀ {xs : List Name} {es : List (Ty × Expr)} {us : List Value}, xs.length = us.length →
      Literals D wb C (es.map Prod.snd) us →
      eval D (Copy.memoryWith wb) (n + es.length) (lets xs es b) =
        Eval.withVars (Copy.memoryWith wb) (xs.zip us) (eval D (Copy.memoryWith wb) n b)
  | [], [], _, hl, .nil => rfl
  | [], _ :: _, _, hl, .cons .. => by cases hl
  | _ :: _, [], _, hl, .nil => by cases hl
  | x :: xs, (τ, e) :: es, _, hl, .cons he _ _ hes => by
    show eval D _ (n + es.length + 1) (.letIn x τ e (lets xs es b)) = _
    rw [letIn_lit he (by omega), eval_lets b hn (by simpa using hl) hes]
    rfl

theorem below_lets {D : Decls} (b : Expr) {n : Nat} : ∀ {m : Nat}, m ≤ n →
    ∀ {xs : List Name} {es : List (Ty × Expr)} {us : List Value}, xs.length = us.length →
      Literals D wb C (es.map Prod.snd) us →
      (eval D (Copy.memoryWith wb) m (lets xs es b)).Below
        (Eval.withVars (Copy.memoryWith wb) (xs.zip us) (eval D (Copy.memoryWith wb) n b))
  | _, hm, [], [], _, hl, .nil => eval_mono D _ hm b
  | _, _, [], _ :: _, _, hl, .cons .. => by cases hl
  | _, _, _ :: _, [], _, hl, .nil => by cases hl
  | 0, _, _ :: _, _ :: _, _, _, _ => fun _ => trivial
  | m + 1, hm, x :: xs, (τ, e) :: es, _, hl, .cons he _ _ hes => fun s =>
    below_trans (below_letIn_lit he m x τ (lets xs es b) s)
      (Eval.Below.withVar _ x _ (below_lets b (by omega) (by simpa using hl) hes) s)

/-- The arm that a value takes runs with its names bound to the value's parts. -/
theorem select_takes {run : Expr → Eval Copy.State Value} {v : Value} {arms : List Stilt.Arm}
    {xs : List Name} {us : List Value} {b : Expr} (h : Takes v arms xs us b) :
    xs.length = us.length ∧ Eval.select (Copy.memoryWith wb) run arms v =
      Eval.withVars (Copy.memoryWith wb) (xs.zip us) (run b) := by
  induction h with
  | here hq hl => exact ⟨hl, by simp only [Eval.select, hq, ite_eq_left hl]⟩
  | next hq _ ih => exact ⟨ih.1, by simp only [Eval.select, hq]; exact ih.2⟩

/-! ## The turns of a loop -/

theorem turn_of_exits : ∀ {o : Outcome Copy.State Value}, o.Exits false true →
    o.turn = o.bind fun _ s => .done true s
  | .performed _ _ _ _, h => by
    simp only [Outcome.turn, Outcome.bind]
    congr 1
    funext w x
    exact turn_of_exits (h w x)
  | .jumped .brk _, h | .jumped .cont _, h => Bool.noConfusion h
  | .jumped (.ret _) _, _ | .done _ _, _ | .raised _ _, _ | .panicked _ _, _ | .outOfFuel, _
  | .stuck, _ => rfl

theorem unbind_bind {α : Type} (g : α) (M : Memory Copy.State) : ∀ o : Outcome Copy.State Value,
    (o.bind fun _ s => .done g s).unbind M = (o.unbind M).bind fun _ s => .done g s
  | .performed _ _ _ k => by
    simp only [Outcome.unbind, Outcome.bind]
    congr 1
    funext w x
    exact unbind_bind g M (k w x)
  | .jumped _ _ | .done _ _ | .raised _ _ | .panicked _ _ | .outOfFuel | .stuck => rfl

/-- One turn of a loop whose body doesn't break off or go on is that body, run once. -/
theorem turn_once {D : Decls} {n : Nat} {b : Expr} (hb : b.exits false true = true) (x : Name)
    (v : Value) :
    Eval.withVar (Copy.memoryWith wb) x v (Eval.turn (eval D (Copy.memoryWith wb) n b)) =
      Eval.withVar (Copy.memoryWith wb) x v (eval D (Copy.memoryWith wb) n b) >>= fun _ =>
        Pure.pure true := by
  funext s
  show ((eval D (Copy.memoryWith wb) n b _).turn).unbind _ = _
  rw [turn_of_exits (eval_exits D _ n false true b hb _), unbind_bind]
  rfl

/-- The turns of a loop, then its value. -/
def turns (wb : WriteBack) (run : Expr → Eval Copy.State Value) (x : Name) (b : Expr)
    (vs : List Value) : Eval Copy.State Value := do
  Eval.forEach (fun v => Eval.withVar (Copy.memoryWith wb) x v (Eval.turn (run b))) vs
  Pure.pure .unit

theorem turns_cons {D : Decls} {n : Nat} {b : Expr} (hb : b.exits false true = true) (x : Name)
    (v : Value) (vs : List Value) :
    turns wb (eval D (Copy.memoryWith wb) n) x b (v :: vs) =
      Eval.withVar (Copy.memoryWith wb) x v (eval D (Copy.memoryWith wb) n b) >>= fun _ =>
        turns wb (eval D (Copy.memoryWith wb) n) x b vs := by
  unfold turns
  simp only [Eval.forEach]
  rw [turn_once hb, Eval.bind_assoc', Eval.bind_assoc']
  rfl

/-- Running `b` with `x` bound writes what `b` writes. -/
theorem keeps_turn (D : Decls) (n : Nat) (x : Name) (v : Value) (b : Expr) :
    Eval.Keeps b.writes b.resizes (fun _ => True)
      (Eval.withVar (Copy.memoryWith wb) x v (eval D (Copy.memoryWith wb) n b)) :=
  Eval.Keeps.withVar wb x v (eval_keeps D wb n b _ _ (List.Subset.refl _) (List.Subset.refl _))

section

variable {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop}

/-- A loop's turns are the blocks it unrolls to, where the loop's variable is the literal of its
element, a value that the static code of the body may read (meta.staged-loops). -/
theorem turns_unroll {n k : Nat} {x : Name} {τ : Ty} {b : Expr}
    (h : ∀ m, k ≤ m → Sim S B (eval D (Copy.memoryWith wb) n) (eval D' (Copy.memoryWith wb) m))
    (hk : C ≤ k) (hb : b.exits false true = true) (hσ : Clear σ b.writes) :
    ∀ {es : List Expr} {vs : List Value}, Literals D' wb C es vs → ∀ m, k + es.length + 1 ≤ m →
      BelowOn σ (turns wb (eval D (Copy.memoryWith wb) n) x b vs)
        (eval D' (Copy.memoryWith wb) m (unroll x τ b es))
  | _, _, .nil, m, hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    exact .refl _
  | _, _, .cons (es := es) he _ _ hes, m, hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by simp at hm; omega)
    simp only [List.length_cons] at hm
    rw [turns_cons hb]
    show BelowOn σ _ (eval D' (Copy.memoryWith wb) (m + 1) (.letIn x τ _ b) >>= fun _ =>
      eval D' (Copy.memoryWith wb) (m + 1) (unroll x τ b es))
    rw [letIn_lit he (by omega)]
    exact .bind hσ (keeps_turn D n x _ b)
      (.withVar x _ (h m (by omega) _ _ _ (Cong.refl b _) (hσ.hide _)))
      fun _ => turns_unroll h hk hb hσ hes (m + 1) (by omega)

/-- The blocks that a loop unrolls to are its turns. -/
theorem unroll_turns {n m : Nat} {x : Name} {τ : Ty} {b : Expr}
    (h : Sim S B (eval D' (Copy.memoryWith wb) n) (eval D (Copy.memoryWith wb) m))
    (hb : b.exits false true = true) : ∀ {es : List Expr} {vs : List Value},
    Clear σ (unroll x τ b es).writes → Literals D' wb C es vs → ∀ j, j ≤ n + 1 →
      BelowOn σ (eval D' (Copy.memoryWith wb) j (unroll x τ b es))
        (turns wb (eval D (Copy.memoryWith wb) m) x b vs)
  | _, _, _, _, 0, _ => fun _ _ => trivial
  | _, _, _, .nil, _ + 1, _ => .refl _
  | _, _, _, .cons .., 1, _ => fun _ _ => trivial
  | e :: es, _ :: _, hσ, .cons he _ hw hes, j + 2, hj => by
    obtain ⟨h₁, h₂⟩ := Clear.append.1 hσ
    replace hσ : Clear σ b.writes := (Clear.append.1 h₁).2
    rw [turns_cons hb]
    show BelowOn σ (eval D' (Copy.memoryWith wb) (j + 1) (.letIn x τ e b) >>= fun _ =>
      eval D' (Copy.memoryWith wb) (j + 1) (unroll x τ b es)) _
    refine .bind (W := b.writes) (L := (Expr.letIn x τ e b).resizes) (P := fun _ => True) hσ ?_ ?_
      fun _ => unroll_turns h hb h₂ hes (j + 1) (by omega)
    · exact eval_keeps D' wb (j + 1) (.letIn x τ e b) _ _ (by simp [Expr.writes, hw])
        (List.Subset.refl _)
    · refine fun s hs => below_trans (below_letIn_lit he j x τ b s) ?_
      exact BelowOn.withVar x _ (fun s hs => below_trans
        (eval_mono D' (Copy.memoryWith wb) (show j ≤ n by omega) b s)
        (h _ _ _ (Cong.refl b _) (hσ.hide _) s hs)) s hs

/-! ## Folding and unfolding -/

/-- What runs after a static condition runs from the same state. -/
theorem after_static {α : Type} {n : Nat} {e : Expr} {v : Value} (he : Settles D wb σ e v C)
    {f : Value → Eval Copy.State α} {m : Eval Copy.State α} (hf : BelowOn σ (f v) m) :
    BelowOn σ (eval D (Copy.memoryWith wb) n e >>= f) m := fun s hs => by
  have h := eval_mono D (Copy.memoryWith wb) (Nat.le_add_right n C) e s
  rw [he (n + C) (by omega) s hs] at h
  show ((eval D (Copy.memoryWith wb) n e s).bind f).Below _
  rcases below_done h with ho | ho
  · rw [ho]; trivial
  · rw [ho]; exact hf s hs

theorem before_static {α : Type} {n : Nat} {e : Expr} {v : Value} (he : Settles D wb σ e v C)
    (hn : C ≤ n) {f : Value → Eval Copy.State α} {m : Eval Copy.State α} (hf : BelowOn σ m (f v)) :
    BelowOn σ m (eval D (Copy.memoryWith wb) n e >>= f) := fun s hs => by
  show (m s).Below ((eval D (Copy.memoryWith wb) n e s).bind f)
  rw [he n hn s hs]; exact hf s hs

theorem Takes.writes {v : Value} {arms : List Stilt.Arm} {xs : List Name} {us : List Value} {b : Expr}
    (h : Takes v arms xs us b) : b.writes ⊆ armsWrites arms := by
  induction h with
  | here => intro x hx; simp [armsWrites, hx]
  | next _ _ ih => intro x hx; simp [armsWrites, ih hx]

theorem writes_lets (b : Expr) : ∀ {xs : List Name} {es : List (Ty × Expr)},
    b.writes ⊆ (lets xs es b).writes
  | [], _ | _ :: _, [] => List.Subset.refl _
  | _ :: _, _ :: _ => (writes_lets b).trans (List.subset_append_right _ _)

/-- The body of the arm that a value takes, with the arm's names bound. -/
theorem below_arm {run run' : Expr → Eval Copy.State Value} (h : Sim S B run run') {b : Expr}
    {bs : List (Name × Value)} (hσ : Clear σ b.writes) :
    BelowOn σ (Eval.withVars (Copy.memoryWith wb) bs (run b))
      (Eval.withVars (Copy.memoryWith wb) bs (run' b)) :=
  .withVars bs (h _ _ _ (Cong.refl b _) (hσ.hide _))

/-- One more step of a program is a step of its folding. -/
theorem fold_step {n k m : Nat}
    (h : ∀ m, k ≤ m → Sim S B (eval D (Copy.memoryWith wb) n) (eval D' (Copy.memoryWith wb) m))
    (hk : C ≤ k) (hm : k + C + 3 ≤ m) {e e' : Expr} (hf : Fold D D' wb C σ e e')
    (hσ : Clear σ e.writes) :
    BelowOn σ (eval D (Copy.memoryWith wb) (n + 1) e) (eval D' (Copy.memoryWith wb) (m + 1) e') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  cases hf with
  | ifTrue hc _ =>
    obtain ⟨_, h₂⟩ := Clear.append.1 hσ
    rw [eval_letIt]
    show BelowOn σ ((eval D (Copy.memoryWith wb) n _ >>= Eval.asBool) >>= _) _
    rw [Eval.bind_assoc']
    exact after_static hc (h _ (by omega) _ _ _ (Cong.refl _ _) (Clear.append.1 h₂).1)
  | ifFalse hc _ =>
    obtain ⟨_, h₂⟩ := Clear.append.1 hσ
    rw [eval_letIt]
    show BelowOn σ ((eval D (Copy.memoryWith wb) n _ >>= Eval.asBool) >>= _) _
    rw [Eval.bind_assoc']
    exact after_static hc (h _ (by omega) _ _ _ (Cong.refl _ _) (Clear.append.1 h₂).2)
  | «for» he _ hes hl hb =>
    obtain ⟨_, h₂⟩ := Clear.append.1 hσ
    show BelowOn σ ((eval D (Copy.memoryWith wb) n _ >>= Eval.asList) >>= _) _
    rw [Eval.bind_assoc']
    exact after_static he (turns_unroll h hk hb h₂ hes _ (by omega))
  | @«match» e b τ v arms xs us es y he _ ht hes hl =>
    obtain ⟨_, h₂⟩ := Clear.append.1 hσ
    obtain ⟨hlen, hsel⟩ := select_takes (wb := wb) (run := eval D (Copy.memoryWith wb) n) ht
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show es.length ≤ m + 1 by omega)
    rw [eval_letIt, hj, eval_lets b (show C ≤ j by omega) hlen hes]
    refine after_static he ?_
    rw [hsel]
    exact below_arm (h j (by omega)) (h₂.mono ht.writes)

/-- One more step of a folding is a step of the program. -/
theorem unfold_step {n m : Nat}
    (h : Sim S B (eval D' (Copy.memoryWith wb) n) (eval D (Copy.memoryWith wb) m))
    (hm : C ≤ m) {e e' : Expr} (hf : Fold D D' wb C σ e' e) (hσ : Clear σ e.writes) :
    BelowOn σ (eval D' (Copy.memoryWith wb) (n + 1) e) (eval D (Copy.memoryWith wb) (m + 1) e') := by
  cases hf with
  | ifTrue hc _ | ifFalse hc _ =>
    obtain ⟨h₁, _⟩ := Clear.append.1 hσ
    show BelowOn σ _ ((eval D (Copy.memoryWith wb) m _ >>= Eval.asBool) >>= _)
    rw [Eval.bind_assoc']
    exact before_static hc hm fun s hs => below_trans (below_letIt D' n _ _ _ s)
      (h _ _ _ (Cong.refl _ _) h₁ s hs)
  | «for» he _ hes hl hb =>
    show BelowOn σ _ ((eval D (Copy.memoryWith wb) m _ >>= Eval.asList) >>= _)
    rw [Eval.bind_assoc']
    exact before_static he hm (unroll_turns h hb hσ hes _ (Nat.le_refl _))
  | @«match» e b τ v arms xs us es y he _ ht hes hl =>
    obtain ⟨h₁, _⟩ := Clear.append.1 hσ
    obtain ⟨hlen, hsel⟩ := select_takes (wb := wb) (run := eval D (Copy.memoryWith wb) m) ht
    refine before_static he hm ?_
    rw [hsel]
    exact fun s hs => below_trans (below_letIt D' n _ _ _ s)
      (below_trans (below_lets b (Nat.le_refl n) hlen hes s) (below_arm h (h₁.mono (writes_lets b)) s hs))

end

end Stilt.Staging
