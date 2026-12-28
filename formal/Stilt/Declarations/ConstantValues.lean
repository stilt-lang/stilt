import Stilt.Semantics
import Stilt.WellTyped

/-!
# What a read of a constant gives

A constant expression runs to what the checker computes for it (`Expr.IsConstant.eval_eq`,
declarations.constant-arithmetic). A read of a constant is the expression of its value (`ConstDecl`),
in which the constants it names are read the same way (`Decls.constExpr?`), so it runs to the value
that the checker computes for the constant (`Decls.WellFormed.const_eval`).
-/

namespace Stilt

/-! ## The computation is the run -/

section

variable {D : Decls} {env : Name → Except Fault Value} {α : Type} {F : Frames α} {fr : α} {w : World}

/-- With enough fuel, a run gives what a computation does and leaves the state as it is. -/
private def Runs {β : Type} (run : Nat → Eval (α × World) β) (x : Except Fault β) (s : α × World) : Prop :=
  ∃ N, ∀ n, N ≤ n → run n s = Eval.ofExcept x s

private theorem Runs.now {β : Type} {run : Nat → Eval (α × World) β} {x : Except Fault β}
    {s : α × World} (h : ∀ n, run (n + 1) s = Eval.ofExcept x s) : Runs run x s :=
  ⟨1, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact h n⟩

private theorem Runs.bind {β γ : Type} {run : Nat → Eval (α × World) β} {x : Except Fault β}
    {next : Nat → β → Eval (α × World) γ} {f : β → Except Fault γ} {s : α × World}
    (h : Runs run x s) (hn : ∀ b, x = .ok b → Runs (next · b) (f b) s) :
    Runs (fun n => run n >>= next n) (x >>= f) s := by
  obtain ⟨N, hN⟩ := h
  cases x with
  | error e =>
    refine ⟨N, fun n hle => ?_⟩
    show (run n s).bind (next n) = _
    rw [hN n hle]
    cases e <;> rfl
  | ok b =>
    obtain ⟨N', hN'⟩ := hn b rfl
    refine ⟨max N N', fun n hle => ?_⟩
    show (run n s).bind (next n) = _
    rw [hN n (Nat.le_trans (Nat.le_max_left ..) hle)]
    exact hN' n (Nat.le_trans (Nat.le_max_right ..) hle)

private theorem Runs.pure {β : Type} (b : β) (s : α × World) :
    Runs (fun _ => (Pure.pure b : Eval (α × World) β)) (.ok b) s := ⟨0, fun _ _ => rfl⟩

private theorem Runs.step {run : Nat → Eval (α × World) Value} {x : Except Fault Value} {e : Expr}
    {s : α × World} (h : Runs run x s) (he : ∀ n, eval D F.withWorld (n + 1) e s = run n s) :
    Runs (fun n => eval D F.withWorld n e) x s := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 N) hn)
  exact (he n).trans (hN n (Nat.le_of_succ_le_succ hn))

/-- The operation of a constant expression isn't one on the world. -/
private theorem Expr.IsConstant.not_world {o : Op} {es : List Expr} (h : Expr.IsConstant (.op o es)) :
    ∀ k, o ≠ .world k := by
  cases h with
  | operator ho => intro k hk; subst hk; cases ho
  | _ => intro k hk; cases hk

private theorem declare_eq (R : Name) (written : List (Name × Value)) :
    (Eval.declare D R written : Eval (α × World) Value) = Eval.ofExcept (D.recordOf R written) := by
  unfold Eval.declare Decls.recordOf
  cases D.record? R with
  | none => rfl
  | some r =>
    dsimp only
    split <;> rename_i h <;> rw [h] <;> rfl

mutual

private theorem Expr.IsConstant.runs : ∀ {e : Expr}, e.IsConstant →
    (∀ x, e.free x = true → F.read fr x [] = env x) →
    Runs (fun n => eval D F.withWorld n e) (e.constRun D env) (fr, w)
  | .int _, _, _ | .bool _, _, _ | .unit, _, _ => Runs.now fun _ => rfl
  | .var x, _, hx => Runs.now fun n => by
    show Eval.ofExcept (F.read fr x []) (fr, w) = _
    rw [hx x (by simp [Expr.free]), Expr.constRun]
  | .op o es, hc, hx => by
    have hes : ExprsConstant es := by cases hc <;> first | assumption | exact .nil | exact .cons ‹_› .nil
    refine Runs.step (Runs.bind (ExprsConstant.runs hes fun x h => hx x (by simpa [Expr.free] using h))
      (next := fun _ vs => Eval.world F.withWorld (o.run vs)) fun vs _ => ⟨0, fun n _ => ?_⟩) fun _ => rfl
    rw [Eval.world_of_ne F hc.not_world]
  | .list _ es, hc, hx => by
    have hes : ExprsConstant es := by cases hc; assumption
    refine Runs.step (x := exprsConstRun D env es >>= fun vs => .ok (.list vs))
      (Runs.bind (ExprsConstant.runs hes fun x h => hx x (by simpa [Expr.free] using h))
      (next := fun _ vs => Pure.pure (.list vs)) fun vs _ => Runs.pure _ _) fun _ => rfl
  | .variant T _ C es, hc, hx => by
    have hes : ExprsConstant es := by cases hc; assumption
    refine Runs.step (x := exprsConstRun D env es >>= fun vs => .ok (.variant T C vs))
      (Runs.bind (ExprsConstant.runs hes fun x h => hx x (by simpa [Expr.free] using h))
      (next := fun _ vs => Pure.pure (.variant T C vs)) fun vs _ => Runs.pure _ _) fun _ => rfl
  | .record R _ fields, hc, hx => by
    have hes : FieldsConstant fields := by cases hc; assumption
    refine Runs.step (Runs.bind (FieldsConstant.runs hes fun x h => hx x (by simpa [Expr.free] using h))
      (next := fun _ vs => Eval.declare D R vs) fun vs _ => ⟨0, fun n _ => ?_⟩) fun _ => rfl
    rw [declare_eq]

private theorem ExprsConstant.runs : ∀ {es : List Expr}, ExprsConstant es →
    (∀ x, exprsFree x es = true → F.read fr x [] = env x) →
    Runs (fun n => Eval.list (eval D F.withWorld n) es) (exprsConstRun D env es) (fr, w)
  | [], _, _ => Runs.pure _ _
  | e :: es, hc, hx => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    exact Runs.bind (he.runs fun x h => hx x (by simp [exprsFree, h])) fun v _ =>
      Runs.bind (hes.runs fun x h => hx x (by simp [exprsFree, h])) fun vs _ => Runs.pure _ _

private theorem FieldsConstant.runs : ∀ {fields : List (Name × Expr)}, FieldsConstant fields →
    (∀ x, fieldsFree x fields = true → F.read fr x [] = env x) →
    Runs (fun n => Eval.fields (eval D F.withWorld n) fields) (fieldsConstRun D env fields) (fr, w)
  | [], _, _ => Runs.pure _ _
  | (f, e) :: es, hc, hx => by
    have ⟨he, hes⟩ : e.IsConstant ∧ FieldsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    exact Runs.bind (he.runs fun x h => hx x (by simp [fieldsFree, h])) fun v _ =>
      Runs.bind (hes.runs fun x h => hx x (by simp [fieldsFree, h])) fun vs _ => Runs.pure _ _

end

/-- **The computation gives what a body gives** (declarations.constant-arithmetic). From a state
that gives each constant that the expression names its value, the expression runs to what the checker
computes for it: its value, which leaves the state as it was, or the panic. -/
theorem Expr.IsConstant.eval_eq {e : Expr} (hc : e.IsConstant)
    (hx : ∀ x, e.free x = true → F.read fr x [] = env x) (w : World) :
    ∃ N, ∀ n, N ≤ n → eval D F.withWorld n e (fr, w) = Eval.ofExcept (e.constRun D env) (fr, w) :=
  hc.runs hx

end

/-! ## A read of a constant -/

mutual

/-- A constant expression with each constant it names replaced by the expression that `env` gives. -/
def Expr.inlined (env : Name → Option Expr) : Expr → Expr
  | .var x => (env x).getD (.var x)
  | .op o es => .op o (exprsInlined env es)
  | .list τ es => .list τ (exprsInlined env es)
  | .variant T args C es => .variant T args C (exprsInlined env es)
  | .record R args fields => .record R args (fieldsInlined env fields)
  | e => e

def exprsInlined (env : Name → Option Expr) : List Expr → List Expr
  | [] => []
  | e :: es => e.inlined env :: exprsInlined env es

def fieldsInlined (env : Name → Option Expr) : List (Name × Expr) → List (Name × Expr)
  | [] => []
  | (f, e) :: fields => (f, e.inlined env) :: fieldsInlined env fields

end

/-- The expression that a read of the constant `C` is, among constants listed the latest first. -/
def constExprIn : List ConstDecl → Name → Option Expr
  | [], _ => none
  | c :: cs, C => if c.name = C then some (c.value.inlined (constExprIn cs)) else constExprIn cs C

/-- The expression that a read of the constant `C` of a program is. -/
def Decls.constExpr? (D : Decls) (C : Name) : Option Expr := constExprIn D.consts.reverse C

section

variable {D : Decls} {env : Name → Except Fault Value} {ex : Name → Option Expr}

/-- `ex` gives each name of `P` a constant expression without names, which computes to what `env`
gives. -/
private def Reads (D : Decls) (ex : Name → Option Expr) (env : Name → Except Fault Value) (P : Name → Prop) : Prop :=
  ∀ x, P x → ∃ e, ex x = some e ∧ e.IsConstant ∧ (∀ y, e.free y = false) ∧
    ∀ env₀, e.constRun D env₀ = env x

mutual

private theorem Expr.IsConstant.inlined : ∀ {e : Expr}, e.IsConstant → Reads D ex env (e.free · = true) →
    (e.inlined ex).IsConstant ∧ (∀ y, (e.inlined ex).free y = false) ∧
      ∀ env₀, (e.inlined ex).constRun D env₀ = e.constRun D env
  | .int _, _, _ => ⟨.int, fun _ => rfl, fun _ => rfl⟩
  | .bool _, _, _ => ⟨.bool, fun _ => rfl, fun _ => rfl⟩
  | .unit, _, _ => ⟨.unit, fun _ => rfl, fun _ => rfl⟩
  | .var x, _, hx => by
    obtain ⟨e, he, hc, hf, hr⟩ := hx x (by simp [Expr.free])
    simp only [Expr.inlined, he, Option.getD_some, Expr.constRun]
    exact ⟨hc, hf, hr⟩
  | .op o es, hc, hx => by
    have hes : ExprsConstant es := by cases hc <;> first | assumption | exact .nil | exact .cons ‹_› .nil
    obtain ⟨h₁, h₂, h₃⟩ := hes.inlined fun x h => hx x (by simpa [Expr.free] using h)
    refine ⟨?_, h₂, fun env₀ => by simp only [Expr.inlined, Expr.constRun, h₃]⟩
    cases hc with
    | str => exact .str
    | float => exact .float
    | neg h => cases h₁ with | cons h => exact .neg h
    | fneg h => cases h₁ with | cons h => exact .fneg h
    | operator ho => exact .operator ho h₁
    | tuple => exact .tuple h₁
  | .list _ es, hc, hx => by
    have hes : ExprsConstant es := by cases hc; assumption
    obtain ⟨h₁, h₂, h₃⟩ := hes.inlined fun x h => hx x (by simpa [Expr.free] using h)
    exact ⟨.list h₁, h₂, fun env₀ => by simp only [Expr.inlined, Expr.constRun, h₃]⟩
  | .variant _ _ _ es, hc, hx => by
    have hes : ExprsConstant es := by cases hc; assumption
    obtain ⟨h₁, h₂, h₃⟩ := hes.inlined fun x h => hx x (by simpa [Expr.free] using h)
    exact ⟨.variant h₁, h₂, fun env₀ => by simp only [Expr.inlined, Expr.constRun, h₃]⟩
  | .record _ _ fields, hc, hx => by
    have hes : FieldsConstant fields := by cases hc; assumption
    obtain ⟨h₁, h₂, h₃⟩ := hes.inlined fun x h => hx x (by simpa [Expr.free] using h)
    exact ⟨.record h₁, h₂, fun env₀ => by simp only [Expr.inlined, Expr.constRun, h₃]⟩

private theorem ExprsConstant.inlined : ∀ {es : List Expr}, ExprsConstant es →
    Reads D ex env (exprsFree · es = true) →
    ExprsConstant (exprsInlined ex es) ∧ (∀ y, exprsFree y (exprsInlined ex es) = false) ∧
      ∀ env₀, exprsConstRun D env₀ (exprsInlined ex es) = exprsConstRun D env es
  | [], _, _ => ⟨.nil, fun _ => rfl, fun _ => rfl⟩
  | e :: es, hc, hx => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    obtain ⟨h₁, h₂, h₃⟩ := he.inlined fun x h => hx x (by simp [exprsFree, h])
    obtain ⟨h₁', h₂', h₃'⟩ := hes.inlined fun x h => hx x (by simp [exprsFree, h])
    exact ⟨.cons h₁ h₁', fun y => by simp [exprsInlined, exprsFree, h₂, h₂'],
      fun env₀ => by simp only [exprsInlined, exprsConstRun, h₃, h₃']⟩

private theorem FieldsConstant.inlined : ∀ {fields : List (Name × Expr)}, FieldsConstant fields →
    Reads D ex env (fieldsFree · fields = true) →
    FieldsConstant (fieldsInlined ex fields) ∧ (∀ y, fieldsFree y (fieldsInlined ex fields) = false) ∧
      ∀ env₀, fieldsConstRun D env₀ (fieldsInlined ex fields) = fieldsConstRun D env fields
  | [], _, _ => ⟨.nil, fun _ => rfl, fun _ => rfl⟩
  | (_, e) :: es, hc, hx => by
    have ⟨he, hes⟩ : e.IsConstant ∧ FieldsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    obtain ⟨h₁, h₂, h₃⟩ := he.inlined fun x h => hx x (by simp [fieldsFree, h])
    obtain ⟨h₁', h₂', h₃'⟩ := hes.inlined fun x h => hx x (by simp [fieldsFree, h])
    exact ⟨.cons h₁ h₁', fun y => by simp [fieldsInlined, fieldsFree, h₂, h₂'],
      fun env₀ => by simp only [fieldsInlined, fieldsConstRun, h₃, h₃']⟩

end

variable {scope : RowScope} {Γ : Ctx} {fx : Effects}

mutual

/-- A typed constant expression names only constants in scope. -/
private theorem Expr.IsConstant.names_in_scope {x : Name} : ∀ {e : Expr} {σ : Ty}, e.IsConstant →
    HasType D scope Γ fx e σ → e.free x = true → ∃ b, Γ.lookup x = some b
  | .int _, _, _, _, h | .bool _, _, _, _, h | .unit, _, _, _, h => by simp [Expr.free] at h
  | .var y, _, _, ht, h => by
    cases ht with
    | var hl => simp only [Expr.free, beq_iff_eq] at h; exact ⟨_, h ▸ hl⟩
  | .op o es, _, hc, ht, h => by
    have hes : ExprsConstant es := by cases hc <;> first | assumption | exact .nil | exact .cons ‹_› .nil
    cases ht with
    | op _ ht => exact hes.names_in_scope ht (by simpa [Expr.free] using h)
  | .list _ es, _, hc, ht, h => by
    have hes : ExprsConstant es := by cases hc; assumption
    cases ht with
    | list _ ht => exact hes.names_in_scope ht (by simpa [Expr.free] using h)
  | .variant _ _ _ es, _, hc, ht, h => by
    have hes : ExprsConstant es := by cases hc; assumption
    cases ht with
    | variant _ _ _ _ ht => exact hes.names_in_scope ht (by simpa [Expr.free] using h)
  | .record _ _ fields, _, hc, ht, h => by
    have hes : FieldsConstant fields := by cases hc; assumption
    cases ht with
    | record _ _ _ _ ht => exact hes.names_in_scope ht (by simpa [Expr.free] using h)

private theorem ExprsConstant.names_in_scope {x : Name} : ∀ {es : List Expr} {τs : List Ty}, ExprsConstant es →
    ExprsFit D scope Γ fx es τs → exprsFree x es = true → ∃ b, Γ.lookup x = some b
  | [], _, _, _, h => by simp [exprsFree] at h
  | e :: es, _, hc, ht, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    simp only [exprsFree, Bool.or_eq_true] at h
    cases ht with
    | cons ht _ hts => exact h.elim (he.names_in_scope ht) (hes.names_in_scope hts)

private theorem FieldsConstant.names_in_scope {x : Name} : ∀ {fields : List (Name × Expr)} {declared : List (Name × Ty)},
    FieldsConstant fields → FieldsFit D scope Γ fx fields declared → fieldsFree x fields = true →
    ∃ b, Γ.lookup x = some b
  | [], _, _, _, h => by simp [fieldsFree] at h
  | (_, e) :: es, _, hc, ht, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ FieldsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    simp only [fieldsFree, Bool.or_eq_true] at h
    cases ht with
    | cons _ ht _ hts => exact h.elim (he.names_in_scope ht) (hes.names_in_scope hts)

end

end

/-! ## The constants of a well-formed program -/

/-- What `Decls.ConstsTyped` asks of constants listed the latest first. -/
def ConstsTypedIn (D : Decls) (cs : List ConstDecl) : Prop :=
  ∀ pre c post, cs.reverse = pre ++ c :: post → c.value.IsConstant ∧ c.type.WellFormed .closed ∧
    ∃ σ, HasType D .closed (constCtx pre) (Effects.body Row.pure .never) c.value σ ∧ Fits σ c.type

theorem ConstsTypedIn.tail {D : Decls} {c : ConstDecl} {cs : List ConstDecl} (h : ConstsTypedIn D (c :: cs)) :
    ConstsTypedIn D cs := fun pre c' post he => h pre c' (post ++ [c]) (by simp [he])

theorem ConstsTypedIn.head {D : Decls} {c : ConstDecl} {cs : List ConstDecl} (h : ConstsTypedIn D (c :: cs)) :
    c.value.IsConstant ∧ ∃ σ, HasType D .closed (constCtx cs.reverse) (Effects.body Row.pure .never) c.value σ ∧
      Fits σ c.type := by
  obtain ⟨h₁, -, h₂⟩ := h cs.reverse c [] (by simp)
  exact ⟨h₁, h₂⟩

theorem Decls.ConstsTyped.typedIn {D : Decls} (h : D.ConstsTyped) : ConstsTypedIn D D.consts.reverse :=
  fun pre c post he => h pre c post (by rw [← he, List.reverse_reverse])

theorem lookup_constCtx {cs : List ConstDecl} {x : Name} {b : Binding}
    (h : (constCtx cs.reverse).lookup x = some b) : ∃ c ∈ cs, c.name = x := by
  simp only [constCtx, List.reverse_reverse, Ctx.lookup] at h
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 h
  have : (x, b) ∈ cs.map fun c => (c.name, (⟨c.type, false⟩ : Binding)) := by rw [he]; simp
  obtain ⟨c, hc, he⟩ := List.mem_map.1 this
  exact ⟨c, hc, congrArg Prod.fst he⟩

theorem constsWithoutValue_cons {D : Decls} {c : ConstDecl} {cs : List ConstDecl}
    (h : constsWithoutValue D (c :: cs) = []) :
    c.value.withoutValue? D (constRunIn D cs) false = none ∧ constsWithoutValue D cs = [] := by
  obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 h
  refine ⟨?_, h₂⟩
  cases hw : c.value.withoutValue? D (constRunIn D cs) false with
  | none => rfl
  | some => simp [hw] at h₁

private theorem constExprIn_reads {D : Decls} : ∀ {cs : List ConstDecl}, ConstsTypedIn D cs →
    constsWithoutValue D cs = [] → Reads D (constExprIn cs) (constRunIn D cs) fun x => ∃ c ∈ cs, c.name = x
  | [], _, _ => fun _ h => by obtain ⟨_, h, _⟩ := h; cases h
  | c :: cs, ht, hv => fun x hx => by
    obtain ⟨hw, hv⟩ := constsWithoutValue_cons hv
    obtain ⟨hc, σ, hty, -⟩ := ht.head
    have ih := constExprIn_reads ht.tail hv
    by_cases he : c.name = x
    · have := hc.inlined (D := D) (ex := constExprIn cs) (env := constRunIn D cs) fun y hy => by
        obtain ⟨b, hb⟩ := hc.names_in_scope hty hy
        exact ih y (lookup_constCtx hb)
      refine ⟨_, by rw [constExprIn, ite_eq_left he], this.1, this.2.1, fun env₀ => ?_⟩
      rw [constRunIn, ite_eq_left he, hw]
      exact this.2.2 env₀
    · obtain ⟨c', hc', hn⟩ := hx
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact absurd hn he
      · obtain ⟨e, h⟩ := ih x ⟨c', hc', hn⟩
        exact ⟨e, by rw [constExprIn, constRunIn, ite_eq_right he, ite_eq_right he]; exact h⟩

private theorem constRunIn_panics {D : Decls} : ∀ {cs : List ConstDecl}, ConstsTypedIn D cs → ∀ {x k},
    constRunIn D cs x = .error (.panic k) → k = .overflow
  | [], _, _, _, h => by cases h
  | c :: cs, ht, x, k, h => by
    rw [constRunIn] at h
    split at h
    · split at h
      · cases h
      · rename_i hw
        exact ht.head.1.panics_only (fun _ _ => constRunIn_panics ht.tail) (by simpa using hw) h
    · exact constRunIn_panics ht.tail h

/-- **What a constant computes to is what a read of it gives** (declarations.constant-arithmetic and
declarations.constant-evaluation). A read of a constant is an expression without names, which runs,
from every state and with enough fuel, to what the checker computes for the constant, and leaves the
state as it was. Where that is a panic, it is the overflow of a unary `-` that is in no operand of an
integer operator. -/
theorem Decls.WellFormed.const_eval {D : Decls} (hD : D.WellFormed) {c : ConstDecl}
    (hc : c ∈ D.consts) : ∃ e, D.constExpr? c.name = some e ∧ (∀ x, e.free x = false) ∧
      (∀ {α : Type} (F : Frames α) (s : α × World), ∃ N, ∀ n, N ≤ n →
        eval D F.withWorld n e s = Eval.ofExcept (D.constRun c.name) s) ∧
      ∀ k, D.constRun c.name = .error (.panic k) → k = .overflow := by
  obtain ⟨e, he, hcst, hf, hr⟩ := constExprIn_reads hD.consts.typedIn hD.constValues c.name ⟨c, List.mem_reverse.2 hc, rfl⟩
  refine ⟨e, he, hf, fun F s => ?_, fun k => constRunIn_panics hD.consts.typedIn⟩
  obtain ⟨N, hN⟩ := hcst.eval_eq (D := D) (env := fun _ => .error .stuck) (F := F) (fr := s.1)
    (fun x hx => by rw [hf] at hx; cases hx) s.2
  exact ⟨N, fun n hn => by rw [hN n hn, hr]; rfl⟩

end Stilt
