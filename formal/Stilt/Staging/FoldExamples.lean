import Stilt.Staging.FoldedProgram
import Stilt.Check.DeclsProgram
import Stilt.Check.Expr

/-!
# Staged code folded, and code that isn't static

`shown` is `comptime for i in [0, 1] { comptime if i == 1 { println("one") } else { println("other") } }`.
A build unrolls the loop, then keeps one branch in each turn, whose `i` it knows, and is left with
two prints (`shown_folds`), so the program prints what it printed, and each program on the way is well
typed (`folded_typed`). Below are expressions that aren't static (meta.not-static).
-/

namespace Stilt.Staging.FoldExamples

private def say (s : String) : Expr := .op (.world (.write false true)) [.op (.str s) []]

private def isOne : Expr := .op (.compare .eq .i64) [.var "i", .int 1]

/-- What each turn of the loop does. -/
private def turn : Expr := .if isOne .unit (say "one") (say "other")

private def program (main : Expr) : Program :=
  ⟨⟨[], [], [], [], [], [], [], []⟩, main, { Row.pure with io := true }, {}, {}⟩

private def elements : Expr := .list .i64 [.int 0, .int 1]

private def shown : Program := program (.for "i" .i64 elements turn)

/-- The loop with its turns written out. -/
private def unrolled : Expr := unroll "i" .i64 turn [.int 0, .int 1]

/-- What stays of them. -/
private def kept (n : Int) (e : Expr) : Expr := .letIn "i" .i64 (.int n) (.letIn "r" .unit e (.var "r"))

private def folded : Expr := .seq (kept 0 (say "other")) (.seq (kept 1 (say "one")) .unit)

variable {wb : WriteBack}

private theorem no_fns {D : Decls} : BlindFns D [] := fun _ _ h => by cases h

private theorem fixed_int (n : Int) : Fixed (.int n) := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem fixed_isOne : Fixed isOne := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem fixed_elements : Fixed elements := ⟨fun _ => rfl, fun _ => rfl⟩

/-- `i == 1` is static where `i` is known. -/
private theorem static_isOne {D : Decls} (n : Int) (b : Bool) (h : decide (n = 1) = b) :
    Static D [] wb [("i", .int n)] isOne (.bool b) :=
  .op rfl (.cons (.var rfl) (.cons .int .nil)) (by subst h; rfl)

private theorem elements_lift : LiftsAll [.int 0, .int 1] [.i64, .i64] [.int 0, .int 1] :=
  .cons (.int (by decide)) (.cons (.int (by decide)) .nil)

private theorem int_fits {D : Decls} (n : Int) (h : IntTy.i64.Contains n) : FitsAnywhere D .closed (.int n) .i64 :=
  fun _ _ => ⟨.i64, .int h, .refl _⟩

private theorem mem_elements {e : Expr} (h : e ∈ [Expr.int 0, .int 1]) : e = .int 0 ∨ e = .int 1 := by
  simpa using h

/-- The first folding writes the turns of the loop out. -/
private theorem unrolls : ∃ C, TFolding FnDecl.scope wb C (fun _ => unrolled) shown := by
  obtain ⟨k, hk⟩ := Static.settles no_fns
    (show Static shown.decls [] wb [] elements (.list [.int 0, .int 1]) from
      .list (.cons .int (.cons .int .nil)))
  obtain ⟨j, hj⟩ := elements_lift.literals (D := (shown.mapBodies fun _ => unrolled).decls) (wb := wb)
    fun τ hτ => by
      have : τ = .i64 := by simpa using hτ
      subst this
      exact ⟨fun _ h => (by cases h), Ty.concrete_of_check rfl⟩
  refine ⟨k + j + 2, fun d hd => (by cases hd), .base (.for (.for (hk.mono (by omega)) fixed_elements
    (hj.mono (by omega)) (by simp) rfl) rfl (fun e he => ?_) fun e he N => ?_)⟩
  · rcases mem_elements he with rfl | rfl
    · exact int_fits 0 (by decide)
    · exact int_fits 1 (by decide)
  · rcases mem_elements he with rfl | rfl <;> rfl

/-- The second one keeps the branch that each turn takes. -/
private theorem keeps : ∃ C, TFolding FnDecl.scope wb C (fun _ => folded) (program unrolled) := by
  obtain ⟨k, hk⟩ := Static.settles no_fns (static_isOne (D := (program unrolled).decls) (wb := wb) 0 false rfl)
  obtain ⟨j, hj⟩ := Static.settles no_fns (static_isOne (D := (program unrolled).decls) (wb := wb) 1 true rfl)
  have lit : ∀ n : Int, KnownInit (program unrolled).decls wb (k + j + 1) [] (.int n) (.int n) := fun n =>
    ⟨fun m hm s _ => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega); rfl, fixed_int n⟩
  exact ⟨k + j + 1, fun d hd => (by cases hd),
    .seq (.letKnown (lit 0) (Cong.refl _ _) (by decide) (by decide)
        (.base (.if (.ifFalse (hk.mono (by omega)) fixed_isOne))))
      (.seq (.letKnown (lit 1) (Cong.refl _ _) (by decide) (by decide)
        (.base (.if (.ifTrue (hj.mono (by omega)) fixed_isOne)))) (.leaf rfl))⟩

/-- A program without functions declares none of those that the forms of iterators name. -/
private theorem keepsStd (e : Expr) (f : Expr → Expr) :
    KeepsStd (program e).decls ((program e).mapBodies f).decls :=
  ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

private theorem shown_tfolds : TFolds wb shown (program folded) :=
  let ⟨_, h⟩ := unrolls
  let ⟨_, h'⟩ := keeps
  .step h (keepsStd _ _) (.step h' (keepsStd _ _) .refl)

/-- **A `comptime for` whose turns test its variable is left with what each turn does**: the
variable is static in the body, so the `comptime if` folds in each turn (meta.staged-loops). -/
theorem shown_folds : Folds wb shown (program folded) := shown_tfolds.folds

/-- The program that a build is left with is well typed, since the one that was written is. -/
theorem folded_typed : (program folded).WellTyped :=
  (shown_tfolds (wb := .leftToRight)).wellTyped (Program.wellTyped_of_checkWith (checker := Check.exprChecker) (by decide +kernel))

/-- The folded program prints the same lines. -/
example : (shown.runCopy 40).shows = ((program folded).runCopy 40).shows ∧
    ((program folded).runCopy 40).shows.1 = .returned .unit := ⟨rfl, rfl⟩

/-! ## What isn't static -/

/-- A variable that no staged form binds, as a parameter or a `var`, isn't static
(meta.not-static). -/
theorem variable_not_static {D : Decls} {F : List Name} {v : Value} : ¬Static D F wb [] (.var "n") v := by
  intro h; cases h with | var h => cases h

/-- A call through a function value. -/
example {D : Decls} {F : List Name} {v : Value} {τ : Ty} :
    ¬Static D F wb [] (.call (.var "f") [] τ) v := by
  intro h
  generalize he : Expr.call (.var "f") [] τ = e at h
  cases h with
  | call hc _ _ _ =>
    injection he with he _ _
    subst he
    have := hc ([], World.start "")
    cases this
  | _ => cases he

/-- A closure literal, a block and an `if` without `comptime` aren't static: each is reported
whole (meta.not-static). -/
theorem forms_not_static {D : Decls} {F : List Name} {σ : Known} {v : Value} {ps : List Param} {τ : Ty}
    {ρ : Row} {a b c : Expr} : ¬Static D F wb σ (.closure ps τ ρ b) v ∧ ¬Static D F wb σ (.seq a b) v ∧
      ¬Static D F wb σ (.if c τ a b) v :=
  ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

/-- `1 / 0` is a static expression whose evaluation panics: it has no value, so a folding leaves
it where it is, and the panic happens if the run reaches it (meta.erasure). -/
example {D : Decls} {F : List Name} {σ : Known} {v : Value} :
    ¬Static D F wb σ (.op (.arith .div .i64) [.int 1, .int 0]) v := by
  intro h
  cases h with
  | op _ hs h =>
    cases hs with
    | cons h₁ hs =>
      cases hs with
      | cons h₂ hs => cases hs; cases h₁; cases h₂; cases h

end Stilt.Staging.FoldExamples
