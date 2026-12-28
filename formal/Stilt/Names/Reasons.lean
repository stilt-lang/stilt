/-!
# A catch-all that forgets its error

An arm of a `catch` that matches every error must raise, use the error, or say why it doesn't
(W0501, effects.catch-alls-need-reason). This file proves that the rule finds what it is for:
an arm that W0501 warns of gives the same result whatever error was caught (`forgets`), so the
error is lost there, and an arm that raises hides no error, whichever it is (`raises_on`). A use
through a later binding of the same name isn't one: `let e = 1; e` mentions `e`, and forgets the
error all the same (`shadowed_forgets`). An arm that uses its error can still forget it, as
`e - e` does, so the warning is of no more than what the text shows (`used_may_forget`).

The language has integers, `let`, closures that are called at once, and `raise`.
-/

namespace Stilt.Names.Reasons

inductive Expr where
  | var (x : String)
  | lit (k : Int)
  | sub (a b : Expr)
  | bind (x : String) (value body : Expr)
  | raise (e : Expr)
  deriving DecidableEq, Repr

/-- A value, or the error that a raise leaves with. A name that nothing binds, which no checked
program has, is an error of its own. -/
def eval (env : String → Int) : Expr → Except Int Int
  | .var x => .ok (env x)
  | .lit k => .ok k
  | .sub a b => do let x ← eval env a; let y ← eval env b; pure (x - y)
  | .bind x v b => do let k ← eval env v; eval (fun y => if y = x then k else env y) b
  | .raise e => do let k ← eval env e; throw k

/-- Whether `e` uses the `x` bound around it, and not a later one of its name. -/
def Expr.uses (x : String) : Expr → Bool
  | .var y => y == x
  | .lit _ => false
  | .sub a b => a.uses x || b.uses x
  | .bind y v b => v.uses x || (y != x && b.uses x)
  | .raise e => e.uses x

/-- Whether a body is a `raise`, or a block whose final expression is one. -/
def Expr.raises : Expr → Bool
  | .raise _ => true
  | .bind _ _ b => b.raises
  | _ => false

/-- A catch-all: its name, `none` for `_`, its reason and its body. -/
structure Arm where
  name : Option String
  because : Option String
  body : Expr
  deriving DecidableEq, Repr

/-- What an arm gives when it catches the error `e`. -/
def Arm.run (env : String → Int) (a : Arm) (e : Int) : Except Int Int :=
  match a.name with
  | none => eval env a.body
  | some x => eval (fun y => if y = x then e else env y) a.body

def Arm.uses (a : Arm) : Bool :=
  match a.name with
  | none => false
  | some x => a.body.uses x

/-- W0501: neither a raise, a use of its error nor a reason (effects.catch-alls-need-reason). -/
def Arm.warned (a : Arm) : Bool := !a.body.raises && !a.uses && a.because.isNone

/-- An expression reads the names that it uses, and no other. -/
theorem eval_agree {e : Expr} {env env' : String → Int}
    (h : ∀ x, e.uses x = true → env x = env' x) : eval env e = eval env' e := by
  induction e generalizing env env' with
  | var x => simp [eval, h x (by simp [Expr.uses])]
  | lit k => rfl
  | sub a b iha ihb =>
      simp only [eval]
      rw [iha fun x hx => h x (by simp [Expr.uses, hx]),
        ihb fun x hx => h x (by simp [Expr.uses, hx])]
  | bind x v b ihv ihb =>
      simp only [eval]
      rw [ihv fun y hy => h y (by simp [Expr.uses, hy])]
      congr 1
      funext k
      refine ihb fun y hy => ?_
      by_cases e : y = x
      · simp [e]
      · simp [e, h y (by simp [Expr.uses, hy, Ne.symm e])]
  | raise e ih =>
      simp only [eval]
      rw [ih fun x hx => h x (by simpa [Expr.uses] using hx)]

/-- An arm that W0501 warns of gives the same for every error, so what the error was is lost
there, with no reason given (effects.catch-alls-need-reason).

Missing from effects.catch-alls-need-reason: a use inside a closure or an interpolation, and
that an arm that never matches gets W0301 instead. -/
theorem forgets {a : Arm} (h : a.warned = true) (env : String → Int) (e e' : Int) :
    a.run env e = a.run env e' := by
  unfold Arm.warned Arm.uses at h
  unfold Arm.run
  cases hn : a.name with
  | none => rfl
  | some x =>
      simp only [hn, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine eval_agree fun y hy => ?_
      by_cases hxy : y = x
      · rw [hxy, h.1.2] at hy; cases hy
      · simp [hxy]

/-- An arm that raises never gives a value: no error becomes a result there. -/
theorem raises_on {e : Expr} (h : e.raises = true) (env : String → Int) (v : Int) :
    eval env e ≠ .ok v := by
  induction e generalizing env with
  | raise e _ =>
      intro he
      simp only [eval] at he
      cases hk : eval env e <;> rw [hk] at he <;> cases he
  | bind x w b _ ihb =>
      intro he
      simp only [eval] at he
      cases hk : eval env w with
      | error k => rw [hk] at he; cases he
      | ok k => rw [hk] at he; exact ihb h _ he
  | _ => cases h

/-- `catch e => { let e = 1; e }` mentions `e`, and is warned of; to count the mention as a use
would let it lose every error with no reason. -/
theorem shadowed_forgets :
    let a : Arm := ⟨some "e", none, .bind "e" (.lit 1) (.var "e")⟩
    a.warned = true ∧ ∀ env e, a.run env e = .ok 1 := by
  refine ⟨by decide, fun env e => rfl⟩

/-- `catch e => e - e` uses its error and gives 0 for each: the rule is on the text, and lets it
be. -/
theorem used_may_forget :
    let a : Arm := ⟨some "e", none, .sub (.var "e") (.var "e")⟩
    a.warned = false ∧ ∀ env e, a.run env e = .ok 0 := by
  refine ⟨by decide, fun env e => ?_⟩
  simp [Arm.run, eval, bind, Except.bind, pure, Except.pure]

/-- `catch _ => 8080` is warned of, and `catch _ because "old configs omit the port" => 8080`,
`catch e => e` and `catch _ => raise 1` aren't. -/
example :
    [(⟨none, none, .lit 8080⟩ : Arm), ⟨none, some "old configs omit the port", .lit 8080⟩,
      ⟨some "e", none, .var "e"⟩, ⟨none, none, .raise (.lit 1)⟩].map Arm.warned =
      [true, false, false, false] := by decide

end Stilt.Names.Reasons
