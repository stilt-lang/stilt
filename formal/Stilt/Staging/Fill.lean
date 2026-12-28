import Stilt.Free

/-!
# Filling a template

A template or a quote, once its module is checked, is code whose splices are holes. The holes
are variables here, and `Expr.fill ρ t` puts the fragment `ρ` gives each hole in its place: the
expansion of a pattern macro's template, or of a procedural macro's quote (macros.expansion,
macros.splices). The names that the template binds are fresh in each expansion (macros.hygiene,
macros.quote-hygiene): `mark k x`, the name `x` of the expansion `k`, which no program can write
and which no other expansion has.

`fill_free` is hygiene over every form that binds: a variable is free in the expansion exactly
when the template uses it itself, or a fragment that the template uses does. So no binding of the
template captures a name of a fragment, and none of a fragment's names is lost.

A form (`Expr.form`) and a `when` block are left as they are, and hold no hole here.
-/

namespace Stilt.Staging

/-- The name `x` in the expansion `k`: a `#`, which no name of a program holds, for each
expansion before it and one more. -/
def mark (k : Nat) (x : Name) : Name := String.ofList (x.toList ++ List.replicate (k + 1) '#')

/-- What stands for each hole of a template. -/
abbrev Fragments := List (Name × Expr)

mutual

/-- `t` with each hole filled. -/
def fill (ρ : Fragments) : Expr → Expr
  | .var x => (ρ.lookup x).getD (.var x)
  | .move x => .move x
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .break => .break
  | .continue => .continue
  | .fnRef f tys rows => .fnRef f tys rows
  | .method t m τ => .method t m τ
  | .record R τs fields => .record R τs (fillFields ρ fields)
  | .variant T τs C es => .variant T τs C (fillAll ρ es)
  | .list τ es => .list τ (fillAll ρ es)
  | .op o es => .op o (fillAll ρ es)
  | .view es => .view (fillAll ρ es)
  | .field e f => .field (fill ρ e) f
  | .index e i => .index (fill ρ e) (fill ρ i)
  | .closure ps r η body => .closure ps r η (fill ρ body)
  | .call f args τ => .call (fill ρ f) (fillArgs ρ args) τ
  | .letIn x τ e body => .letIn x τ (fill ρ e) (fill ρ body)
  | .varIn x τ e body => .varIn x τ (fill ρ e) (fill ρ body)
  | .assign ⟨x, path⟩ e => .assign ⟨x, fillPath ρ path⟩ (fill ρ e)
  | .seq a b => .seq (fill ρ a) (fill ρ b)
  | .if c τ a b => .if (fill ρ c) τ (fill ρ a) (fill ρ b)
  | .match e τ arms => .match (fill ρ e) τ (fillArms ρ arms)
  | .for x τ e body => .for x τ (fill ρ e) (fill ρ body)
  | .raise e => .raise (fill ρ e)
  | .try e => .try (fill ρ e)
  | .form k e => .form k e
  | .tryCatch e E x h τ => .tryCatch (fill ρ e) E x (fill ρ h) τ
  | .while c body => .while (fill ρ c) (fill ρ body)
  | .loop body => .loop (fill ρ body)
  | .return e => .return (fill ρ e)
  | .perform op e => .perform op (fill ρ e)
  | .withH E c h b => .withH E c (fill ρ h) (fill ρ b)
  | .held ns hs body => .held ns hs body

def fillAll (ρ : Fragments) : List Expr → List Expr
  | [] => []
  | e :: es => fill ρ e :: fillAll ρ es

def fillFields (ρ : Fragments) : List (Name × Expr) → List (Name × Expr)
  | [] => []
  | (f, e) :: fields => (f, fill ρ e) :: fillFields ρ fields

def fillArgs (ρ : Fragments) : List Arg → List Arg
  | [] => []
  | .value e :: args => .value (fill ρ e) :: fillArgs ρ args
  | .inout ⟨x, path⟩ :: args => .inout ⟨x, fillPath ρ path⟩ :: fillArgs ρ args

def fillPath (ρ : Fragments) : List Projection → List Projection
  | [] => []
  | .field f :: path => .field f :: fillPath ρ path
  | .index i :: path => .index (fill ρ i) :: fillPath ρ path

def fillArms (ρ : Fragments) : List Stilt.Arm → List Stilt.Arm
  | [] => []
  | ⟨q, bs, g, b⟩ :: arms => ⟨q, bs, fillGuard ρ g, fill ρ b⟩ :: fillArms ρ arms

def fillGuard (ρ : Fragments) : Option Expr → Option Expr
  | none => none
  | some g => some (fill ρ g)

end

/-- A name that the template may bind: it is no hole, and no fragment uses it. -/
def own (ρ : Fragments) (x : Name) : Bool := ρ.all fun p => p.1 != x && !p.2.free x

mutual

/-- Whether each name that `t` binds is its own, and each hole stands for an expression. -/
def hygienic (ρ : Fragments) : Expr → Bool
  | .var _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. | .method .. => true
  | .move x => (ρ.lookup x).isNone
  | .record _ _ fields => fieldsHygienic ρ fields
  | .variant _ _ _ es | .list _ es | .op _ es | .view es => allHygienic ρ es
  | .field e _ | .raise e | .try e | .return e | .loop e | .perform _ e => hygienic ρ e
  | .index a b | .seq a b | .while a b | .withH _ _ a b => hygienic ρ a && hygienic ρ b
  | .closure ps _ _ body => ps.all (fun p => own ρ p.name) && hygienic ρ body
  | .call f args _ => hygienic ρ f && argsHygienic ρ args
  | .letIn x _ a b | .varIn x _ a b | .for x _ a b | .tryCatch a _ x b _ =>
    own ρ x && hygienic ρ a && hygienic ρ b
  | .assign ⟨x, path⟩ e => (ρ.lookup x).isNone && pathHygienic ρ path && hygienic ρ e
  | .if c _ a b => hygienic ρ c && hygienic ρ a && hygienic ρ b
  | .match e _ arms => hygienic ρ e && armsHygienic ρ arms
  | .form k e => ρ.all fun p => !(Expr.form k e).free p.1
  | .held ns hs b => ρ.all fun p => !(Expr.held ns hs b).free p.1

def allHygienic (ρ : Fragments) : List Expr → Bool
  | [] => true
  | e :: es => hygienic ρ e && allHygienic ρ es

def fieldsHygienic (ρ : Fragments) : List (Name × Expr) → Bool
  | [] => true
  | (_, e) :: fields => hygienic ρ e && fieldsHygienic ρ fields

def argsHygienic (ρ : Fragments) : List Arg → Bool
  | [] => true
  | .value e :: args => hygienic ρ e && argsHygienic ρ args
  | .inout ⟨x, path⟩ :: args => (ρ.lookup x).isNone && pathHygienic ρ path && argsHygienic ρ args

def pathHygienic (ρ : Fragments) : List Projection → Bool
  | [] => true
  | .field _ :: path => pathHygienic ρ path
  | .index i :: path => hygienic ρ i && pathHygienic ρ path

def armsHygienic (ρ : Fragments) : List Stilt.Arm → Bool
  | [] => true
  | ⟨_, bs, g, b⟩ :: arms =>
    bs.all (own ρ) && guardHygienic ρ g && hygienic ρ b && armsHygienic ρ arms

def guardHygienic (ρ : Fragments) : Option Expr → Bool
  | none => true
  | some g => hygienic ρ g

end

end Stilt.Staging
