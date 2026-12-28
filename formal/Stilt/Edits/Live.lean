import Stilt.Syntax.Types

/-!
# A program whose code changes while it runs

A language of its own, small enough to say what an edit of a running program does and large enough
for what the edit may break: records, functions, members and trait impls, constants, closures, and
variables that loops assign. Its evaluator reads the code of a function at each call, from the
program in force at that moment (run.patches), so an edit may fall between any two steps.

`Stilt.Edits.Sound` proves that such a run never goes wrong while each edit keeps what running code
relies on, and `Stilt.Edits.Again` puts the edits together: which are patched, and which start the
program again. This language is apart from the calculus of `Stilt.Semantics`, whose declarations
don't change during a run.
-/

namespace Stilt.Edits.Live

/-- The types: `named R` is the record type `R`, which holds one value, a pair for several. -/
inductive Ty where
  | int
  | bool
  | unit
  | pair (a b : Ty)
  | named (R : Name)
  | fn (arg res : Ty)
  deriving DecidableEq, Repr

/-- What a call names: a function, a member of an `impl` block, or one of a trait's impl for a
type. -/
inductive Callee where
  | fn (f : Name)
  | member (type f : Name)
  | impl (trait type f : Name)
  deriving DecidableEq, Repr

/-- A closure's place: the function whose code holds its literal, and which of its closures it
is. -/
abbrev Place := Callee × Nat

/-- Expressions. A closure literal writes what it captures, in order, with the types. -/
inductive Expr where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | var (x : Name)
  | letIn (x : Name) (e body : Expr)
  | assign (x : Name) (e : Expr)
  | seq (a b : Expr)
  | ite (c a b : Expr)
  | while (c body : Expr)
  | add (a b : Expr)
  | lt (a b : Expr)
  | pair (a b : Expr)
  | fst (e : Expr)
  | snd (e : Expr)
  | wrap (R : Name) (e : Expr)
  | field (R : Name) (e : Expr)
  | const (c : Name)
  | fnRef (k : Callee)
  | call (k : Callee) (e : Expr)
  | closure (place : Place) (caps : List (Name × Ty)) (param : Name) (arg res : Ty) (body : Expr)
  | app (f e : Expr)
  | print (e : Expr)
  deriving DecidableEq, Repr

/-- The code of a closure. -/
structure Lambda where
  place : Place
  caps : List (Name × Ty)
  param : Name
  arg : Ty
  res : Ty
  body : Expr
  deriving DecidableEq, Repr

/-- The closures that an expression writes, at any depth. -/
def Expr.closures : Expr → List Lambda
  | .int _ | .bool _ | .unit | .var _ | .const _ | .fnRef _ => []
  | .letIn _ a b | .seq a b | .while a b | .add a b | .lt a b | .pair a b | .app a b =>
    a.closures ++ b.closures
  | .ite a b c => a.closures ++ b.closures ++ c.closures
  | .assign _ e | .fst e | .snd e | .wrap _ e | .field _ e | .call _ e | .print e => e.closures
  | .closure place caps param arg res body => ⟨place, caps, param, arg, res, body⟩ :: body.closures

/-- A function: its parameter, its signature and its body. -/
structure Fn where
  param : Name
  arg : Ty
  res : Ty
  body : Expr
  deriving DecidableEq, Repr

/-- A constant: its type and its value. -/
structure Const where
  type : Ty
  value : Expr
  deriving DecidableEq, Repr

/-- A program: what each record type holds, its functions and its constants. -/
structure Prog where
  types : List (Name × Ty) := []
  fns : List (Callee × Fn) := []
  consts : List (Name × Const) := []
  deriving DecidableEq, Repr

namespace Prog

def type? (P : Prog) (R : Name) : Option Ty := P.types.lookup R
def fn? (P : Prog) (k : Callee) : Option Fn := P.fns.lookup k
def const? (P : Prog) (c : Name) : Option Const := P.consts.lookup c

/-- The closure at a place of the program's code. -/
def closureAt (P : Prog) (p : Place) : Option Lambda :=
  (P.fns.flatMap fun f => f.2.body.closures).find? fun l => l.place = p

end Prog

/-! ## Typing -/

abbrev Ctx := List (Name × Ty)

/-- `HasTy P Γ e τ`: the program `P` gives `e` the type `τ` where the variables have the types
`Γ`. A closure's body sees its parameter and what it captures. -/
inductive HasTy (P : Prog) : Ctx → Expr → Ty → Prop
  | int {Γ n} : HasTy P Γ (.int n) .int
  | bool {Γ b} : HasTy P Γ (.bool b) .bool
  | unit {Γ} : HasTy P Γ .unit .unit
  | var {Γ x τ} : Γ.lookup x = some τ → HasTy P Γ (.var x) τ
  | letIn {Γ x e b σ τ} : HasTy P Γ e σ → HasTy P ((x, σ) :: Γ) b τ → HasTy P Γ (.letIn x e b) τ
  | assign {Γ x e τ} : Γ.lookup x = some τ → HasTy P Γ e τ → HasTy P Γ (.assign x e) .unit
  | seq {Γ a b σ τ} : HasTy P Γ a σ → HasTy P Γ b τ → HasTy P Γ (.seq a b) τ
  | ite {Γ c a b τ} : HasTy P Γ c .bool → HasTy P Γ a τ → HasTy P Γ b τ → HasTy P Γ (.ite c a b) τ
  | while {Γ c b σ} : HasTy P Γ c .bool → HasTy P Γ b σ → HasTy P Γ (.while c b) .unit
  | add {Γ a b} : HasTy P Γ a .int → HasTy P Γ b .int → HasTy P Γ (.add a b) .int
  | lt {Γ a b} : HasTy P Γ a .int → HasTy P Γ b .int → HasTy P Γ (.lt a b) .bool
  | pair {Γ a b σ τ} : HasTy P Γ a σ → HasTy P Γ b τ → HasTy P Γ (.pair a b) (.pair σ τ)
  | fst {Γ e σ τ} : HasTy P Γ e (.pair σ τ) → HasTy P Γ (.fst e) σ
  | snd {Γ e σ τ} : HasTy P Γ e (.pair σ τ) → HasTy P Γ (.snd e) τ
  | wrap {Γ R e τ} : P.type? R = some τ → HasTy P Γ e τ → HasTy P Γ (.wrap R e) (.named R)
  | field {Γ R e τ} : P.type? R = some τ → HasTy P Γ e (.named R) → HasTy P Γ (.field R e) τ
  | const {Γ c d} : P.const? c = some d → HasTy P Γ (.const c) d.type
  | fnRef {Γ k f} : P.fn? k = some f → HasTy P Γ (.fnRef k) (.fn f.arg f.res)
  | call {Γ k f e} : P.fn? k = some f → HasTy P Γ e f.arg → HasTy P Γ (.call k e) f.res
  | closure {Γ place caps x a r body} : (∀ c ∈ caps, Γ.lookup c.1 = some c.2) →
      HasTy P ((x, a) :: caps) body r → HasTy P Γ (.closure place caps x a r body) (.fn a r)
  | app {Γ f e a r} : HasTy P Γ f (.fn a r) → HasTy P Γ e a → HasTy P Γ (.app f e) r
  | print {Γ e} : HasTy P Γ e .int → HasTy P Γ (.print e) .unit

/-- The body of a closure has its result's type, given its parameter and what it captures. -/
def Lambda.HasTy (P : Prog) (l : Lambda) : Prop :=
  Live.HasTy P ((l.param, l.arg) :: l.caps) l.body l.res

/-- A program without errors: each body has the type that its signature gives it, and each
constant's value the type that it declares. -/
structure Prog.Checks (P : Prog) : Prop where
  fns : ∀ k f, P.fn? k = some f → HasTy P [(f.param, f.arg)] f.body f.res
  consts : ∀ c d, P.const? c = some d → HasTy P [] d.value d.type
  /-- A closure of the program's code is one of a function that calls reach. -/
  reached : ∀ k f, (k, f) ∈ P.fns → P.fn? k = some f

/-- `main`, which takes nothing and gives nothing. -/
def mainKey : Callee := .fn "main"

/-- The program has its `main`. -/
def Prog.HasMain (P : Prog) : Prop :=
  match P.fn? mainKey with
  | some f => f.arg = .unit ∧ f.res = .unit
  | none => False

instance (P : Prog) : Decidable P.HasMain := by
  unfold Prog.HasMain
  split <;> infer_instance

/-! ## Running -/

/-- Values. A closure holds the code that it was made with and the values that it captured. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | pair (a b : Val)
  | wrap (R : Name) (v : Val)
  | fnRef (k : Callee)
  | clos (l : Lambda) (vals : List Val)

abbrev Env := List (Name × Val)

/-- What a run holds outside its variables: how many steps it has made, what it has written, and
the constants that it has read, each with its value. -/
structure State where
  now : Nat := 0
  out : List Int := []
  consts : List (Name × Val) := []

/-- A program that is edited while it runs: the program in force at each moment, and the moment of
the edit that starts it again, if one does. -/
structure Live where
  code : Nat → Prog
  stop : Option Nat := none

/-- How evaluation ends. A run that an edit starts again **stops** where it is. -/
inductive Res where
  | done (v : Val) (ρ : Env) (s : State)
  | stopped (s : State)
  | outOfFuel
  | stuck

def Res.bind : Res → (Val → Env → State → Res) → Res
  | .done v ρ s, f => f v ρ s
  | .stopped s, _ => .stopped s
  | .outOfFuel, _ => .outOfFuel
  | .stuck, _ => .stuck

/-- The variable takes the value, where it is bound last. -/
def Env.set (x : Name) (v : Val) : Env → Env
  | [] => []
  | (y, w) :: ρ => if x = y then (y, v) :: ρ else (y, w) :: Env.set x v ρ

/-- The two capture variables of the same types, in the same order, and have the same function
type. -/
def Lambda.Fits (l' l : Lambda) : Prop :=
  l'.caps.map Prod.snd = l.caps.map Prod.snd ∧ l'.arg = l.arg ∧ l'.res = l.res

instance (l' l : Lambda) : Decidable (l'.Fits l) := by unfold Lambda.Fits; infer_instance

/-- **The code that a call of a closure runs** (run.closures-across-edits): that of the closure at
the same place of the program in force, when it fits, and otherwise the code that the closure was
made with. -/
def renew (P : Prog) (l : Lambda) : Lambda :=
  match P.closureAt l.place with
  | some l' => if l'.Fits l then l' else l
  | none => l

/-- The variables of a closure's body: its parameter, and what it captures under the names of the
code that runs. -/
def Lambda.env (l : Lambda) (v : Val) (vals : List Val) : Env :=
  (l.param, v) :: (l.caps.map Prod.fst).zip vals

/-- The body that a call of `f` on `v` runs with its variables, in the program in force: a
function's own latest code, or a closure's. -/
def Val.body? (P : Prog) (f v : Val) : Option (Env × Expr) :=
  match f with
  | .fnRef k => (P.fn? k).map fun d => ([(d.param, v)], d.body)
  | .clos l vals => let l := renew P l; some (l.env v vals, l.body)
  | _ => none

/-- **A run whose code changes** (run.patches). Each step looks whether an edit has started the
program again, and is one moment. A call runs the body that the program in force at that moment
gives the function, whatever program the caller's code is from, and nothing else reads the
program but the first read of a constant, whose value the run then keeps. -/
def eval (L : Live) : Nat → Env → State → Expr → Res
  | 0, _, _, _ => .outOfFuel
  | n + 1, ρ, s₀, e =>
    if L.stop.any (· ≤ s₀.now) then .stopped s₀ else
    let s := { s₀ with now := s₀.now + 1 }
    let enter (f v : Val) (ρ : Env) (s : State) : Res :=
      match f.body? (L.code s.now) v with
      | some (ρ', body) => (eval L n ρ' s body).bind fun w _ s => .done w ρ s
      | none => .stuck
    match e with
    | .int k => .done (.int k) ρ s
    | .bool b => .done (.bool b) ρ s
    | .unit => .done .unit ρ s
    | .var x => match ρ.lookup x with
      | some v => .done v ρ s
      | none => .stuck
    | .letIn x e b => (eval L n ρ s e).bind fun v ρ s =>
        (eval L n ((x, v) :: ρ) s b).bind fun w ρ s => .done w ρ.tail s
    | .assign x e => (eval L n ρ s e).bind fun v ρ s => .done .unit (ρ.set x v) s
    | .seq a b => (eval L n ρ s a).bind fun _ ρ s => eval L n ρ s b
    | .ite c a b => (eval L n ρ s c).bind fun v ρ s => match v with
      | .bool true => eval L n ρ s a
      | .bool false => eval L n ρ s b
      | _ => .stuck
    | .while c b => (eval L n ρ s c).bind fun v ρ s => match v with
      | .bool true => (eval L n ρ s b).bind fun _ ρ s => eval L n ρ s (.while c b)
      | .bool false => .done .unit ρ s
      | _ => .stuck
    | .add a b => (eval L n ρ s a).bind fun v ρ s => (eval L n ρ s b).bind fun w ρ s =>
        match v, w with
        | .int i, .int j => .done (.int (i + j)) ρ s
        | _, _ => .stuck
    | .lt a b => (eval L n ρ s a).bind fun v ρ s => (eval L n ρ s b).bind fun w ρ s =>
        match v, w with
        | .int i, .int j => .done (.bool (i < j)) ρ s
        | _, _ => .stuck
    | .pair a b => (eval L n ρ s a).bind fun v ρ s => (eval L n ρ s b).bind fun w ρ s =>
        .done (.pair v w) ρ s
    | .fst e => (eval L n ρ s e).bind fun v ρ s => match v with
      | .pair a _ => .done a ρ s
      | _ => .stuck
    | .snd e => (eval L n ρ s e).bind fun v ρ s => match v with
      | .pair _ b => .done b ρ s
      | _ => .stuck
    | .wrap R e => (eval L n ρ s e).bind fun v ρ s => .done (.wrap R v) ρ s
    | .field R e => (eval L n ρ s e).bind fun v ρ s => match v with
      | .wrap R' w => if R' = R then .done w ρ s else .stuck
      | _ => .stuck
    | .const c => match s.consts.lookup c with
      | some v => .done v ρ s
      | none => match (L.code s.now).const? c with
        | some d => (eval L n [] s d.value).bind fun v _ s =>
            .done v ρ { s with consts := (c, v) :: s.consts }
        | none => .stuck
    | .fnRef k => .done (.fnRef k) ρ s
    | .call k e => (eval L n ρ s e).bind fun v ρ s => enter (.fnRef k) v ρ s
    | .closure place caps x a r body => match caps.mapM fun c => ρ.lookup c.1 with
      | some vals => .done (.clos ⟨place, caps, x, a, r, body⟩ vals) ρ s
      | none => .stuck
    | .app f e => (eval L n ρ s f).bind fun g ρ s => (eval L n ρ s e).bind fun v ρ s =>
        enter g v ρ s
    | .print e => (eval L n ρ s e).bind fun v ρ s => match v with
      | .int i => .done .unit ρ { s with out := s.out ++ [i] }
      | _ => .stuck

/-- A run of `main`, from a state. -/
def Live.run (L : Live) (n : Nat) (s : State) : Res := eval L n [] s (.call mainKey .unit)

end Stilt.Edits.Live
