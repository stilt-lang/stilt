/-!
# One function for each instantiation

A debug build passes a generic function a dictionary for each of its parameters: the methods of the
type that stands for it, the dictionaries that those methods need, and what the type is. A release
build compiles the function once for each list of arguments instead, with every method called
directly, every value parameter written as its number and every test of a type decided.

`run_spec`: both give the same. `run_table`: so does the build's finite table of functions, in which
instantiations whose code is the same are one. `Stilt.Builds.Instantiations` says when that table is
finite.

A function takes and gives one number, which is all that its calls need here.
-/

namespace Stilt

namespace Builds

namespace Special

/-- A type or a value argument: a parameter of the function it is written in, a number that a value
parameter stands for, or a constructor and its arguments. -/
inductive Arg where
  | param (i : Nat)
  | num (n : Int)
  | con (c : Nat) (args : List Arg)

/-- What stands for a parameter that a function doesn't have. -/
def Arg.absent : Arg := .num 0

mutual

/-- An argument with `σ` for the parameters. -/
def Arg.subst (σ : List Arg) : Arg → Arg
  | .param i => σ.getD i .absent
  | .num n => .num n
  | .con c args => .con c (substs σ args)

/-- Each argument with `σ` for the parameters. -/
def substs (σ : List Arg) : List Arg → List Arg
  | [] => []
  | a :: as => a.subst σ :: substs σ as

end

/-- What an argument is, as a function can ask of it. -/
inductive Head where
  | num (n : Int)
  | con (c : Nat)

/-- A dictionary: what the argument is, the function that is each of its type's methods, and the
dictionaries that those functions take. -/
inductive Dict where
  | mk (head : Head) (code : Nat → Option Nat) (held : List Dict)

def Dict.head : Dict → Head
  | .mk h _ _ => h

def Dict.code : Dict → Nat → Option Nat
  | .mk _ c _ => c

def Dict.held : Dict → List Dict
  | .mk _ _ d => d

/-- The dictionary of a number, which has no method. -/
def Dict.ofNum (n : Int) : Dict := .mk (.num n) (fun _ => none) []

/-- The body of a generic function. -/
inductive Exp where
  | arg
  | lit (n : Int)
  | add (a b : Exp)
  | ite (c a b : Exp)
  | panic
  /-- A call of the function `f`, its parameters instantiated. -/
  | call (f : Nat) (tys : List Arg) (x : Exp)
  /-- A call of a bound's method on the type `t`. -/
  | method (m : Nat) (t : Arg) (x : Exp)
  /-- The number of a value parameter. -/
  | number (t : Arg)
  /-- A test of what a type is, as a bound test or a `match` on `T.shape()`. -/
  | isCon (t : Arg) (c : Nat) (a b : Exp)
  /-- A call of a polymorphic argument: a function that the program holds as a value. -/
  | poly (f : Exp) (tys : List Arg) (x : Exp)

/-- How a run ends: with a number, a panic, code that no checked program has, or no end in the
turns that the model gives it. -/
inductive Res where
  | val (n : Int)
  | panic
  | stuck
  | more
deriving DecidableEq

def Res.bind : Res → (Int → Res) → Res
  | .val n, k => k n
  | .panic, _ => .panic
  | .stuck, _ => .stuck
  | .more, _ => .more

/-- A program: its functions' bodies, and the function that is the method `m` of the constructor
`c`, whose parameters are the constructor's. -/
structure Prog where
  body : Nat → Exp
  impl : Nat → Nat → Option Nat

/-! ## With dictionaries -/

mutual

/-- The dictionary that a debug build makes for an argument, from those of the parameters. -/
def dict (p : Prog) (δ : List Dict) : Arg → Dict
  | .param i => δ.getD i (.ofNum 0)
  | .num n => .ofNum n
  | .con c args => .mk (.con c) (p.impl c) (dicts p δ args)

def dicts (p : Prog) (δ : List Dict) : List Arg → List Dict
  | [] => []
  | a :: as => dict p δ a :: dicts p δ as

end

/-- A call of the function that a dictionary gives, if it gives one. -/
def viaDict (call : Nat → List Dict → Int → Res) (d : Dict) (m : Nat) (v : Int) : Res :=
  match d.code m with
  | some f => call f d.held v
  | none => .stuck

/-- The value of a body, given its parameters' dictionaries. -/
def Exp.eval (p : Prog) (call : Nat → List Dict → Int → Res) (δ : List Dict) (x : Int) : Exp → Res
  | .arg => .val x
  | .lit n => .val n
  | .add a b => (a.eval p call δ x).bind fun m => (b.eval p call δ x).bind fun n => .val (m + n)
  | .ite c a b => (c.eval p call δ x).bind fun n =>
      if n = 0 then b.eval p call δ x else a.eval p call δ x
  | .panic => .panic
  | .call f tys e => (e.eval p call δ x).bind (call f (dicts p δ tys))
  | .method m t e => (e.eval p call δ x).bind (viaDict call (dict p δ t) m)
  | .number t => match (dict p δ t).head with
      | .num n => .val n
      | .con _ => .stuck
  | .isCon t c a b => match (dict p δ t).head with
      | .con c' => if c' = c then a.eval p call δ x else b.eval p call δ x
      | .num _ => b.eval p call δ x
  | .poly f tys e => (f.eval p call δ x).bind fun g =>
      (e.eval p call δ x).bind (call g.toNat (dicts p δ tys))

/-- A debug build's run of the function `f`, with at most `n` calls inside one another. -/
def run (p : Prog) : Nat → Nat → List Dict → Int → Res
  | 0, _, _, _ => .more
  | n + 1, f, δ, x => (p.body f).eval p (run p n) δ x

/-! ## Without -/

/-- An instantiation: a function and its arguments. -/
abbrev Inst := Nat × List Arg

/-- The body of an instantiation: it holds no parameter and asks nothing of a type. -/
inductive Code where
  | arg
  | lit (n : Int)
  | add (a b : Code)
  | ite (c a b : Code)
  | panic
  | stuck
  | call (i : Inst) (x : Code)
  /-- A call of a function that keeps its dictionaries. -/
  | generic (f : Nat) (tys : List Arg) (x : Code)
  | poly (f : Code) (tys : List Arg) (x : Code)

/-- A call of the function `f`: of its instantiation, or with dictionaries if `f` keeps them. -/
def Code.of (keep : Nat → Bool) (f : Nat) (tys : List Arg) (x : Code) : Code :=
  if keep f then .generic f tys x else .call (f, tys) x

/-- The body of an instantiation, from the generic function's. A test of a type leaves the branch
that it takes, so a panic that the run doesn't reach is gone, and one that it reaches stays. -/
def Exp.spec (p : Prog) (keep : Nat → Bool) (σ : List Arg) : Exp → Code
  | .arg => .arg
  | .lit n => .lit n
  | .add a b => .add (a.spec p keep σ) (b.spec p keep σ)
  | .ite c a b => .ite (c.spec p keep σ) (a.spec p keep σ) (b.spec p keep σ)
  | .panic => .panic
  | .call f tys e => .of keep f (substs σ tys) (e.spec p keep σ)
  | .method m t e => match t.subst σ with
      | .con c args => match p.impl c m with
          | some f => .of keep f args (e.spec p keep σ)
          | none => .add (e.spec p keep σ) .stuck
      | _ => .add (e.spec p keep σ) .stuck
  | .number t => match t.subst σ with
      | .num n => .lit n
      | _ => .stuck
  | .isCon t c a b => match t.subst σ with
      | .con c' _ => if c' = c then a.spec p keep σ else b.spec p keep σ
      | _ => b.spec p keep σ
  | .poly f tys e => .poly (f.spec p keep σ) (substs σ tys) (e.spec p keep σ)

/-- The value of an instantiation's body. `generic` runs the functions that keep their
dictionaries, which are given them. -/
def Code.eval (p : Prog) (generic : Nat → List Dict → Int → Res) (call : Inst → Int → Res)
    (x : Int) : Code → Res
  | .arg => .val x
  | .lit n => .val n
  | .add a b => (a.eval p generic call x).bind fun m =>
      (b.eval p generic call x).bind fun n => .val (m + n)
  | .ite c a b => (c.eval p generic call x).bind fun n =>
      if n = 0 then b.eval p generic call x else a.eval p generic call x
  | .panic => .panic
  | .stuck => .stuck
  | .call i e => (e.eval p generic call x).bind (call i)
  | .generic f tys e => (e.eval p generic call x).bind (generic f (dicts p [] tys))
  | .poly f tys e => (f.eval p generic call x).bind fun g =>
      (e.eval p generic call x).bind (generic g.toNat (dicts p [] tys))

/-- A run of the instantiation `i`, whose bodies `code` gives. -/
def runCode (p : Prog) (code : Inst → Code) : Nat → Inst → Int → Res
  | 0, _, _ => .more
  | n + 1, i, x => (code i).eval p (run p n) (runCode p code n) x

/-- The body of the instantiation `i`. -/
def Prog.inst (p : Prog) (keep : Nat → Bool) (i : Inst) : Code := (p.body i.1).spec p keep i.2

/-! ## They give the same -/

theorem dicts_getD (p : Prog) (σ : List Arg) (i : Nat) :
    (dicts p [] σ).getD i (.ofNum 0) = dict p [] (σ.getD i .absent) := by
  induction σ generalizing i with
  | nil => simp [dicts, Arg.absent, dict]
  | cons a as ih =>
    cases i with
    | zero => simp [dicts]
    | succ i => simpa [dicts] using ih i

mutual

/-- The dictionary made at run time for an argument is that of the argument instantiated. -/
theorem dict_subst (p : Prog) (σ : List Arg) :
    (a : Arg) → dict p [] (a.subst σ) = dict p (dicts p [] σ) a
  | .param i => by simp only [Arg.subst, dict]; exact (dicts_getD p σ i).symm
  | .num n => by simp only [Arg.subst, dict]
  | .con c args => by simp only [Arg.subst, dict, dicts_substs p σ args]

theorem dicts_substs (p : Prog) (σ : List Arg) :
    (as : List Arg) → dicts p [] (substs σ as) = dicts p (dicts p [] σ) as
  | [] => rfl
  | a :: as => by simp only [substs, dicts, dict_subst p σ a, dicts_substs p σ as]

end

theorem substs_eq_map (σ : List Arg) (as : List Arg) : substs σ as = as.map (Arg.subst σ) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [substs, ih, List.map_cons]

mutual

/-- An argument that names no parameter. -/
def Arg.closed : Arg → Bool
  | .param _ => false
  | .num _ => true
  | .con _ args => closedAll args

def closedAll : List Arg → Bool
  | [] => true
  | a :: as => a.closed && closedAll as

end

theorem closedAll_iff (as : List Arg) : closedAll as = true ↔ ∀ a ∈ as, a.closed = true := by
  induction as with
  | nil => simp [closedAll]
  | cons a as ih => simp [closedAll, ih]

mutual

theorem Arg.closed_subst {σ : List Arg} (h : closedAll σ = true) :
    (a : Arg) → (a.subst σ).closed = true
  | .param i => by
    rw [Arg.subst, List.getD_eq_getElem?_getD]
    cases hi : σ[i]? with
    | none => rfl
    | some a => exact (closedAll_iff σ).1 h a (List.mem_of_getElem? hi)
  | .num n => by rw [Arg.subst, Arg.closed]
  | .con c args => by rw [Arg.subst, Arg.closed]; exact closedAll_substs h args

theorem closedAll_substs {σ : List Arg} (h : closedAll σ = true) :
    (as : List Arg) → closedAll (substs σ as) = true
  | [] => rfl
  | a :: as => by rw [substs, closedAll, Arg.closed_subst h a, closedAll_substs h as]; rfl

end

/-- What calling the function `f` with the arguments `tys` gives, however the build compiles it. -/
theorem eval_of (p : Prog) (keep : Nat → Bool) {generic : Nat → List Dict → Int → Res}
    {call : Inst → Int → Res} {f : Nat} {tys : List Arg}
    (h : call (f, tys) = generic f (dicts p [] tys)) (e : Code) (x : Int) :
    (Code.of keep f tys e).eval p generic call x =
      (e.eval p generic call x).bind (generic f (dicts p [] tys)) := by
  unfold Code.of
  split <;> simp only [Code.eval, h]

theorem Res.bind_stuck (r : Res) :
    (r.bind fun m => Res.stuck.bind fun n => .val (m + n)) = r.bind fun _ => .stuck := by
  cases r <;> rfl

theorem eval_spec (p : Prog) (keep : Nat → Bool) {σ : List Arg} (hσ : closedAll σ = true)
    {generic : Nat → List Dict → Int → Res} {call : Inst → Int → Res}
    (h : ∀ f tys, closedAll tys = true → call (f, tys) = generic f (dicts p [] tys)) (x : Int)
    (e : Exp) :
    (e.spec p keep σ).eval p generic call x = e.eval p generic (dicts p [] σ) x := by
  induction e with
  | arg | lit | panic => rfl
  | add a b iha ihb => simp only [Exp.spec, Code.eval, Exp.eval, iha, ihb]
  | ite c a b ihc iha ihb => simp only [Exp.spec, Code.eval, Exp.eval, ihc, iha, ihb]
  | call f tys e ih =>
    rw [Exp.spec, eval_of p keep (h f _ (closedAll_substs hσ tys)), ih, dicts_substs, Exp.eval]
  | poly f tys e ihf ih => simp only [Exp.spec, Code.eval, Exp.eval, ihf, ih, dicts_substs]
  | number t =>
    have hc := Arg.closed_subst hσ t
    simp only [Exp.spec, Exp.eval, ← dict_subst]
    cases ht : t.subst σ with
    | param i => rw [ht] at hc; cases hc
    | num n => rfl
    | con c args => simp only [dict, Dict.head, Code.eval]
  | isCon t c a b iha ihb =>
    have hc := Arg.closed_subst hσ t
    simp only [Exp.spec, Exp.eval, ← dict_subst]
    cases ht : t.subst σ with
    | param i => rw [ht] at hc; cases hc
    | num n => exact ihb
    | con c' args => simp only [dict, Dict.head]; split <;> assumption
  | method m t e ih =>
    have hc := Arg.closed_subst hσ t
    simp only [Exp.spec, Exp.eval, ← dict_subst]
    cases ht : t.subst σ with
    | param i => rw [ht] at hc; cases hc
    | num n => simp only [Code.eval, ih, Res.bind_stuck]; rfl
    | con c args =>
      rw [ht, Arg.closed] at hc
      cases hf : p.impl c m with
      | none =>
        simp only [hf, Code.eval, ih, Res.bind_stuck]
        exact congrArg _ (funext fun v => by simp only [viaDict, dict, Dict.code, hf])
      | some f =>
        simp only [hf, eval_of p keep (h f args hc), ih]
        exact congrArg _ (funext fun v => by simp only [viaDict, dict, Dict.code, Dict.held, hf])

/-- **An instantiation gives what its function gives with dictionaries**, whichever functions keep
theirs: the same number, or the same panic where the run reaches it (builds.specialization).

Missing from builds.specialization: the debug build's description of a type beyond its constructor
and its arguments. -/
theorem run_spec (p : Prog) (keep : Nat → Bool) (n f : Nat) {σ : List Arg}
    (hσ : closedAll σ = true) (x : Int) :
    runCode p (p.inst keep) n (f, σ) x = run p n f (dicts p [] σ) x := by
  induction n generalizing f σ x with
  | zero => rfl
  | succ n ih =>
    exact eval_spec p keep hσ (fun g tys h => funext fun v => ih g h v) x (p.body f)

/-! ## The build's table -/

/-- The instantiations that a body calls. -/
def Code.calls : Code → List Inst
  | .arg | .lit _ | .panic | .stuck => []
  | .add a b => a.calls ++ b.calls
  | .ite c a b => c.calls ++ a.calls ++ b.calls
  | .call i e => i :: e.calls
  | .generic _ _ e => e.calls
  | .poly f _ e => f.calls ++ e.calls

/-- A body with each instantiation that it calls renamed. -/
def Code.rename (ρ : Inst → Inst) : Code → Code
  | .arg => .arg
  | .lit n => .lit n
  | .add a b => .add (a.rename ρ) (b.rename ρ)
  | .ite c a b => .ite (c.rename ρ) (a.rename ρ) (b.rename ρ)
  | .panic => .panic
  | .stuck => .stuck
  | .call i e => .call (ρ i) (e.rename ρ)
  | .generic f tys e => .generic f tys (e.rename ρ)
  | .poly f tys e => .poly (f.rename ρ) tys (e.rename ρ)

/-- A set of instantiations that holds every one that its own call, so a program that starts in it
needs no other. -/
def Reached (code : Inst → Code) (T : List Inst) : Prop :=
  ∀ i ∈ T, ∀ j ∈ (code i).calls, j ∈ T

/-- What `ρ` may fold: an instantiation goes to one of the table whose code is the same, once the
calls of both are renamed (builds.specialization). -/
def Folds (code : Inst → Code) (T : List Inst) (ρ : Inst → Inst) : Prop :=
  ∀ i ∈ T, ρ i ∈ T ∧ (code (ρ i)).rename ρ = (code i).rename ρ

theorem eval_rename (p : Prog) (ρ : Inst → Inst) {generic : Nat → List Dict → Int → Res}
    {call call' : Inst → Int → Res} (x : Int) (e : Code)
    (h : ∀ i ∈ e.calls, call' (ρ i) = call i) :
    (e.rename ρ).eval p generic call' x = e.eval p generic call x := by
  induction e with
  | arg | lit | panic | stuck => rfl
  | add a b iha ihb =>
    simp only [Code.calls, List.mem_append] at h
    simp only [Code.rename, Code.eval, iha fun i hi => h i (.inl hi), ihb fun i hi => h i (.inr hi)]
  | ite c a b ihc iha ihb =>
    simp only [Code.calls, List.mem_append] at h
    simp only [Code.rename, Code.eval, ihc fun i hi => h i (.inl (.inl hi)),
      iha fun i hi => h i (.inl (.inr hi)), ihb fun i hi => h i (.inr hi)]
  | call i e ih =>
    simp only [Code.calls, List.mem_cons] at h
    simp only [Code.rename, Code.eval, ih fun j hj => h j (.inr hj), h i (.inl rfl)]
  | generic f tys e ih => simp only [Code.rename, Code.eval, ih h]
  | poly f tys e ihf ih =>
    simp only [Code.calls, List.mem_append] at h
    simp only [Code.rename, Code.eval, ihf fun i hi => h i (.inl hi), ih fun i hi => h i (.inr hi)]

/-- The functions of a build: those of the table that nothing folds into another, and no other. -/
def table (code : Inst → Code) (T : List Inst) (ρ : Inst → Inst) [DecidableEq Inst] (i : Inst) :
    Code := if i ∈ T.map ρ then (code i).rename ρ else .stuck

/-- **Instantiations whose code is the same are one function**: the build's table, which holds the
instantiations that its roots reach and one of each that are the same, gives what the whole
program's instantiations give. -/
theorem run_fold [DecidableEq Inst] (p : Prog) {code : Inst → Code} {T : List Inst}
    {ρ : Inst → Inst} (hT : Reached code T) (hρ : Folds code T ρ) (n : Nat) {i : Inst}
    (hi : i ∈ T) (x : Int) :
    runCode p (table code T ρ) n (ρ i) x = runCode p code n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    simp only [runCode, table, ite_eq_left (List.mem_map_of_mem hi), (hρ i hi).2]
    exact eval_rename p ρ x (code i) fun j hj => funext fun v => ih (hT i hi j hj) v

/-- **A release build gives what a debug build gives**, from any root `f` of its table
(builds.specialization). -/
theorem run_table [DecidableEq Inst] (p : Prog) (keep : Nat → Bool) {T : List Inst}
    {ρ : Inst → Inst} (hT : Reached (p.inst keep) T) (hρ : Folds (p.inst keep) T ρ) (n : Nat)
    {f : Nat} {σ : List Arg} (hσ : closedAll σ = true) (hf : (f, σ) ∈ T) (x : Int) :
    runCode p (table (p.inst keep) T ρ) n (ρ (f, σ)) x = run p n f (dicts p [] σ) x :=
  (run_fold p hT hρ n hf x).trans (run_spec p keep n f hσ x)

end Special

end Builds

end Stilt
