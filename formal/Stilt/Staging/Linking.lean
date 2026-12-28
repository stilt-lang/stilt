import Stilt.Soundness.Theorem
import Stilt.Staging.UnlessStuck

/-!
# What a program doesn't name is no part of it

An expansion that names an item of its macro's module makes that item part of the program, and
nothing else of that module is (macros.linking). `Program.keep R` is the program with the functions
that `R` gives and no others. `linking`: **if what is kept is a program on its own, it runs as the
whole does**, from every input and with the same output. So whether an implementation leaves an
unnamed function out, or which larger set of functions it keeps, can't be observed.

A call of a function that was left out is stuck, and type soundness says that a program is never
stuck. `Outcome.UnlessStuck` is the order in which that argument goes: a run of what is kept is the
run of the whole, unless it is stuck (`eval_linked`), whatever is left out. `left_out` is a program
whose expansion names a function that isn't kept.
-/

namespace Stilt

variable {σ : Type}

namespace Staging

/-! ## Two sets of functions -/

/-- `D'` has every declaration of `D` but some functions, and the functions that it has are `D`'s. -/
structure Part (D' D : Decls) : Prop where
  records : ∀ R, D'.record? R = D.record? R
  impls : ∀ t h, (D'.traitImpl? t h).isSome = (D.traitImpl? t h).isSome
  fns : ∀ f d, D'.fn? f = some d → D.fn? f = some d

section

variable {D D' : Decls} (h : Part D' D)
include h

theorem callAs_linked (M : Memory σ) {run run' : Expr → Eval σ Value} (hr : Eval.UnlessStuck.Runs run run')
    (control : Bool) (f : Value) (args : List Passed) :
    (Eval.callAs D' M run control f args).UnlessStuck (Eval.callAs D M run' control f args) := by
  unfold Eval.callAs
  cases f with
  | closure captured params r ρ body =>
    have he : (Value.closure captured params r ρ body).takesControl D' =
      (Value.closure captured params r ρ body).takesControl D := rfl
    rw [he]
    split
    · exact .refl _
    · exact .invoke M _ _ _ (hr _)
  | function name types rows =>
    rcases Option.eq_none_or_eq_some (D'.fn? name) with hf | ⟨d, hf⟩
    · have hc : (Value.function name types rows).takesControl D' = false := by simp [Value.takesControl, hf]
      have hs : Eval.call D' M run (.function name types rows) args = Eval.fail .stuck := by
        simp only [Eval.call, hf]
      rw [hc, hs, Bool.and_false, ite_eq_right (by decide)]
      exact .fail _
    · have hd := h.fns name d hf
      have he : (Value.function name types rows).takesControl D' =
        (Value.function name types rows).takesControl D := by simp [Value.takesControl, hf, hd]
      rw [he]
      split
      · exact .refl _
      · simp only [Eval.call, hf, hd]
        exact .invoke M _ _ _ (hr _)
  | _ => exact .refl _

theorem method_linked (t m : Name) (τ : Ty) : (Eval.method D' t m τ : Eval σ Value) = Eval.method D t m τ := by
  unfold Eval.method
  cases τ.head? with
  | none => rfl
  | some hd =>
    dsimp only
    have := h.impls t hd
    cases h1 : D.traitImpl? t hd <;> cases h2 : D'.traitImpl? t hd <;> simp_all

theorem declare_linked (R : Name) (written : List (Name × Value)) :
    (Eval.declare D' R written : Eval σ Value) = Eval.declare D R written := by
  unfold Eval.declare
  rw [h.records R]

/-- **A run of a part is the run of the whole, unless it calls what the part lacks**, for every
expression, state and model of memory. -/
theorem eval_linked (M : Memory σ) : ∀ (n : Nat) (e : Expr), (eval D' M n e).UnlessStuck (eval D M n e)
  | 0, _ => Eval.UnlessStuck.refl _
  | n + 1, e => by
    have ih : Eval.UnlessStuck.Runs (eval D' M n) (eval D M n) := eval_linked M n
    open Eval.UnlessStuck in
    cases e with
    | var x => exact refl _
    | move x => exact refl _
    | int k => exact refl _
    | bool b => exact refl _
    | unit => exact refl _
    | record R _ fs => exact bind (fields ih fs) fun _ => by rw [declare_linked h]; exact refl _
    | variant T _ C es => exact bind (list ih es) fun _ => refl _
    | list τ es => exact bind (list ih es) fun _ => refl _
    | op o es => exact bind (list ih es) fun _ => refl _
    | view es => exact bind (list ih es) fun _ => refl _
    | field e f => exact bind (ih e) fun _ => refl _
    | index e i => exact bind (ih e) fun _ => bind (bind (ih i) fun _ => refl _) fun _ => refl _
    | fnRef f types rows => exact refl _
    | method t m τ => simp only [eval]; rw [method_linked h]; exact refl _
    | closure ps r ρ body => exact refl _
    | call callee as =>
      exact bind (ih callee) fun _ => bind (args ih as) fun _ => callAs_linked h M ih false _ _
    | letIn x τ init body => exact bind (ih init) fun _ => withInit M x init _ (ih body)
    | varIn x τ init body => exact bind (ih init) fun _ => withInit M x init _ (ih body)
    | assign p value =>
      obtain ⟨x, ps⟩ := p
      exact assign M ih x ps value
    | seq a b => exact bind (ih a) fun _ => ih b
    | «if» c τ a b => exact bind (bind (ih c) fun _ => refl _) fun v => ite v (ih a) (ih b)
    | «match» e τ arms => exact bind (ih e) fun v => select M ih arms v
    | «for» x τ e body => exact loop M ih x e body
    | raise e => exact bind (ih e) fun _ => refl _
    | «try» e => exact ih e
    | form _ e => exact ih e
    | tryCatch e E x hd τ => exact handle (ih e) fun _ => withVar M x _ (ih hd)
    | «while» c body =>
      exact bind (bind (ih c) fun _ => refl _) fun v =>
        ite v (bind (turn (ih body)) fun g => ite g (ih _) (refl _)) (refl _)
    | «loop» body => exact bind (turn (ih body)) fun g => ite g (ih _) (refl _)
    | «break» => exact refl _
    | «continue» => exact refl _
    | «return» e => exact bind (ih e) fun _ => refl _
    | perform op e => exact bind (ih e) fun _ => refl _
    | withH E c hd b =>
      exact bind (ih hd) fun hv s => Outcome.UnlessStuck.letGo M _
        (Outcome.UnlessStuck.handleWith M E c hv (fun f v s => callAs_linked h M ih c f [.value v] s) (ih b s))
    | held ns hs body =>
      exact bind (list ih hs) fun _ => bind (refl _) fun _ => bind (refl _) fun _ => by
        split
        · exact withVars M (fun s => (ih body s).release M _) _
        · exact refl _


end

/-! ## Programs -/

/-- The declarations with the functions whose qualified names `R` gives, and no others. -/
def _root_.Stilt.Decls.keep (R : Name → Bool) (D : Decls) : Decls :=
  { D with
    functions := D.functions.filter fun d => R d.name
    impls := D.impls.map fun i => { i with fns := i.fns.filter fun d => R (qualify i.type d.name) }
    traitImpls := D.traitImpls.map fun i =>
      { i with fns := i.fns.filter fun d => R (qualify (implQualifier i.trait i.type) d.name) } }

def _root_.Stilt.Program.keep (R : Name → Bool) (p : Program) : Program := { p with decls := p.decls.keep R }

theorem fns_keep (R : Name → Bool) (D : Decls) : (D.keep R).fns = D.fns.filter fun d => R d.name := by
  simp only [Decls.fns, Decls.keep, ImplDecl.members, TraitImpl.members, List.filter_append,
    List.filter_flatMap, List.flatMap_map, List.filter_map]
  rfl

theorem fn?_keep (R : Name → Bool) (D : Decls) (f : Name) :
    (D.keep R).fn? f = if R f then D.fn? f else none := by
  unfold Decls.fn?
  rw [fns_keep, List.find?_filter]
  split
  · rename_i h
    congr 1; funext d
    by_cases hd : d.name = f
    · simp [hd, h]
    · simp [hd]
  · rename_i h
    rw [List.find?_eq_none]
    intro d _
    by_cases hd : d.name = f
    · simp [hd, h]
    · simp [hd]

theorem part_keep (R : Name → Bool) (D : Decls) : Part (D.keep R) D where
  records _ := rfl
  impls t h := by
    unfold Decls.traitImpl? Decls.keep
    dsimp only
    rw [List.find?_map, Option.isSome_map]
    rfl
  fns f d hf := by
    rw [fn?_keep] at hf
    split at hf
    · exact hf
    · cases hf

/-- **Nothing else of the macro's module is part of the program** (macros.linking): when the
functions that `R` gives make a well-typed program, with each item that its code names, they run as
the whole program does. Two such sets of functions therefore run alike.

Missing from macros.linking: how a build finds the items that the program names. A type, a trait and
an impl are kept here whether the program names them or not. -/
theorem linking {p : Program} {R : Name → Bool} (hp : (p.keep R).WellTyped) (fuel : Nat) (input : String) :
    (p.keep R).runCopy fuel input = p.runCopy fuel input := by
  have hs := typeSoundness (p.keep R) fuel input hp
  have h := eval_linked (part_keep R p.decls) Copy.memory fuel p.main ([], World.start input)
  change ((eval (p.decls.keep R) Copy.memory fuel p.main ([], World.start input)).leaveBody).Sound _ _ at hs
  change (eval (p.decls.keep R) Copy.memory fuel p.main ([], World.start input)).leaveBody =
    (eval p.decls Copy.memory fuel p.main ([], World.start input)).leaveBody
  rcases h.cases with h | h | ⟨op, v, s, k, k', h, h', _⟩
  · rw [h] at hs; exact hs.elim
  · rw [h]
  · rw [h, h']; rfl

/-- What an expansion names is kept, or the program isn't the one that the user wrote: `main` calls
`helper`, a private function of the macro's module, and without it the run is stuck. -/
private def helper : FnDecl where
  name := "helper"
  typeParams := []
  rowParams := []
  params := []
  result := .unit
  row := ⟨false, none, [], [], none⟩
  body := .unit

private def called : Program where
  decls := ⟨[], [], [helper, { helper with name := "unnamed" }], [], [], [], [], []⟩
  main := .call (.fnRef "helper" [] []) [] .unit
  row := ⟨false, none, [], [], none⟩

theorem called_runs : called.runCopy 5 = .done .unit ([], {}) := rfl

example : (called.keep (· == "helper")).runCopy 5 = .done .unit ([], {}) := rfl

example : (called.keep (· == "helper")).decls.fns.map (·.name) = ["helper"] := rfl

theorem left_out : (called.keep fun _ => false).runCopy 5 = .stuck := rfl

end Staging

end Stilt
