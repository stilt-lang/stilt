import Stilt.Fuel

/-!
# A program with errors runs as one without them, where no error is

A program with errors runs with each body that has an error replaced by a panic (errors.running,
program.bodies-with-errors). Everything else runs as in a program without errors. `runs_elsewhere`
proves it for every program: what replaces the bodies in the set `B` changes nothing of a run that
reaches none of them.

Whether a run reaches one is said without a trace: `ReachesNone` gives each function in `B` a body
that never ends, `loop { }`, so a run that ends, with any fuel, has reached none of them. Such a
run ends the same way with the same outcome, output and state, whatever the bodies in `B` are: the
panics of kind `check-error` that the program with errors has, or the bodies of the program once
it is corrected (`corrected`).

What a run does that reaches one is not stated here: it panics where the body starts, which is
what the replacement is.
-/

namespace Stilt.Recovery

variable {σ : Type}

/-- Two programs' declarations are the same but for the bodies of the functions in `B`. -/
structure Elsewhere (B : Name → Prop) (D D' : Decls) : Prop where
  records : ∀ R, D'.record? R = D.record? R
  impls : ∀ t h, (D'.traitImpl? t h).isSome = (D.traitImpl? t h).isSome
  missing : ∀ f, D.fn? f = none → D'.fn? f = none
  fns : ∀ f d, D.fn? f = some d → ∃ d', D'.fn? f = some d' ∧ d'.params = d.params ∧
    d'.typeParams = d.typeParams ∧ d'.rowParams = d.rowParams ∧ d'.row = d.row ∧
    (¬B f → d'.body = d.body)

/-- A body that never ends. -/
def endless : Expr := .loop .unit

/-- Every body in `B` is one that never ends. -/
def Silent (B : Name → Prop) (D : Decls) : Prop := ∀ f d, B f → D.fn? f = some d → d.body = endless

theorem eval_endless (D : Decls) (M : Memory σ) : ∀ n s, eval D M n endless s = .outOfFuel
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, s => by
    have ih := eval_endless D M (n + 1) s
    exact ih

/-! ## Evaluation -/

section

variable {B : Name → Prop} {D D' : Decls}

theorem call_elsewhere (h : Elsewhere B D D') (hB : Silent B D) (M : Memory σ)
    {run run' : Expr → Eval σ Value} (hr : Eval.Below.Runs run run')
    (hend : ∀ s, run endless s = .outOfFuel) (f : Value) (args : List Passed) :
    (Eval.call D M run f args).Below (Eval.call D' M run' f args) := by
  unfold Eval.call
  split
  · exact Eval.Below.invoke M _ _ _ (hr _)
  · rename_i name types rows
    cases hf : D.fn? name with
    | none => rw [h.missing name hf]; exact Eval.Below.refl _
    | some d =>
      obtain ⟨d', hf', hp, ht, hw, _, hb⟩ := h.fns name d hf
      rw [hf']
      dsimp only
      rw [hp, hw, show d'.typeArgs types = d.typeArgs types by simp only [FnDecl.typeArgs, ht]]
      refine Eval.Below.invoke M _ _ _ ?_
      by_cases hn : B name
      · intro s
        rw [hB name d hn hf]
        rw [show (endless.substTys (d.typeArgs types)).substRows (d.rowParams.zip rows) = endless from rfl,
          hend s]
        trivial
      · rw [hb hn]; exact hr _
  · exact Eval.Below.refl _

theorem takesControl_elsewhere (h : Elsewhere B D D') (f : Value) :
    f.takesControl D' = f.takesControl D := by
  cases f <;> try rfl
  rename_i name types rows
  simp only [Value.takesControl]
  cases hf : D.fn? name with
  | none => rw [h.missing name hf]
  | some d => obtain ⟨d', hf', _, _, _, hr, _⟩ := h.fns name d hf; rw [hf']; simp [hr]

theorem callAs_elsewhere (h : Elsewhere B D D') (hB : Silent B D) (M : Memory σ)
    {run run' : Expr → Eval σ Value} (hr : Eval.Below.Runs run run')
    (hend : ∀ s, run endless s = .outOfFuel) (control : Bool) (f : Value) (args : List Passed) :
    (Eval.callAs D M run control f args).Below (Eval.callAs D' M run' control f args) := by
  unfold Eval.callAs
  rw [takesControl_elsewhere h]
  split
  · exact Eval.Below.refl _
  · exact call_elsewhere h hB M hr hend f args

theorem method_elsewhere (h : Elsewhere B D D') (t m : Name) (τ : Ty) :
    (Eval.method D' t m τ : Eval σ Value) = Eval.method D t m τ := by
  unfold Eval.method
  cases τ.head? with
  | none => rfl
  | some hd =>
    dsimp only
    have := h.impls t hd
    cases h1 : D.traitImpl? t hd <;> cases h2 : D'.traitImpl? t hd <;> simp_all

theorem declare_elsewhere (h : Elsewhere B D D') (R : Name) (written : List (Name × Value)) :
    (Eval.declare D' R written : Eval σ Value) = Eval.declare D R written := by
  unfold Eval.declare
  rw [h.records R]

/-- Evaluation where the bodies in `B` never end gives an outcome only when it reaches none of
them, and then with any other bodies in their place it gives the same one. -/
theorem eval_elsewhere (h : Elsewhere B D D') (hB : Silent B D) (M : Memory σ) :
    ∀ (n : Nat) (e : Expr), (eval D M n e).Below (eval D' M n e)
  | 0, _ => Eval.Below.outOfFuel _
  | n + 1, e => by
    have ih : Eval.Below.Runs (eval D M n) (eval D' M n) := eval_elsewhere h hB M n
    have hend := eval_endless D M n
    open Eval.Below in
    cases e with
    | var x => exact refl _
    | move x => exact refl _
    | int k => exact refl _
    | bool b => exact refl _
    | unit => exact refl _
    | record R _ fs =>
      exact bind (fields ih fs) fun _ => by rw [declare_elsewhere h]; exact refl _
    | variant T _ C es => exact bind (list ih es) fun _ => refl _
    | list τ es => exact bind (list ih es) fun _ => refl _
    | op o es => exact bind (list ih es) fun _ => refl _
    | view es => exact bind (list ih es) fun _ => refl _
    | field e f => exact bind (ih e) fun _ => refl _
    | index e i => exact bind (ih e) fun _ => bind (bind (ih i) fun _ => refl _) fun _ => refl _
    | fnRef f types rows => exact refl _
    | method t m τ =>
      simp only [eval]
      rw [method_elsewhere h]
      exact refl _
    | closure ps r ρ body => exact refl _
    | call callee as =>
      exact bind (ih callee) fun _ => bind (args ih as) fun _ => callAs_elsewhere h hB M ih hend _ _ _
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
      exact bind (ih hd) fun hv s => Outcome.Below.letGo M _
        (Outcome.Below.handleWith M E c hv
          (fun f v s => callAs_elsewhere h hB M ih hend c f [.value v] s) (ih b s))
    | held ns hs body =>
      exact bind (list ih hs) fun _ => bind (refl _) fun _ => bind (refl _) fun _ => by
        split
        · exact withVars M (fun s => (ih body s).release M _) _
        · exact refl _

end

/-! ## Replacing bodies -/

/-- A function with another body, where `B` holds of its qualified name. -/
def replaced (B : Name → Bool) (body : Name → Expr) (q : Name) (d : FnDecl) : FnDecl :=
  if B q then { d with body := body q } else d

/-- The declarations with the bodies of the functions in `B` replaced, methods under their
qualified names included. -/
def replaceBodies (B : Name → Bool) (body : Name → Expr) (D : Decls) : Decls :=
  { D with
    functions := D.functions.map fun d => replaced B body d.name d
    impls := D.impls.map fun i =>
      { i with fns := i.fns.map fun d => replaced B body (qualify i.type d.name) d }
    traitImpls := D.traitImpls.map fun i =>
      { i with fns := i.fns.map fun d =>
          replaced B body (qualify (implQualifier i.trait i.type) d.name) d } }

theorem replaced_within (B : Name → Bool) (body : Name → Expr) (ps : List TypeParam) (T : Name)
    (d : FnDecl) : (replaced B body (qualify T d.name) d).within ps T =
      replaced B body (d.within ps T).name (d.within ps T) := by
  by_cases h : B (qualify T d.name) = true <;> simp [replaced, FnDecl.within, h]

theorem fns_replaceBodies (B : Name → Bool) (body : Name → Expr) (D : Decls) :
    (replaceBodies B body D).fns = D.fns.map fun d => replaced B body d.name d := by
  simp only [Decls.fns, replaceBodies, ImplDecl.members, TraitImpl.members, List.map_append,
    List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1
  · congr 1
    refine congrArg (List.flatMap · D.impls) (funext fun i => ?_)
    exact List.map_congr_left fun d _ => replaced_within B body _ _ d
  · refine congrArg (List.flatMap · D.traitImpls) (funext fun i => ?_)
    exact List.map_congr_left fun d _ => replaced_within B body _ _ d

theorem fn?_replaceBodies (B : Name → Bool) (body : Name → Expr) (D : Decls) (f : Name) :
    (replaceBodies B body D).fn? f = (D.fn? f).map (replaced B body f) := by
  simp only [Decls.fn?, fns_replaceBodies, List.find?_map]
  have hname : ∀ d : FnDecl, (replaced B body d.name d).name = d.name := fun d => by
    unfold replaced; split <;> rfl
  rw [show ((fun d : FnDecl => d.name == f) ∘ fun d => replaced B body d.name d) =
    fun d => d.name == f from funext fun d => by simp [hname d]]
  cases h : D.fns.find? fun d => d.name == f with
  | none => rfl
  | some d => simp [show d.name = f by simpa using List.find?_some h]

theorem impls_replaceBodies (B : Name → Bool) (body : Name → Expr) (D : Decls) (t : Name)
    (h : Head) : ((replaceBodies B body D).traitImpl? t h).isSome = (D.traitImpl? t h).isSome := by
  simp [Decls.traitImpl?, replaceBodies, List.find?_map, Function.comp_def]

/-- Two ways to replace the bodies in `B` leave the rest the same. -/
theorem elsewhere_replaceBodies (B : Name → Bool) (b b' : Name → Expr) (D : Decls) :
    Elsewhere (fun f => B f = true) (replaceBodies B b D) (replaceBodies B b' D) where
  records _ := rfl
  impls t h := by rw [impls_replaceBodies, impls_replaceBodies]
  missing f h := by rw [fn?_replaceBodies] at h ⊢; cases hf : D.fn? f <;> simp_all
  fns f d h := by
    rw [fn?_replaceBodies] at h ⊢
    cases hf : D.fn? f with
    | none => rw [hf] at h; cases h
    | some d₀ =>
      rw [hf] at h
      cases h
      refine ⟨_, rfl, ?_⟩
      unfold replaced
      cases hB : B f <;> simp

theorem silent_replaceBodies (B : Name → Bool) (D : Decls) :
    Silent (fun f => B f = true) (replaceBodies B (fun _ => endless) D) := by
  intro f d hf hd
  rw [fn?_replaceBodies] at hd
  obtain ⟨d₀, _, rfl⟩ := Option.map_eq_some_iff.1 hd
  simp [replaced, hf]

/-! ## Programs -/

/-- A program with the bodies of the functions in `B` replaced. -/
def replaceIn (B : Name → Bool) (body : Name → Expr) (p : Program) : Program :=
  { p with decls := replaceBodies B body p.decls }

/-- **A run of `p` reaches no body in `B`**: with bodies there that never end, it ends within the
fuel `n`. -/
def ReachesNone (B : Name → Bool) (p : Program) (M : Memory σ) (init : σ) (n : Nat) : Prop :=
  (replaceIn B (fun _ => endless) p).run M init n ≠ .outOfFuel

/-- **What replaces the bodies that a run doesn't reach changes nothing of it** (errors.running,
program.bodies-with-errors): its outcome, its state and its output are the same, with as much fuel
or more. -/
theorem runs_elsewhere {B : Name → Bool} {p : Program} {M : Memory σ} {init : σ} {n m : Nat}
    (h : ReachesNone B p M init n) (hm : n ≤ m) (b b' : Name → Expr) :
    (replaceIn B b p).run M init m = (replaceIn B b' p).run M init m := by
  have key : ∀ b : Name → Expr, (replaceIn B b p).run M init m =
      (replaceIn B (fun _ => endless) p).run M init n := by
    intro b
    have h1 : (replaceIn B b p).run M init n = (replaceIn B (fun _ => endless) p).run M init n :=
      (eval_elsewhere (elsewhere_replaceBodies B _ b p.decls) (silent_replaceBodies B p.decls) M n p.main
        init).leaveBody h
    rw [← h1]
    exact Program.run_mono hm (by rw [h1]; exact h)
  rw [key b, key b']

/-- What a body with an error becomes: a panic of kind `check-error`. -/
def checkError : Expr := .op (.panic .checkError) []

/-- The program that `run` runs for a program with errors in the bodies of `B`
(program.bodies-with-errors). -/
def withErrors (B : Name → Bool) (p : Program) : Program := replaceIn B (fun _ => checkError) p

theorem elsewhere_original (B : Name → Bool) (b : Name → Expr) (D : Decls) :
    Elsewhere (fun f => B f = true) (replaceBodies B b D) D where
  records _ := rfl
  impls t h := (impls_replaceBodies B b D t h).symm
  missing f h := by rw [fn?_replaceBodies] at h; simpa using h
  fns f d h := by
    rw [fn?_replaceBodies] at h
    obtain ⟨d₀, h0, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨d₀, h0, ?_⟩
    unfold replaced
    cases hB : B f <;> simp

/-- **A program with errors runs as the corrected one**, on every run that reaches no body with an
error (errors.running): `p` is the program once each body in `B` is corrected.

Missing from errors.running: that a run that reaches a replaced body panics with the kind
`check-error`, the exit status 2, and the parts that a syntax error breaks. -/
theorem corrected {B : Name → Bool} {p : Program} {M : Memory σ} {init : σ} {n m : Nat}
    (h : ReachesNone B p M init n) (hm : n ≤ m) :
    (withErrors B p).run M init m = p.run M init m := by
  have h1 : p.run M init n = (replaceIn B (fun _ => endless) p).run M init n :=
    (eval_elsewhere (elsewhere_original B _ p.decls) (silent_replaceBodies B p.decls) M n p.main
      init).leaveBody h
  have h2 : (withErrors B p).run M init n = (replaceIn B (fun _ => endless) p).run M init n :=
    (eval_elsewhere (elsewhere_replaceBodies B _ (fun _ => checkError) p.decls)
      (silent_replaceBodies B p.decls) M n p.main init).leaveBody h
  rw [Program.run_mono hm (by rw [h2]; exact h), Program.run_mono hm (by rw [h1]; exact h), h2, h1]

end Stilt.Recovery
