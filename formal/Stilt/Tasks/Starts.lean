import Stilt.Capabilities.Theorem

/-!
# Code without `spawn` starts no task

`without spawn` promises that the code starts no task through its own source (facts.capabilities
and facts.without). A run of the model runs a task where it is started and keeps no trace of it, so
the promise is stated of the **traced** program: the same program, where each start of a task,
`task.spawn` or `s.spawn`, first asks the outside through the native of `spawn`, as the start of a
thread does. The other natives leave their requests in the world in the same way.

`Program.traced` writes the request in each body, those of closure literals and of handler literals
included. It gives a function no capability and takes none from it (`Decls.caps_traced`), so the
checks accept the traced program when they accept the program, and `Program.CapLimited.kept` says of
its runs that limited code asks nothing through `spawn` (`Program.CapLimited.startsNone`).

A request takes one of the outside's answers, so a traced program that also reads a file, say, gets
its answers in another order than the program does. The theorem holds for any answers. That the two
runs agree in all else isn't proved: it is how the traced program is defined.
-/

namespace Stilt

/-- The request that the start of a task leaves in the world. -/
def startsTask : Expr := .op (.world (.native .spawn)) [.op (.str "task") []]

mutual

/-- `e`, where each start of a task first asks the outside through the native of `spawn`. -/
def Expr.traced : Expr → Expr
  | .form k e => if k.ofCap .spawn then .seq startsTask (.form k e.traced) else .form k e.traced
  | .var x => .var x
  | .move x => .move x
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .break => .break
  | .continue => .continue
  | .fnRef f τs ρs => .fnRef f τs ρs
  | .method t m τ => .method t m τ
  | .record R τs fields => .record R τs (tracedFields fields)
  | .variant T τs C es => .variant T τs C (tracedAll es)
  | .list τ es => .list τ (tracedAll es)
  | .op o es => .op o (tracedAll es)
  | .view es => .view (tracedAll es)
  | .field e f => .field e.traced f
  | .index e i => .index e.traced i.traced
  | .closure ps r ρ body => .closure ps r ρ body.traced
  | .call f args τ => .call f.traced (tracedArgs args) τ
  | .letIn x τ e body => .letIn x τ e.traced body.traced
  | .varIn x τ e body => .varIn x τ e.traced body.traced
  | .assign ⟨x, path⟩ e => .assign ⟨x, tracedPath path⟩ e.traced
  | .seq a b => .seq a.traced b.traced
  | .if c τ a b => .if c.traced τ a.traced b.traced
  | .match e τ arms => .match e.traced τ (tracedArms arms)
  | .for x τ e body => .for x τ e.traced body.traced
  | .raise e => .raise e.traced
  | .try e => .try e.traced
  | .tryCatch e E x h τ => .tryCatch e.traced E x h.traced τ
  | .while c body => .while c.traced body.traced
  | .loop body => .loop body.traced
  | .return e => .return e.traced
  | .perform op e => .perform op e.traced
  | .withH E c h b => .withH E c h.traced b.traced
  | .held ns hs body => .held ns (tracedAll hs) body.traced

def tracedAll : List Expr → List Expr
  | [] => []
  | e :: es => e.traced :: tracedAll es

def tracedFields : List (Name × Expr) → List (Name × Expr)
  | [] => []
  | (f, e) :: fields => (f, e.traced) :: tracedFields fields

def tracedArgs : List Arg → List Arg
  | [] => []
  | .value e :: args => .value e.traced :: tracedArgs args
  | .inout ⟨x, path⟩ :: args => .inout ⟨x, tracedPath path⟩ :: tracedArgs args

def tracedPath : List Projection → List Projection
  | [] => []
  | .field f :: path => .field f :: tracedPath path
  | .index i :: path => .index i.traced :: tracedPath path

def tracedArms : List Arm → List Arm
  | [] => []
  | ⟨C, binders, guard, body⟩ :: arms =>
    ⟨C, binders, tracedGuard guard, body.traced⟩ :: tracedArms arms

def tracedGuard : Option Expr → Option Expr
  | none => none
  | some g => some g.traced

end

/-- A function whose body leaves a trace of each task that it starts. -/
def FnDecl.traced (d : FnDecl) : FnDecl := { d with body := d.body.traced }

/-- Declarations whose functions, those of `impl` blocks and of trait impls included, leave a trace
of each task that they start. -/
def Decls.traced (D : Decls) : Decls :=
  { D with
    functions := D.functions.map FnDecl.traced
    impls := D.impls.map fun i => { i with fns := i.fns.map FnDecl.traced }
    traitImpls := D.traitImpls.map fun i => { i with fns := i.fns.map FnDecl.traced } }

/-- The program where each start of a task leaves a trace, a request through the native of
`spawn`. -/
def Program.traced (p : Program) : Program :=
  { p with decls := p.decls.traced, main := p.main.traced }

/-! ## The trace changes no fact -/

theorem Decls.fns_traced (D : Decls) : D.traced.fns = D.fns.map FnDecl.traced := by
  simp only [Decls.fns, Decls.traced, List.map_append, List.flatMap_map, List.map_flatMap]
  congr 1
  · congr 1
    congr 1; funext i
    simp only [ImplDecl.members, List.map_map]; rfl
  · congr 1; funext i
    simp only [TraitImpl.members, List.map_map]; rfl

variable (c : Cap) (D : Decls) (L : List Name)

theorem Decls.methodIn_traced (t m : Name) : D.traced.methodIn L t m = D.methodIn L t m := by
  simp only [Decls.methodIn, Decls.traced, List.any_map]; rfl

mutual

/-- The trace is a site of `spawn` where there was one, and of no other capability. -/
theorem Expr.clear_traced : ∀ e : Expr, e.traced.clear (.cap c) D.traced L = e.clear (.cap c) D L
  | .form k e => by
    have h := Expr.clear_traced e
    cases k <;> cases c <;>
      simp [Expr.traced, startsTask, Expr.clear, exprsClear, Site.cap, Op.ofCap, Form.ofCap] <;>
      simpa [Site.cap] using h
  | .var _ | .move _ | .int _ | .bool _ | .unit | .break | .continue | .fnRef .. => rfl
  | .method t m _ => by simp only [Expr.traced, Expr.clear, Decls.methodIn_traced]
  | .closure _ _ _ b => by simp only [Expr.traced, Expr.clear, Expr.clear_traced b]
  | .record _ _ fs => by simp only [Expr.traced, Expr.clear, fieldsClear_traced fs]
  | .variant _ _ _ es | .list _ es | .view es | .op _ es => by
    simp only [Expr.traced, Expr.clear, exprsClear_traced es]
  | .held _ hs b => by
    simp only [Expr.traced, Expr.clear, exprsClear_traced hs, Expr.clear_traced b]
  | .field e _ | .raise e | .perform _ e | .try e | .loop e | .return e => by
    simp only [Expr.traced, Expr.clear, Expr.clear_traced e]
  | .index a b | .seq a b | .withH _ _ a b | .letIn _ _ a b | .varIn _ _ a b | .for _ _ a b
  | .tryCatch a _ _ b _ | .while a b => by
    simp only [Expr.traced, Expr.clear, Expr.clear_traced a, Expr.clear_traced b]
  | .call f args _ => by
    simp only [Expr.traced, Expr.clear, Expr.clear_traced f, argsClear_traced args]
  | .assign ⟨_, p⟩ v => by
    simp only [Expr.traced, Expr.clear, pathClear_traced p, Expr.clear_traced v]
  | .if g _ a b => by
    simp only [Expr.traced, Expr.clear, Expr.clear_traced g, Expr.clear_traced a,
      Expr.clear_traced b]
  | .match e _ arms => by
    simp only [Expr.traced, Expr.clear, Expr.clear_traced e, armsClear_traced arms]

theorem exprsClear_traced : ∀ es : List Expr,
    exprsClear (.cap c) D.traced L (tracedAll es) = exprsClear (.cap c) D L es
  | [] => rfl
  | e :: es => by simp only [tracedAll, exprsClear, Expr.clear_traced e, exprsClear_traced es]

theorem fieldsClear_traced : ∀ fs : List (Name × Expr),
    fieldsClear (.cap c) D.traced L (tracedFields fs) = fieldsClear (.cap c) D L fs
  | [] => rfl
  | (_, e) :: fs => by
    simp only [tracedFields, fieldsClear, Expr.clear_traced e, fieldsClear_traced fs]

theorem argsClear_traced : ∀ args : List Arg,
    argsClear (.cap c) D.traced L (tracedArgs args) = argsClear (.cap c) D L args
  | [] => rfl
  | .value e :: args => by
    simp only [tracedArgs, argsClear, Expr.clear_traced e, argsClear_traced args]
  | .inout ⟨_, p⟩ :: args => by
    simp only [tracedArgs, argsClear, pathClear_traced p, argsClear_traced args]

theorem pathClear_traced : ∀ p : List Projection,
    pathClear (.cap c) D.traced L (tracedPath p) = pathClear (.cap c) D L p
  | [] => rfl
  | .field _ :: p => by simp only [tracedPath, pathClear, pathClear_traced p]
  | .index i :: p => by
    simp only [tracedPath, pathClear, Expr.clear_traced i, pathClear_traced p]

theorem armsClear_traced : ∀ arms : List Arm,
    armsClear (.cap c) D.traced L (tracedArms arms) = armsClear (.cap c) D L arms
  | [] => rfl
  | ⟨_, _, g, b⟩ :: arms => by
    simp only [tracedArms, armsClear, guardClear_traced g, Expr.clear_traced b,
      armsClear_traced arms]

theorem guardClear_traced : ∀ g : Option Expr,
    guardClear (.cap c) D.traced L (tracedGuard g) = guardClear (.cap c) D L g
  | none => rfl
  | some g => by simp only [tracedGuard, guardClear, Expr.clear_traced g]

end

theorem Decls.sites_traced : D.traced.sites (.cap c) L = D.sites (.cap c) L := by
  simp only [Decls.sites, Decls.fns_traced, List.filter_map, List.map_map]
  congr 1
  exact List.filter_congr fun d _ => by
    simp only [Function.comp, FnDecl.traced, Expr.clear_traced]

theorem Decls.havingAfter_traced : ∀ (k : Nat) (L : List Name),
    D.traced.havingAfter (.cap c) k L = D.havingAfter (.cap c) k L
  | 0, _ => by simp only [Decls.havingAfter, Decls.fns_traced, List.map_map]; rfl
  | k + 1, L => by
    simp only [Decls.havingAfter, Decls.sites_traced, Decls.havingAfter_traced k]

/-- A function has the capabilities in the traced program that it has in the program. -/
theorem Decls.caps_traced : D.traced.caps c = D.caps c := by
  simp only [Decls.caps, Decls.having, Decls.havingAfter_traced, Decls.fns_traced, List.length_map]

/-- The checks of the capability limits accept the traced program when they accept the program. -/
theorem Program.CapLimited.traced {p : Program} (h : p.CapLimited) : p.traced.CapLimited := by
  refine ⟨fun d hd c hc => ?_, fun c hc => ?_⟩
  · have hd' : d ∈ p.decls.fns.map FnDecl.traced := Decls.fns_traced p.decls ▸ hd
    obtain ⟨d₀, h₀, rfl⟩ := List.mem_map.1 hd'
    show d₀.body.traced.clear _ p.decls.traced (p.decls.traced.caps c) = true
    rw [Decls.caps_traced, Expr.clear_traced]; exact h.1 d₀ h₀ c hc
  · show p.main.traced.clear _ p.decls.traced (p.decls.traced.caps c) = true
    rw [Decls.caps_traced, Expr.clear_traced]; exact h.2 c hc

/-! ## The promise -/

/-- What `without spawn` promises (facts.capabilities and facts.without): in the program where each
start of a task leaves a trace, a call of a function limited so, on arguments and from a state whose
function values start none, leaves none, with any fuel, whatever the order of write-back and the
outside's answers, and however it ends, and neither does the rest of any of its performances. A run
whose `main` is limited so leaves none. A function value that the code is given may start one, and
that is no fact of the code (facts.calls-through-function-values). -/
def Program.StartsNone (p : Program) (fuel : Nat) (input : String) : Prop :=
  ∀ w : WriteBack,
    (∀ name d, p.traced.decls.fn? name = some d → .spawn ∈ d.limits.caps →
      ∀ (n : Nat) (types : List Ty) (rows : List Row) (passed : List Passed) (s : Copy.State),
        (∀ q ∈ passed, q.Clear (.cap .spawn) p.traced.decls (p.decls.caps .spawn)) →
        State.Clear (.cap .spawn) p.traced.decls (p.decls.caps .spawn) s →
        (Eval.call p.traced.decls (Copy.memoryWith w)
          (eval p.traced.decls (Copy.memoryWith w) n) (.function name types rows) passed s).Clear
            (Site.capKept .spawn) p.traced.decls (p.decls.caps .spawn)
            (Value.Clear (.cap .spawn) p.traced.decls (p.decls.caps .spawn)) s.2) ∧
    (.spawn ∈ p.limits.caps → ∀ answers : List String,
      ∀ y ∈ (p.traced.run (Copy.memoryWith w)
        ([], { World.start input with answers }) fuel).world,
        y.asked.filter (·.1 = .spawn) = [])

/-- **Code limited by `without spawn` starts no task** (facts.capabilities): the check of the
capability limits keeps the promise. -/
theorem Program.CapLimited.startsNone {p : Program} (h : p.CapLimited) (fuel : Nat)
    (input : String) : p.StartsNone fuel input := by
  intro w
  have hk := h.traced.kept fuel input .spawn w
  rw [show p.traced.decls.caps .spawn = p.decls.caps .spawn from Decls.caps_traced ..] at hk
  exact ⟨hk.1, fun hc answers y hy => (hk.2 hc answers y hy).1⟩

/-! ## Examples -/

namespace Examples.Starts

private def row : Row := ⟨true, none, [], [], none⟩
private def fn (name : Name) (params : List Param) (body : Expr) : FnDecl :=
  ⟨name, [], [], params, .unit, row, body, {}⟩
private def call (f : Name) (args : List Arg) : Expr := .call (.fnRef f [] []) args .unit

/-- `start` starts a task, `twice` calls it twice, and `apply` calls the function it is given. -/
private def decls : Decls :=
  ⟨[], [], [
    fn "start" [] (.form .spawn .unit),
    fn "twice" [] (.seq (call "start" []) (call "start" [])),
    fn "apply" [⟨.let, "g", .fn [] .unit row, none⟩] (.call (.var "g") [] .unit),
    fn "rest" [] .unit],
    [], [], [], [], []⟩

/-- `main` limited by `without spawn`. -/
private def program (body : Expr) : Program := ⟨decls, body, row, { caps := [.spawn] }, {}⟩

/-- What the traced run of `main` asked of the outside. -/
private def asked (body : Expr) : Option (List (Cap × String)) :=
  ((program body).traced.runCopy 10).world.map World.asked

/-- The limit rejects a `main` that starts a task or calls a function that does, whose traced run
leaves a request for each task. -/
example : ¬ (program (.form .spawn .unit)).CapLimited ∧ ¬ (program (call "twice" [])).CapLimited ∧
    asked (.form .spawn .unit) = some [(.spawn, "task")] ∧
    asked (call "twice" []) = some [(.spawn, "task"), (.spawn, "task")] := by decide

/-- It accepts one that starts none, a closure that it gives to `apply` included, and rejects the
closure that starts one. -/
example : (program (call "apply" [.value (.fnRef "rest" [] [])])).CapLimited ∧
    asked (call "apply" [.value (.fnRef "rest" [] [])]) = some [] ∧
    ¬ (program (call "apply" [.value (.closure [] .unit row (.form .spawn .unit))])).CapLimited ∧
    asked (call "apply" [.value (.closure [] .unit row (.form .spawn .unit))]) =
      some [(.spawn, "task")] := by decide

end Examples.Starts

end Stilt
