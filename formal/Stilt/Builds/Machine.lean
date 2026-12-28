import Stilt.Builds.Code

/-!
# Runs

A run of code over a machine, which says what a frame is and what each statement does to it. The
run takes a number, its fuel: how many times each loop may turn and how deep calls may nest. A run
that ends gives the same with more fuel, so a program that never ends is one whose run is out of
fuel for every number, and what it has shown by then is what the world holds.
-/

namespace Stilt

namespace Builds

/-- How a run of code ends: at its end, by a jump out of the block `k`, by a panic, by a fault, or
not yet, when the fuel is out. -/
inductive End where
  | next
  | leave (k : Label)
  | panic (loc : Loc) (kind : Kind)
  | fault
  | more
deriving DecidableEq, Repr

/-- The end that a statement which gives no state brings. -/
def Stop.toEnd : Stop → End
  | .panic loc kind => .panic loc kind
  | .fault => .fault

/-- How a run ended, and the state it ended in. -/
structure Out (σ : Type) where
  how : End
  state : σ

/-- What statements, tests and calls do to a state. A call gives the state that the caller is left
in and the one that the callee starts in, and its end gives the caller's again. -/
structure Machine (σ : Type) where
  step : Stmt → σ → Except Stop σ
  test : Atom → σ → Bool
  enter : Fn → List Var → List Opd → σ → Except Stop (σ × σ)
  leave : Fn → List Var → σ → σ → Except Stop σ

variable {σ : Type}

/-- Goes on with `f` from an end that was reached. -/
def Out.andThen (o : Out σ) (f : σ → Out σ) : Out σ :=
  match o.how with
  | .next => f o.state
  | _ => o

/-- The end of a block `k`, which a jump to `k` reaches. -/
def Out.leaving (o : Out σ) (k : Label) : Out σ :=
  match o.how with
  | .leave j => if j = k then ⟨.next, o.state⟩ else o
  | _ => o

/-- Runs `f` again each time it reaches its end, at most `n` times. -/
def iter (f : σ → Out σ) : Nat → σ → Out σ
  | 0, s => ⟨.more, s⟩
  | n + 1, s => (f s).andThen (iter f n)

/-- The state that a statement gives, or where it stopped. -/
def settle (s : σ) : Except Stop σ → Out σ
  | .ok s' => ⟨.next, s'⟩
  | .error e => ⟨e.toEnd, s⟩

/-- Runs code, with `call` for its calls and `n` turns for each loop. -/
def Machine.exec (M : Machine σ) (call : Nat → List Var → List Opd → σ → Out σ) (n : Nat) :
    Code → σ → Out σ
  | .skip, s => ⟨.next, s⟩
  | .stmt a, s => settle s (M.step a s)
  | .seq a b, s => (exec M call n a s).andThen (exec M call n b)
  | .ite c a b, s => if M.test c s then exec M call n a s else exec M call n b s
  | .block k c, s => (exec M call n c s).leaving k
  | .loop c, s => iter (exec M call n c) n s
  | .br k, s => ⟨.leave k, s⟩
  | .call f refs args, s => call f refs args s

/-- A call of the function `f` of `p`, whose body `body` runs. A body that ends or jumps out of
itself returns. -/
def Machine.callWith (M : Machine σ) (p : Prog) (body : Code → σ → Out σ) (f : Nat)
    (refs : List Var) (args : List Opd) (s : σ) : Out σ :=
  match p[f]? with
  | none => ⟨.fault, s⟩
  | some g =>
    match M.enter g refs args s with
    | .error e => ⟨e.toEnd, s⟩
    | .ok (caller, callee) =>
      let o := body g.body callee
      match o.how with
      | .next | .leave _ => settle o.state (M.leave g refs caller o.state)
      | _ => o

/-- Runs code of the program `p` with `n` for its fuel. -/
def Machine.run (M : Machine σ) (p : Prog) : Nat → Code → σ → Out σ
  | 0 => M.exec (fun _ _ _ s => ⟨.more, s⟩) 0
  | n + 1 => M.exec (M.callWith p (Machine.run M p n)) (n + 1)

end Builds

end Stilt
