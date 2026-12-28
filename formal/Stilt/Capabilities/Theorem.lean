import Stilt.Capabilities
import Stilt.Cycles.Run
import Stilt.Locks.Clear

/-!
# Limited code asks nothing of a capability

facts.capabilities: `without fs` promises that the code reaches no file through its own source.
Here, code that holds no site of a capability `c`, run with any fuel in copy-in, copy-out whatever
its order of write-back and whatever the outside answers, from a state whose function values are
clear of `c`, asks the outside nothing through a native of `c` (`World.AsksNone`), and the rest of
each of its performances, from the world it is resumed in, asks nothing either: `eval_clear`, with
the relation `Site.capKept`. So does a call of a function limited by `without c`, and a run whose
`main` is (`Program.CapLimited.kept`).

A function value that the code is given may have been made anywhere, and what calling it asks is no
fact of the code (facts.calls-through-function-values), so the promise is on values that are clear.
The model has no state for a task, which it runs where it is started, so `without spawn` is a check
of acceptance alone: `World.AsksNone .spawn` says nothing of `task.spawn`.
-/

namespace Stilt

/-- From `x` to `y` nothing was asked of the outside through a native of `c`: the requests of `c`
are those of `x`, and for `console` the output, the standard error and the input not read yet are
`x`'s (facts.capability-natives). -/
def World.AsksNone (c : Cap) (x y : World) : Prop :=
  y.asked.filter (·.1 = c) = x.asked.filter (·.1 = c) ∧
    (c = .console → y.out = x.out ∧ y.err = x.err ∧ y.input = x.input)

namespace World.AsksNone

variable {c : Cap} {x y : World}

theorem refl (x : World) : x.AsksNone c x := ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem trans {z : World} (h₁ : x.AsksNone c y) (h₂ : y.AsksNone c z) : x.AsksNone c z :=
  ⟨h₂.1.trans h₁.1, fun hc => ⟨(h₂.2 hc).1.trans (h₁.2 hc).1, (h₂.2 hc).2.1.trans (h₁.2 hc).2.1,
    (h₂.2 hc).2.2.trans (h₁.2 hc).2.2⟩⟩

/-- An operation that is no native of `c` asks nothing of `c`. -/
theorem run {o : Op} (ho : o.ofCap c = false) {vs : List Value} {v : Value}
    (h : o.run vs x = .ok (v, y)) : x.AsksNone c y := by
  cases o
  case world k =>
    simp only [Op.run] at h
    unfold WorldOp.run at h
    split at h <;> cases h
    case h_5 =>
      have hne := of_decide_eq_false ho
      refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      simp [Ne.symm hne]
    case h_6 => exact refl _
    all_goals exact ⟨rfl, fun hc => absurd hc (of_decide_eq_false ho)⟩
  all_goals
    obtain rfl := (Op.run_world (fun _ h => Op.noConfusion h) h).1
    exact refl _

/-- Holding cells changes no request. -/
theorem holdAll : ∀ (hs : List (Ty × Nat)) (x : World),
    x.AsksNone c (hs.foldl (fun x h => x.modify h fun c => { c with held := true }) x)
  | [], x => refl x
  | h :: hs, x => holdAll hs (x.modify h fun c => { c with held := true })

end World.AsksNone

/-- What code without a site of the capability `c` keeps: nothing is asked of `c`
(facts.capabilities). -/
def Site.capKept (c : Cap) : (Site.cap c).Kept where
  rel := World.AsksNone c
  refl := .refl
  trans := .trans
  run ho h := .run ho h
  letGo _ x := .refl x
  take _ hs x vs y h := by
    unfold World.take at h
    split at h
    · split at h
      · cases h; exact .holdAll hs x
      · cases h
    · cases h
  put _ x _ _ _ := .refl x

/-- What the limits `without c` promise, for the eight capabilities (facts.capabilities and
facts.without). A call of a function limited by `without c`, on arguments and from a state whose
function values are clear of `c`, with any fuel and whatever the order of write-back and the
outside's answers, ends with nothing asked of `c`, however it ends, and so does the rest of each of
its performances, from the world it is resumed in. A run whose `main` is limited asks nothing of
`c`, on any input and with any answers: for `console`, it writes nothing and leaves its whole input
unread.

Missing from facts.capabilities: what `without spawn` promises. A run keeps no trace of the tasks
that it starts, so of `spawn` this says nothing. -/
def Program.CapsKept (p : Program) (fuel : Nat) (input : String) : Prop :=
  ∀ (c : Cap) (w : WriteBack),
    (∀ name d, p.decls.fn? name = some d → c ∈ d.limits.caps →
      ∀ (n : Nat) (types : List Ty) (rows : List Row) (passed : List Passed) (s : Copy.State),
        (∀ q ∈ passed, q.Clear (.cap c) p.decls (p.decls.caps c)) →
        State.Clear (.cap c) p.decls (p.decls.caps c) s →
        (Eval.call p.decls (Copy.memoryWith w) (eval p.decls (Copy.memoryWith w) n)
          (.function name types rows) passed s).Clear (Site.capKept c) p.decls (p.decls.caps c)
            (Value.Clear (.cap c) p.decls (p.decls.caps c)) s.2) ∧
    (c ∈ p.limits.caps → ∀ (answers : List String),
      ∀ y ∈ (p.run (Copy.memoryWith w) ([], { World.start input with answers }) fuel).world,
        y.asked.filter (·.1 = c) = [] ∧
          (c = .console → y.out = "" ∧ y.err = "" ∧ y.input = input))

/-- What a clear outcome ends in, as `main`'s body, keeps to the world it started in. -/
theorem Outcome.Clear.world_leaveBody {S : Site} {K : S.Kept} {D : Decls} {L : List Name}
    {P : Value → Prop} {x : World} : ∀ {o : Outcome Copy.State Value}, o.Clear K D L P x →
      ∀ y ∈ o.leaveBody.world, K.rel x y
  | .done _ _, h, _, hy | .raised _ _, h, _, hy | .jumped (.ret _) _, h, _, hy
  | .jumped .brk _, h, _, hy | .jumped .cont _, h, _, hy => by
    simp only [Outcome.leaveBody, Outcome.world, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h.2.2
  | .panicked _ _, h, _, hy => by
    simp only [Outcome.leaveBody, Outcome.world, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h.2
  | .performed .., _, _, hy | .outOfFuel, _, _, hy | .stuck, _, _, hy => by
    simp [Outcome.leaveBody, Outcome.world] at hy

/-- **Capability limits** (facts.capabilities, facts.without): the checks of `without c` keep its
promise. -/
theorem Program.CapLimited.kept {p : Program} (h : p.CapLimited) (fuel : Nat) (input : String) :
    p.CapsKept fuel input := by
  intro c w
  have hD := Decls.having_closed (.cap c) p.decls
  refine ⟨fun name d hd hc n types rows passed s hp hs => ?_, fun hc answers y hy => ?_⟩
  · exact Eval.Clear.callFn w (eval_clear (Site.capKept c) hD w n) hd
      (h.1 d (List.mem_of_find?_eq_some hd) c hc) types rows hp s hs
  · have hr := eval_clear (Site.capKept c) hD w fuel p.main (h.2 c hc)
      ([], { World.start input with answers }) ⟨.nil, fun _ _ hm => nomatch hm⟩
    have hk := hr.world_leaveBody y hy
    exact ⟨hk.1.trans rfl, fun hc' => hk.2 hc'⟩

end Stilt
