import Stilt.Locks.Clear

/-!
# A `when`'s block takes no other cell

**No `when` inside a `when`** (shared.locks): code that holds no site of `locks`, run with
any fuel in copy-in, copy-out whatever its order of write-back, from a frame whose function
values are clear of it, holds no cell in any state it reaches that the world it started in
didn't hold, and the rests of its performances, resumed in any world, hold none that world
doesn't. E0430 asks it of every `when`'s block (`Program.Locks`), so a block that holds its
cells never waits on another while it runs: the premise of `Stilt.Shared.Deadlock.Step`, a
task inside a `when` releases before it acquires, under which `no_deadlock` shows that no
system of tasks deadlocks (shared.when-order).

A call through a function value adds nothing to the fact (facts.calls-through-function-values),
so such a call may still lock when the value was made by code that does: the frame's function
values are asked to be clear, and a value that a `when` takes out of a cell is one the
code may not know.

`World.HoldsNoMore x y`: every cell that `y` holds, `x` holds. A cell is a place of the
store, made and never unmade, so a world holds no more than another when no `when` has taken
a cell since. It is what code without a site of `locks` keeps (`Site.locksKept`,
`eval_clear`).
-/

namespace Stilt

/-- Every cell that `y` holds, `x` holds. -/
def World.HoldsNoMore (x y : World) : Prop :=
  ∀ (i : Nat) (c : Cell), y.cells[i]? = some c → c.held = true →
    ∃ c', x.cells[i]? = some c' ∧ c'.held = true

namespace World.HoldsNoMore

variable {x y z : World}

theorem refl (x : World) : x.HoldsNoMore x := fun _ c h hc => ⟨c, h, hc⟩

theorem trans (h₁ : x.HoldsNoMore y) (h₂ : y.HoldsNoMore z) : x.HoldsNoMore z := fun i c h hc =>
  let ⟨_, h', hc'⟩ := h₂ i c h hc
  h₁ i _ h' hc'

/-- A new cell is held by no one. -/
theorem push (h : x.HoldsNoMore y) (u : Ty) (v : Value) : x.HoldsNoMore (y.push u v) := by
  intro i c hc hheld
  simp only [World.push] at hc
  by_cases hi : i < y.cells.length
  · rw [List.getElem?_append_left hi] at hc
    exact h i c hc hheld
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hc
    cases hk : i - y.cells.length with
    | zero => simp only [hk, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc; cases hheld
    | succ n => simp [hk] at hc

theorem letGo_cells : ∀ (bs cs : List Cell) (i : Nat) (c : Cell), (Cell.letGo bs cs)[i]? = some c →
    c.held = true → ∃ c', cs[i]? = some c' ∧ c'.held = true
  | b :: bs, c₀ :: cs, 0, c, h, hc => by
    simp only [Cell.letGo, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨c₀, rfl, ?_⟩
    split at hc
    · cases hc
    · rename_i hn
      revert hn hc
      cases c₀.held <;> simp
  | _ :: bs, _ :: cs, i + 1, c, h, hc => by
    simp only [Cell.letGo, List.getElem?_cons_succ] at h
    simpa using letGo_cells bs cs i c h hc
  | [], cs, i, c, h, hc => by
    simp only [Cell.letGo, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    cases hc
  | _ :: _, [], _, _, h, _ => by simp [Cell.letGo] at h

/-- Letting cells go holds no more. -/
theorem letGo (h : x.HoldsNoMore y) (before : World) : x.HoldsNoMore (before.letGo y) :=
  fun i c hc hheld =>
    let ⟨_, h', hc'⟩ := letGo_cells before.cells y.cells i c hc hheld
    h i _ h' hc'

/-- An operation holds no cell: it leaves the cells, or makes one. -/
theorem run (h : x.HoldsNoMore y) {o : Op} {vs : List Value} {v : Value} {y' : World}
    (hr : o.run vs y = .ok (v, y')) : x.HoldsNoMore y' := by
  cases o
  case world k =>
    rcases WorldOp.run_cells hr with hc | ⟨u, w, _, rfl⟩
    · exact fun i c hi => h i c (hc ▸ hi)
    · exact h.push u w
  all_goals
    simp only [Op.run, Functor.map, Except.map] at hr
    split at hr <;> cases hr
    exact h

end World.HoldsNoMore

/-- What code without a site of `locks` keeps (shared.locks): it holds no cell that wasn't held. -/
def Site.locksKept : Site.locks.Kept where
  rel := World.HoldsNoMore
  refl := .refl
  trans := .trans
  run _ h := (World.HoldsNoMore.refl _).run h
  letGo before x := (World.HoldsNoMore.refl x).letGo before
  take h := nomatch h
  put h := nomatch h

/-- A frame is clear of `locks` when its values are, whatever the cells hold. -/
theorem State.Clear.ofLocks {D : Decls} {L : List Name} {s : Copy.State}
    (hs : Frame.Clear .locks D L s.1) : State.Clear .locks D L s := ⟨hs, fun h => nomatch h⟩

/-- **No `when` inside a `when`** (shared.locks): in a program that passes E0430, the block of
every `when` it writes, as written or instantiated, run with any fuel from a frame whose
function values are clear of `locks`, holds no cell in any state it reaches that its world didn't
hold when it started, and neither do its performances' rests, from the world each is resumed
in. Of shared.when-order, this states that no block waits on a value while it holds one; the
calculus runs one task, so the order among tasks and the output under every handler of
`async` are left out (shared.when-order). -/
theorem Program.Locks.block {p : Program} (hp : p.Locks) (w : WriteBack) (n : Nat) {b : Expr}
    (hb : b ∈ p.whenBlocks) (ts : TySubst) (rs : RowSubst) {s : Copy.State}
    (hs : Frame.Clear .locks p.decls p.decls.locks s.1) :
    (eval p.decls (Copy.memoryWith w) n ((b.substTys ts).substRows rs) s).Clear Site.locksKept
      p.decls p.decls.locks (Value.Clear .locks p.decls p.decls.locks) s.2 :=
  eval_clear Site.locksKept (Decls.having_closed .locks p.decls) w n _
    (by rw [Expr.clear_substRows, Expr.clear_substTys]; exact hp b hb) s (.ofLocks hs)

end Stilt
