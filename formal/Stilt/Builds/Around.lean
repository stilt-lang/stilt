import Stilt.Builds.FusionRuns

/-!
# Fusion, in the code around it

What runs after two loops that a build runs as one must not read what the loops lose: the list, and
what the first computed when the second can stop early (builds.fusion). `Fuses` carries the set of
variables that may differ through any code: sequences, branches, loops around the two, and calls.
A variable leaves the set where code sets it, so a loop around the two may set again, in each turn,
what the last turn lost.
-/

namespace Stilt

namespace Builds

/-- What the two loops lose. -/
def Loops.lost (p : Loops) : List Var :=
  [p.l, p.i, p.n, p.t] ++ if p.turn.jumps = [] then [] else p.makes

theorem Loops.lost_iff (p : Loops) (x : Var) : x ∈ p.lost ↔ p.Lost x := by
  unfold Loops.lost Loops.Lost Loops.Early
  split <;> simp_all [or_assoc]

/-- What the two loops read of the code around them. -/
def Loops.reads (p : Loops) : List Var := p.setup.uses ++ (p.make.reads p.l ++ p.turn.uses)

/-- `Fuses N D L c c' D'`: a build may make `c'` of `c` by running loops as one, from states that
may differ at the variables `D`, to states that may differ at `D'`, and at `L k` where a jump leaves
to `k`. `N f` is how many parameters the function `f` takes `inout`. -/
inductive Fuses (N : Nat → Nat) :
    List Var → (Label → List Var) → Code → Code → List Var → Prop where
  | loops {D L p} (h : Loops.Legal p) (hD : ∀ x ∈ p.reads, x ∉ D)
      (hL : ∀ k ∈ p.turn.jumps, ∀ x ∈ D ++ p.lost, x ∈ L k) :
      Fuses N D L p.before p.after (D ++ p.lost)
  | skip {D L} : Fuses N D L .skip .skip D
  | stmt {D L D' st} (hu : ∀ x ∈ st.uses, x ∉ D) (hd : ∀ x ∈ D, x ∈ D' ∨ x ∈ st.defs) :
      Fuses N D L (.stmt st) (.stmt st) D'
  | seq {D L D₁ D' a a' b b'} (ha : Fuses N D L a a' D₁) (hb : Fuses N D₁ L b b' D') :
      Fuses N D L (a ;; b) (a' ;; b') D'
  | ite {D L D' c a a' b b'} (hc : ∀ x ∈ pathVars [c], x ∉ D) (ha : Fuses N D L a a' D')
      (hb : Fuses N D L b b' D') : Fuses N D L (.ite c a b) (.ite c a' b') D'
  | block {D L D' k c c'} (h : Fuses N D (fun j => if j = k then D' else L j) c c' D') :
      Fuses N D L (.block k c) (.block k c') D'
  | loop {D L D' c c'} (h : Fuses N D L c c' D) : Fuses N D L (.loop c) (.loop c') D'
  | br {D L D' k} (h : ∀ x ∈ D, x ∈ L k) : Fuses N D L (.br k) (.br k) D'
  | call {D L f refs args} (hr : ∀ x ∈ refs, x ∉ D) (ha : ∀ a ∈ args, ∀ x ∈ a.touched, x ∉ D)
      (hn : refs.length ≤ N f) : Fuses N D L (.call f refs args) (.call f refs args) D
  | weaken {D L D₁ D₁' D' c c'} (hD : ∀ x ∈ D, x ∈ D₁) (hD' : ∀ x ∈ D₁', x ∈ D')
      (h : Fuses N D₁ L c c' D₁') : Fuses N D L c c' D'

/-- A program whose functions a build made of another's, of which none returns by an `inout`
parameter what may differ. -/
structure FusesProg (N : Nat → Nat) (prog prog' : Prog) : Prop where
  size : prog.length = prog'.length
  fns : ∀ (i : Nat) (g g' : Fn), prog[i]? = some g → prog'[i]? = some g' → g'.lists = g.lists ∧
    ∃ D', Fuses N [] (fun _ => D') g.body g'.body D' ∧ ∀ x ∈ D', N i ≤ x

/-- Ends that agree but for the variables that may differ. -/
def EndsAlike (D' : List Var) (L : Label → List Var) (O F : Out VState) : Prop :=
  F.how = O.how ∧ F.state.world = O.state.world ∧
    match O.how with
    | .next => Same D' O.state F.state
    | .leave k => Same (L k) O.state F.state
    | _ => True

/-- A run of `c` from `v` meets no fault. -/
def Sound (prog : Prog) (c : Code) (v : VState) : Prop :=
  ∀ n, (ByValue.machine.run prog n c v).how ≠ .fault

theorem Same.nil {v u : VState} (h : Same [] v u) (D : List Var) : Same D v u :=
  h.mono fun _ h => by cases h

/-- What a statement sets is the same after it, whatever was there. -/
theorem step_same_defs {D D' : List Var} {v u : VState} (h : Same D v u) (st : Stmt)
    (hu : ∀ x ∈ st.uses, x ∉ D) (hd : ∀ x ∈ D, x ∈ D' ∨ x ∈ st.defs) :
    SameStep D' (ByValue.step st v) (ByValue.step st u) := by
  have hset : ∀ {v u : VState} (d : Var) (a : Val), Same D v u → (∀ x ∈ D, x ∈ D' ∨ x = d) →
      Same D' (ByValue.set v d a) (ByValue.set u d a) := by
    intro v u d a h hd
    refine ⟨h.1, fun x hx => ?_⟩
    simp only [ByValue.set, look_put]
    split
    · rfl
    · rename_i hne
      exact h.2 x fun hm => (hd x hm).elim hx hne
  have look_case : ∀ (d x : Var) (path : List Atom) (chk : Check) (f : Val → Val),
      (∀ y ∈ x :: pathVars path, y ∉ D) → (∀ x ∈ D, x ∈ D' ∨ x = d) →
      SameStep D' (match Val.look chk (ByValue.nums v path) (look v.vars x) with
        | .ok a => .ok (ByValue.set v d (f a)) | .error e => .error e)
        (match Val.look chk (ByValue.nums u path) (look u.vars x) with
        | .ok a => .ok (ByValue.set u d (f a)) | .error e => .error e) := by
    intro d x path chk f hp hd
    rw [h.nums fun y hy => hp y (by simp [hy]), h.2 x (hp x (by simp))]
    cases Val.look chk (ByValue.nums u path) (look u.vars x) with
    | error e => rfl
    | ok a => exact hset d _ h hd
  have hone : ∀ d, st.defs = [d] → ∀ x ∈ D, x ∈ D' ∨ x = d := fun d he x hx =>
    (hd x hx).imp id fun h => by rw [he] at h; exact List.mem_singleton.1 h
  -- A statement that writes a part of a variable, or moves out of one, reads it.
  have hrest : (∀ x ∈ st.defs, x ∈ st.uses) → st.effect = false →
      SameStep D' (ByValue.step st v) (ByValue.step st u) := by
    intro hsub he
    have hDD : ∀ x ∈ D, x ∈ D' := fun x hx =>
      (hd x hx).resolve_right fun h => hu x (hsub x h) hx
    have := step_same h st he hu
    revert this
    cases ByValue.step st v <;> cases ByValue.step st u <;> intro this
    · exact this
    · exact this
    · exact this
    · exact Same.mono this hDD
  cases st with
  | set d a =>
    obtain ⟨h₁, h₂⟩ := h.operand hu
    simp only [ByValue.step, h₁]
    refine hset d _ h₂ fun x hx => (hd x hx).imp id fun h => ?_
    simp only [Stmt.defs, List.mem_append, List.mem_singleton] at h
    exact h.resolve_left fun h => hu x (a.taken_touched x h) hx
  | prim d p args chk =>
    simp only [ByValue.step, h.nums hu]
    cases p.eval (ByValue.nums u args) with
    | error k => rfl
    | ok n => exact hset d _ h (hone d rfl)
  | new d => exact hset d _ h (hone d rfl)
  | len d x path chk =>
    exact look_case d x path chk (fun a => .num (.ofNat a.items.length)) hu (hone d rfl)
  | read d x path chk => exact look_case d x path chk (fun a => .num a.toNum) hu (hone d rfl)
  | get d x path chk | refill d x path chk => exact look_case d x path chk id hu (hone d rfl)
  | extent d x =>
    simp only [ByValue.step, h.2 x (hu x (by simp [Stmt.uses]))]
    split
    · exact hset d _ h (hone d rfl)
    · rfl
  | store x path a chk skip | push x path a chk skip =>
    refine hrest (fun y hy => ?_) rfl
    simp only [Stmt.defs, Stmt.uses, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hy ⊢
    exact hy.elim (fun h => .inr (.inr (a.taken_touched y h))) .inl
  | unique x path => exact hrest (by simp [Stmt.defs, Stmt.uses]) rfl
  | input d =>
    have := hset d (.num (v.world.input.headD 0)) h (hone d rfl)
    simp only [ByValue.step]
    refine ⟨by rw [h.1], fun x hx => ?_⟩
    rw [← h.1]
    exact this.2 x hx
  | print a =>
    have hDD : ∀ x ∈ D, x ∈ D' := fun x hx => (hd x hx).resolve_right (by simp [Stmt.defs])
    simp only [ByValue.step, h.1, h.eval hu]
    exact ⟨rfl, fun x hx => h.2 x fun hm => hx (hDD x hm)⟩
  | panic loc => rfl

end Builds

end Stilt
