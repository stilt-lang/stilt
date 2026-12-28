import Stilt.Builds.Facts

/-!
# What a stage of code can do

The code that fusion moves is **flat**: it performs no effect, calls no function and holds no
loop (builds.fusion). What moving it can change depends on which variables it reads and sets, on
whether it can panic, and on whether it goes without a check by a proof.
-/

namespace Stilt

namespace Builds

/-- The variables that a statement reads, those that it writes a part of among them. -/
def Stmt.uses : Stmt → List Var
  | .set _ a => a.touched
  | .prim _ _ args _ => pathVars args
  | .len _ x path _ | .read _ x path _ | .get _ x path _ | .refill _ x path _
  | .unique x path => x :: pathVars path
  | .store x path a _ _ | .push x path a _ _ => x :: (pathVars path ++ a.touched)
  | .extent _ x => [x]
  | .print a => pathVars [a]
  | .new _ | .input _ | .panic _ => []

/-- Whether a statement performs an effect, starts a loop, or fills a buffer, which a build does
once it has fused the loops. -/
def Stmt.effect : Stmt → Bool
  | .print _ | .input _ | .extent .. | .refill .. => true
  | _ => false

/-- Whether an operation with this check, which can reject its operands, can panic. -/
def Check.fails : Check → Bool
  | .checked _ => true
  | .proved => false

/-- Whether a statement can panic. -/
def Stmt.fails : Stmt → Bool
  | .prim _ p _ chk => !p.total && chk.fails
  | .len _ _ path chk | .read _ _ path chk | .get _ _ path chk | .store _ path _ chk _
  | .push _ path _ chk _ => path ≠ [] && chk.fails
  | .panic _ => true
  | _ => false

/-- Whether a statement goes without a check, by a proof that it can't fail. -/
def Stmt.trusts : Stmt → Bool
  | .prim _ p _ chk => !p.total && !chk.fails
  | .len _ _ path chk | .read _ _ path chk | .get _ _ path chk | .store _ path _ chk _
  | .push _ path _ chk _ => path ≠ [] && !chk.fails
  | .unique .. => true
  | _ => false

/-- Whether code performs no effect, calls no function and holds no loop. -/
def Code.Flat : Code → Prop
  | .skip | .br _ => True
  | .stmt st => st.effect = false
  | .seq a b | .ite _ a b => a.Flat ∧ b.Flat
  | .block _ c => c.Flat
  | .loop _ | .call .. => False

/-- The variables that flat code reads. -/
def Code.uses : Code → List Var
  | .stmt st => st.uses
  | .seq a b => a.uses ++ b.uses
  | .ite c a b => pathVars [c] ++ (a.uses ++ b.uses)
  | .block _ c | .loop c => c.uses
  | _ => []

/-- The variables that flat code sets. -/
def Code.defs : Code → List Var
  | .stmt st => st.defs
  | .seq a b | .ite _ a b => a.defs ++ b.defs
  | .block _ c | .loop c => c.defs
  | _ => []

/-- Whether flat code can panic. -/
def Code.fails : Code → Bool
  | .stmt st => st.fails
  | .seq a b | .ite _ a b => a.fails || b.fails
  | .block _ c | .loop c => c.fails
  | _ => false

/-- Whether flat code goes without a check. -/
def Code.trusts : Code → Bool
  | .stmt st => st.trusts
  | .seq a b | .ite _ a b => a.trusts || b.trusts
  | .block _ c | .loop c => c.trusts
  | _ => false

/-- The blocks around it that code can leave. -/
def Code.jumps : Code → List Label
  | .seq a b | .ite _ a b => a.jumps ++ b.jumps
  | .block k c => c.jumps.filter (· ≠ k)
  | .loop c => c.jumps
  | .br k => [k]
  | _ => []

/-- The blocks that code holds. -/
def Code.blocks : Code → List Label
  | .seq a b | .ite _ a b => a.blocks ++ b.blocks
  | .block k c => k :: c.blocks
  | .loop c => c.blocks
  | _ => []

/-- A run of flat code, which no number of turns bounds. -/
def flat (c : Code) (s : VState) : Out VState :=
  ByValue.machine.exec (fun _ _ _ s => ⟨.more, s⟩) 0 c s

theorem flat_exec {c : Code} (hc : c.Flat) (call : Nat → List Var → List Opd → VState → Out VState)
    (n : Nat) (s : VState) : ByValue.machine.exec call n c s = flat c s := by
  unfold flat
  induction c generalizing s with
  | skip | stmt | br => rfl
  | loop | call => exact hc.elim
  | seq a b iha ihb =>
    simp only [Machine.exec]
    rw [iha hc.1]
    congr 1
    funext s
    exact ihb hc.2 s
  | ite c a b iha ihb => simp only [Machine.exec]; rw [iha hc.1, ihb hc.2]
  | block k c ih => simp only [Machine.exec]; rw [ih hc]

theorem flat_seq (a b : Code) (s : VState) : flat (a ;; b) s = (flat a s).andThen (flat b) := rfl

theorem flat_block (k : Label) (c : Code) (s : VState) :
    flat (.block k c) s = (flat c s).leaving k := rfl

/-- Two states that hold the same but for the variables `D`. -/
def Same (D : List Var) (v u : VState) : Prop :=
  v.world = u.world ∧ ∀ y, y ∉ D → look v.vars y = look u.vars y

theorem Same.refl (D : List Var) (v : VState) : Same D v v := ⟨rfl, fun _ _ => rfl⟩

theorem Same.symm {D : List Var} {v u : VState} (h : Same D v u) : Same D u v :=
  ⟨h.1.symm, fun y hy => (h.2 y hy).symm⟩

theorem Same.trans {D : List Var} {v u w : VState} (h : Same D v u) (h' : Same D u w) :
    Same D v w := ⟨h.1.trans h'.1, fun y hy => (h.2 y hy).trans (h'.2 y hy)⟩

theorem Same.mono {D D' : List Var} {v u : VState} (h : Same D v u) (hd : ∀ y ∈ D, y ∈ D') :
    Same D' v u := ⟨h.1, fun y hy => h.2 y fun h' => hy (hd y h')⟩

theorem Same.set {D : List Var} {v u : VState} (h : Same D v u) (x : Var) (a : Val) :
    Same D (ByValue.set v x a) (ByValue.set u x a) :=
  ⟨h.1, fun y hy => by
    simp only [ByValue.set, look_put]
    split
    · rfl
    · exact h.2 y hy⟩

theorem Same.set_left {D : List Var} {v u : VState} (h : Same D v u) {x : Var} (hx : x ∈ D)
    (a : Val) : Same D (ByValue.set v x a) u :=
  ⟨h.1, fun y hy => by
    have hne : y ≠ x := fun he => hy (by rw [he]; exact hx)
    simp only [ByValue.set, look_put_ne _ _ hne]
    exact h.2 y hy⟩

theorem Same.set_right {D : List Var} {v u : VState} (h : Same D v u) {x : Var} (hx : x ∈ D)
    (a : Val) : Same D v (ByValue.set u x a) := (h.symm.set_left hx a).symm

/-- Results that are the same stop, or states that are the same but for `D`. -/
def SameStep (D : List Var) : Except Stop VState → Except Stop VState → Prop
  | .ok v, .ok u => Same D v u
  | .error e, .error e' => e = e'
  | _, _ => False

theorem Same.num {D : List Var} {v u : VState} (h : Same D v u) {y : Var} (hy : y ∉ D) :
    ByValue.num v y = ByValue.num u y := by unfold ByValue.num; rw [h.2 y hy]

theorem Same.eval {D : List Var} {v u : VState} (h : Same D v u) {a : Atom}
    (ha : ∀ y ∈ pathVars [a], y ∉ D) : a.eval (ByValue.num v) = a.eval (ByValue.num u) := by
  cases a with
  | num n => rfl
  | var x => exact h.num (ha x (by simp [pathVars]))

theorem Same.nums {D : List Var} {v u : VState} (h : Same D v u) {as : List Atom}
    (ha : ∀ y ∈ pathVars as, y ∉ D) : ByValue.nums v as = ByValue.nums u as :=
  List.map_congr_left fun a hm => h.eval fun y hy => ha y (by
    simp only [pathVars, List.mem_filterMap, List.mem_singleton] at hy ⊢
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨b, hm, hb⟩)

theorem Same.operand {D : List Var} {v u : VState} (h : Same D v u) {a : Opd}
    (ha : ∀ y ∈ a.touched, y ∉ D) : (ByValue.operand v a).1 = (ByValue.operand u a).1 ∧
      Same D (ByValue.operand v a).2 (ByValue.operand u a).2 := by
  cases a with
  | num n => exact ⟨rfl, h⟩
  | copy x => exact ⟨h.2 x (ha x (by simp [Opd.touched])), h⟩
  | take x => exact ⟨h.2 x (ha x (by simp [Opd.touched])), h.set x _⟩

theorem Same.change {D : List Var} {v u : VState} (h : Same D v u) {x : Var} (hx : x ∉ D)
    (is : List Int64) (chk : Check) (leaf : Val → Except Stop Val) :
    SameStep D (ByValue.change v x is chk leaf) (ByValue.change u x is chk leaf) := by
  simp only [ByValue.change, h.2 x hx]
  cases Val.modify chk leaf is (look u.vars x) with
  | error e => rfl
  | ok a => exact h.set x a

/-- **A statement does the same where what it reads is the same.** -/
theorem step_same {D : List Var} {v u : VState} (h : Same D v u) (st : Stmt)
    (he : st.effect = false) (hu : ∀ y ∈ st.uses, y ∉ D) :
    SameStep D (ByValue.step st v) (ByValue.step st u) := by
  have look_case : ∀ (d x : Var) (path : List Atom) (chk : Check) (f : Val → Val),
      (∀ y ∈ x :: pathVars path, y ∉ D) →
      SameStep D (match Val.look chk (ByValue.nums v path) (look v.vars x) with
        | .ok a => .ok (ByValue.set v d (f a)) | .error e => .error e)
        (match Val.look chk (ByValue.nums u path) (look u.vars x) with
        | .ok a => .ok (ByValue.set u d (f a)) | .error e => .error e) := by
    intro d x path chk f hp
    rw [h.nums fun y hy => hp y (by simp [hy]), h.2 x (hp x (by simp))]
    cases Val.look chk (ByValue.nums u path) (look u.vars x) with
    | error e => rfl
    | ok a => exact h.set d _
  cases st with
  | set d a =>
    obtain ⟨h₁, h₂⟩ := h.operand hu
    simp only [ByValue.step, h₁]
    exact h₂.set d _
  | prim d p args chk =>
    simp only [ByValue.step, h.nums hu]
    cases p.eval (ByValue.nums u args) with
    | error k => rfl
    | ok n => exact h.set d _
  | new d => exact h.set d _
  | len d x path chk => exact look_case d x path chk (fun a => .num (.ofNat a.items.length)) hu
  | read d x path chk => exact look_case d x path chk (fun a => .num a.toNum) hu
  | get d x path chk => exact look_case d x path chk id hu
  | store x path a chk skip =>
    obtain ⟨h₁, h₂⟩ := h.operand (a := a) fun y hy => hu y (by simp [Stmt.uses, hy])
    simp only [ByValue.step, h₁, h.nums (as := path) fun y hy => hu y (by simp [Stmt.uses, hy])]
    exact h₂.change (hu x (by simp [Stmt.uses])) _ _ _
  | push x path a chk skip =>
    obtain ⟨h₁, h₂⟩ := h.operand (a := a) fun y hy => hu y (by simp [Stmt.uses, hy])
    simp only [ByValue.step, h₁, h.nums (as := path) fun y hy => hu y (by simp [Stmt.uses, hy])]
    exact h₂.change (hu x (by simp [Stmt.uses])) _ _ _
  | unique x path =>
    simp only [ByValue.step, h.nums (as := path) fun y hy => hu y (by simp [Stmt.uses, hy])]
    exact h.change (hu x (by simp [Stmt.uses])) _ _ _
  | input d => cases he
  | print a => cases he
  | extent d x => cases he
  | refill d x path chk => cases he
  | panic loc => rfl

theorem Same.settle {D : List Var} {v u : VState} {o o' : Except Stop VState} (h : Same D v u)
    (hs : SameStep D o o') : (settle v o).how = (settle u o').how ∧
      Same D (settle v o).state (settle u o').state := by
  match o, o', hs with
  | .ok _, .ok _, hs => exact ⟨rfl, hs⟩
  | .error _, .error _, hs => exact ⟨congrArg Stop.toEnd hs, h⟩

/-- **Flat code does the same where what it reads is the same.** -/
theorem flat_same {D : List Var} {c : Code} (hc : c.Flat) (hu : ∀ y ∈ c.uses, y ∉ D)
    {v u : VState} (h : Same D v u) :
    (flat c v).how = (flat c u).how ∧ Same D (flat c v).state (flat c u).state := by
  induction c generalizing v u with
  | skip | br => exact ⟨rfl, h⟩
  | loop | call => exact hc.elim
  | stmt st => exact h.settle (step_same h st hc hu)
  | seq a b iha ihb =>
    obtain ⟨h₁, h₂⟩ := iha hc.1 (fun y hy => hu y (by simp [Code.uses, hy])) h
    simp only [flat_seq, Out.andThen, h₁]
    cases ha : (flat a u).how with
    | next => exact ihb hc.2 (fun y hy => hu y (by simp [Code.uses, hy])) h₂
    | _ => exact ⟨h₁, h₂⟩
  | ite c a b iha ihb =>
    have ht : ByValue.machine.test c v = ByValue.machine.test c u := by
      change (c.eval (ByValue.num v) != 0) = (c.eval (ByValue.num u) != 0)
      rw [h.eval fun y hy => hu y (by simp [Code.uses, hy])]
    simp only [flat, Machine.exec, ht]
    cases ByValue.machine.test c u with
    | true => exact iha hc.1 (fun y hy => hu y (by simp [Code.uses, hy])) h
    | false => exact ihb hc.2 (fun y hy => hu y (by simp [Code.uses, hy])) h
  | block k c ih =>
    obtain ⟨h₁, h₂⟩ := ih hc hu h
    simp only [flat_block, Out.leaving, h₁]
    split
    · split
      · exact ⟨rfl, h₂⟩
      · exact ⟨h₁, h₂⟩
    · exact ⟨h₁, h₂⟩

/-- A statement with no effect changes only what it sets. -/
theorem step_defs {st : Stmt} (he : st.effect = false) {v u : VState}
    (h : ByValue.step st v = .ok u) : Same st.defs v u := by
  have look_case : ∀ (d x : Var) (path : List Atom) (chk : Check) (f : Val → Val),
      (match Val.look chk (ByValue.nums v path) (look v.vars x) with
        | .ok a => .ok (ByValue.set v d (f a)) | .error e => .error e) = Except.ok u →
      Same [d] v u := by
    intro d x path chk f h
    split at h
    · cases h; exact (Same.refl _ v).set_right (by simp) _
    · cases h
  have hop : ∀ a : Opd, Same a.taken v (ByValue.operand v a).2 := fun a => by
    cases a with
    | num | copy => exact .refl _ v
    | take x => exact (Same.refl _ v).set_right (by simp [Opd.taken]) _
  have hch : ∀ (a : Opd) (x : Var) (is : List Int64) (chk : Check) (leaf : Val → Except Stop Val),
      ByValue.change (ByValue.operand v a).2 x is chk leaf = .ok u → Same (a.taken ++ [x]) v u := by
    intro a x is chk leaf h
    simp only [ByValue.change] at h
    split at h
    · cases h
      exact ((hop a).mono (by simp +contextual)).set_right (by simp) _
    · cases h
  cases st with
  | set d a =>
    cases h
    exact ((hop a).mono (by simp +contextual [Stmt.defs])).set_right (by simp [Stmt.defs]) _
  | prim d p args chk =>
    simp only [ByValue.step] at h
    split at h
    · cases h; exact (Same.refl _ v).set_right (by simp [Stmt.defs]) _
    · cases h
  | new d => cases h; exact (Same.refl _ v).set_right (by simp [Stmt.defs]) _
  | len d x path chk => exact look_case d x path chk (fun a => .num (.ofNat a.items.length)) h
  | read d x path chk => exact look_case d x path chk (fun a => .num a.toNum) h
  | get d x path chk => exact look_case d x path chk id h
  | store x path a chk skip => exact hch a x _ chk _ h
  | push x path a chk skip => exact hch a x _ chk _ h
  | unique x path => exact hch (.num 0) x _ .proved _ h
  | input d => cases he
  | print a => cases he
  | extent d x => cases he
  | refill d x path chk => cases he
  | panic loc => cases h

/-- Flat code changes only what it sets. -/
theorem flat_defs {c : Code} (hc : c.Flat) (v : VState) : Same c.defs v (flat c v).state := by
  induction c generalizing v with
  | skip | br => exact .refl _ v
  | loop | call => exact hc.elim
  | stmt st =>
    change Same st.defs v (settle v (ByValue.step st v)).state
    cases h : ByValue.step st v with
    | error e => exact .refl _ v
    | ok u => exact step_defs hc h
  | seq a b iha ihb =>
    have h₁ := (iha hc.1 v).mono (D' := a.defs ++ b.defs) (by simp +contextual)
    simp only [flat_seq, Out.andThen]
    cases ha : (flat a v).how with
    | next =>
      exact h₁.trans ((ihb hc.2 (flat a v).state).mono (by simp +contextual))
    | _ => exact h₁
  | ite c a b iha ihb =>
    simp only [flat, Machine.exec]
    split
    · exact (iha hc.1 v).mono (by simp +contextual [Code.defs])
    · exact (ihb hc.2 v).mono (by simp +contextual [Code.defs])
  | block k c ih =>
    have := ih hc v
    simp only [flat_block, Out.leaving]
    split
    · split <;> exact this
    · exact this

end Builds

end Stilt
