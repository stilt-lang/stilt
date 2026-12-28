import Stilt.Counts.Translate.Decode
import Stilt.Counts.Whole

/-!
# Running a piece of code

`Star P s s'`: over values, the program `P` goes from `s` to `s'`. `Site` fixes the call that runs
and its callers, `Site.at` a state of it, and `Post` what the code of an expression has done by the
time that the calculus has an outcome: its value is in a register, or the run is where a jump goes.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

/-- The program goes from a state to another, over values. -/
inductive Star (P : Prog) : State (List Val) Val → State (List Val) Val → Prop
  | refl (s : State (List Val) Val) : Star P s s
  | head {s s₁ s₂ : State (List Val) Val} : step byValue P s = .ok s₁ → Star P s₁ s₂ → Star P s s₂

variable {P : Prog}

theorem Star.trans {s s₁ s₂ : State (List Val) Val} (h : Star P s s₁) (h' : Star P s₁ s₂) :
    Star P s s₂ := by
  induction h with
  | refl => exact h'
  | head hs _ ih => exact .head hs (ih h')

/-- A run of some number of steps. -/
theorem Star.run {s s' : State (List Val) Val} (h : Star P s s') :
    ∃ n, Counts.run byValue P (fun _ => false) n s = (none, s') := by
  induction h with
  | refl s => exact ⟨0, rfl⟩
  | head hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    simp only [Counts.run, Bool.false_eq_true, ite_false, hs]
    exact hn

/-- A run goes one step further, and stops. -/
theorem run_snoc {s' : State (List Val) Val} {e : Stop} : ∀ {n : Nat} {s : State (List Val) Val},
    Counts.run byValue P (fun _ => false) n s = (none, s') → step byValue P s' = .error e →
      Counts.run byValue P (fun _ => false) (n + 1) s = (some e, s')
  | 0, s, h, he => by
    cases h
    simp only [Counts.run, Bool.false_eq_true, ite_false, he]
  | n + 1, s, h, he => by
    simp only [Counts.run, Bool.false_eq_true, ite_false] at h
    rw [Counts.run]
    simp only [Bool.false_eq_true, ite_false]
    cases hs : step byValue P s with
    | ok t => rw [hs] at h; exact run_snoc h he
    | error _ => rw [hs] at h; cases h

/-- From the state `s`, the program comes to an instruction that panics, with the kind `k` in the
world `wd`. -/
def Panics (P : Prog) (s : State (List Val) Val) (k : PanicKind) (wd : World) : Prop :=
  ∃ s', Star P s s' ∧ step byValue P s' = .error (.panic k) ∧ s'.world = wd

theorem Panics.from {s s' : State (List Val) Val} {k : PanicKind} {wd : World}
    (h : Panics P s' k wd) (hs : Star P s s') : Panics P s k wd := by
  obtain ⟨t, h₁, h₂, h₃⟩ := h; exact ⟨t, hs.trans h₁, h₂, h₃⟩

/-! ## The call that runs -/

/-- A call: its function, where what it returns goes, its callers, and the memory's handles. -/
structure Site where
  fn : Nat
  rets : List Nat
  callers : List (Frame Val)
  store : List Val

/-- A state of the call, at a place with registers and a world. -/
def Site.at (K : Site) (pc : Nat) (R : List Val) (wd : World) : State (List Val) Val :=
  ⟨K.store, ⟨K.fn, pc, R, K.rets⟩ :: K.callers, wd⟩

/-- The instruction at a place of a function. -/
def instr? (P : Prog) (f pc : Nat) : Option Instr := P[f]? >>= (·[pc]?)

/-- The code is that of the function from a place on. -/
def CodeAt (P : Prog) (f pc : Nat) (code : List Instr) : Prop :=
  ∀ k i, code[k]? = some i → instr? P f (pc + k) = some i

theorem CodeAt.left {f pc : Nat} {a b : List Instr} (h : CodeAt P f pc (a ++ b)) :
    CodeAt P f pc a := fun k i hi =>
  h k i (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi)

theorem CodeAt.right {f pc : Nat} {a b : List Instr} (h : CodeAt P f pc (a ++ b)) :
    CodeAt P f (pc + a.length) b := fun k i hi => by
  have := h (a.length + k) i (by rw [List.getElem?_append_right (by omega)]; simpa using hi)
  rwa [Nat.add_assoc]

theorem CodeAt.tail {f pc : Nat} {i : Instr} {b : List Instr} (h : CodeAt P f pc (i :: b)) :
    CodeAt P f (pc + 1) b := CodeAt.right (a := [i]) h

theorem CodeAt.head {f pc : Nat} {i : Instr} {b : List Instr} (h : CodeAt P f pc (i :: b)) :
    instr? P f pc = some i := h 0 i rfl

/-- One instruction. -/
theorem Star.one {K : Site} {pc : Nat} {i : Instr} {R : List Val} {wd : World}
    {s : State (List Val) Val} (h : instr? P K.fn pc = some i)
    (he : exec byValue i K.store ⟨K.fn, pc, R, K.rets⟩ K.callers wd = .ok s) :
    Star P (K.at pc R wd) s := by
  refine .head (s₁ := s) ?_ (.refl s)
  have h' : P[K.fn]? >>= (·[pc]?) = some i := h
  simp only [step, Site.at, h', he]

/-- One instruction that panics. -/
theorem Panics.one {K : Site} {pc : Nat} {i : Instr} {R : List Val} {wd : World} {k : PanicKind}
    (h : instr? P K.fn pc = some i)
    (he : exec byValue i K.store ⟨K.fn, pc, R, K.rets⟩ K.callers wd = .error (.panic k)) :
    Panics P (K.at pc R wd) k wd := by
  refine ⟨_, .refl _, ?_, rfl⟩
  have h' : P[K.fn]? >>= (·[pc]?) = some i := h
  simp only [step, Site.at, h', he]

variable {K : Site} {pc r d : Nat} {R : List Val} {wd : World}

theorem Star.num {n : Int64} (h : instr? P K.fn pc = some (.num d n)) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (.num n)) wd) := .one h rfl

theorem Star.copy {x : Nat} (h : instr? P K.fn pc = some (.copy d x)) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (look R x)) wd) := .one h rfl

theorem Star.move {x : Nat} (h : instr? P K.fn pc = some (.move d x)) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put (put R x default) d (look R x)) wd) := .one h rfl

theorem Star.jump {l : Nat} (h : instr? P K.fn pc = some (.jump l)) :
    Star P (K.at pc R wd) (K.at l R wd) := .one h rfl

theorem Star.branch {x l : Nat} {n : Int64} (h : instr? P K.fn pc = some (.branch x l))
    (hx : look R x = .num n) :
    Star P (K.at pc R wd) (K.at (if n = 0 then pc + 1 else l) R wd) :=
  .one h (by simp only [exec, hx, byValue]; rfl)

theorem Star.print {x : Nat} {t : Tree} (h : instr? P K.fn pc = some (.print x))
    (hx : look R x = t.val) :
    Star P (K.at pc R wd) (K.at (pc + 1) R { wd with out := wd.out ++ [t] }) :=
  .one h (by simp only [exec, hx, byValue, t.whole_val]; rfl)

theorem Star.len {x : Nat} {vs : List Val} (h : instr? P K.fn pc = some (.len d x))
    (hx : look R x = .node vs) (hn : vs.length < 2 ^ 63) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (.num (.ofNat vs.length))) wd) :=
  .one h (by
    have h₁ : byValue.len K.store (.node vs) = .ok (.ofNat vs.length) := by
      show lenOf vs.length = _
      rw [lenOf, ite_eq_left hn]
    simp only [exec, hx, h₁]; rfl)

theorem Panics.len {x : Nat} {vs : List Val} (h : instr? P K.fn pc = some (.len d x))
    (hx : look R x = .node vs) (hn : ¬ vs.length < 2 ^ 63) :
    Panics P (K.at pc R wd) .overflow wd :=
  .one h (by
    have h₁ : byValue.len K.store (.node vs) = .error (.panic .overflow) := by
      show lenOf vs.length = _
      rw [lenOf, ite_eq_right hn]
    simp only [exec, hx, h₁]; rfl)

theorem Star.part {x i k : Nat} {n : Int64} {vs : List Val}
    (h : instr? P K.fn pc = some (.part d x i)) (hx : look R x = .node vs) (hi : look R i = .num n)
    (hk : slot? n vs.length = some k) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (vs.getD k default)) wd) :=
  .one h (by
    have h₁ : byValue.part K.store (.node vs) n = .ok (K.store, vs.getD k default) := by
      simp only [byValue, Val.items]
      change (match slot? n vs.length with | some k => _ | none => _) = _
      rw [hk]; rfl
    simp only [exec, hx, hi]
    change (do let (m, w) ← byValue.part K.store (.node vs) n; _) = _
    rw [h₁]; rfl)

theorem Panics.part {x i : Nat} {n : Int64} {vs : List Val}
    (h : instr? P K.fn pc = some (.part d x i)) (hx : look R x = .node vs) (hi : look R i = .num n)
    (hk : slot? n vs.length = none) : Panics P (K.at pc R wd) .bounds wd :=
  .one h (by
    have h₁ : byValue.part K.store (.node vs) n = .error (.panic .bounds) := by
      simp only [byValue, Val.items]
      change (match slot? n vs.length with | some k => _ | none => _) = _
      rw [hk]
    simp only [exec, hx, hi]
    change (do let (m, w) ← byValue.part K.store (.node vs) n; _) = _
    rw [h₁]; rfl)

theorem Star.set {x i y k : Nat} {n : Int64} {vs : List Val}
    (h : instr? P K.fn pc = some (.set x i y)) (hx : look R x = .node vs) (hi : look R i = .num n)
    (hk : slot? n vs.length = some k) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R x (.node (vs.set k (look R y)))) wd) :=
  .one h (by
    have h₁ : ∀ v, byValue.set K.store (.node vs) n v = .ok (K.store, .node (vs.set k v)) := by
      intro v
      simp only [byValue, Val.items]
      change (match slot? n vs.length with | some k => _ | none => _) = _
      rw [hk]; rfl
    simp only [exec, hx, hi]
    change (do let (m, w) ← byValue.set K.store (.node vs) n (look R y); _) = _
    rw [h₁]; rfl)

theorem Panics.set {x i y : Nat} {n : Int64} {vs : List Val}
    (h : instr? P K.fn pc = some (.set x i y)) (hx : look R x = .node vs) (hi : look R i = .num n)
    (hk : slot? n vs.length = none) : Panics P (K.at pc R wd) .bounds wd :=
  .one h (by
    have h₁ : ∀ v, byValue.set K.store (.node vs) n v = .error (.panic .bounds) := by
      intro v
      simp only [byValue, Val.items]
      change (match slot? n vs.length with | some k => _ | none => _) = _
      rw [hk]
    simp only [exec, hx, hi]
    change (do let (m, w) ← byValue.set K.store (.node vs) n (look R y); _) = _
    rw [h₁]; rfl)

theorem Star.push {x y : Nat} {vs : List Val} (h : instr? P K.fn pc = some (.push x y))
    (hx : look R x = .node vs) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R x (.node (vs ++ [look R y]))) wd) :=
  .one h (by simp only [exec, hx, byValue, Val.items]; rfl)

theorem copyAll_vals (σ : List Val) (R : List Val) : ∀ xs : List Nat,
    copyAll byValue R σ xs = .ok (σ, xs.map (look R))
  | [] => rfl
  | x :: xs => by
    simp only [copyAll]
    change (do let (m, ws) ← copyAll byValue R σ xs; _) = _
    rw [copyAll_vals σ R xs]; rfl

theorem Star.node {xs : List Nat} (h : instr? P K.fn pc = some (.node d xs)) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (.node (xs.map (look R)))) wd) :=
  .one h (by simp only [exec, copyAll_vals]; rfl)

theorem nums_vals (R : List Val) : ∀ (xs : List Nat) (ns : List Int64),
    xs.map (look R) = ns.map .num → nums byValue R xs = .ok ns
  | [], [], _ => rfl
  | x :: xs, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [nums, h.1]
    change (do return n :: (← nums byValue R xs)) = _
    rw [nums_vals R xs ns h.2]; rfl

theorem Star.op {xs : List Nat} {g : List Int64 → Except PanicKind Int64} {ns : List Int64}
    {n : Int64} (h : instr? P K.fn pc = some (.op d g xs))
    (hx : xs.map (look R) = ns.map .num) (hn : g ns = .ok n) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d (.num n)) wd) :=
  .one h (by
    simp only [exec, nums_vals R xs ns hx]
    change (do let n ← panics (g ns); _) = _
    rw [hn]; rfl)

theorem Panics.op {xs : List Nat} {g : List Int64 → Except PanicKind Int64} {ns : List Int64}
    {k : PanicKind} (h : instr? P K.fn pc = some (.op d g xs))
    (hx : xs.map (look R) = ns.map .num) (hn : g ns = .error k) :
    Panics P (K.at pc R wd) k wd :=
  .one h (by
    simp only [exec, nums_vals R xs ns hx]
    change (do let n ← panics (g ns); _) = _
    rw [hn]; rfl)

theorem Star.compute {xs : List Nat} {g : List Tree → Except PanicKind Tree} {ts : List Tree}
    {t : Tree} (h : instr? P K.fn pc = some (.compute d g xs))
    (hx : reads byValue K.store R xs = .ok ts) (ht : g ts = .ok t) :
    Star P (K.at pc R wd) (K.at (pc + 1) (put R d t.val) wd) :=
  .one h (by
    simp only [exec, hx]
    change (do let r ← panics (g ts); _) = _
    rw [ht]
    change (do
      let r ← setReg byValue (build byValue K.store t).1 R d (build byValue K.store t).2
      _) = _
    rw [build_value]; rfl)

theorem Panics.compute {xs : List Nat} {g : List Tree → Except PanicKind Tree} {ts : List Tree}
    {k : PanicKind} (h : instr? P K.fn pc = some (.compute d g xs))
    (hx : reads byValue K.store R xs = .ok ts) (ht : g ts = .error k) :
    Panics P (K.at pc R wd) k wd :=
  .one h (by
    simp only [exec, hx]
    change (do let r ← panics (g ts); _) = _
    rw [ht]; rfl)

/-- Emptying registers from `r + 1` on changes nothing at or under `r`. -/
theorem Star.clears : ∀ (n a : Nat) {pc : Nat} {R : List Val},
    CodeAt P K.fn pc ((List.range' a n).map fun x => .num x 0) →
      ∃ R', Star P (K.at pc R wd) (K.at (pc + n) R' wd) ∧ ∀ y < a, look R' y = look R y
  | 0, _, _, R, _ => ⟨R, .refl _, fun _ _ => rfl⟩
  | n + 1, a, pc, R, h => by
    have h' : CodeAt P K.fn pc (.num a 0 :: (List.range' (a + 1) n).map fun x => .num x 0) := by
      simpa [List.range'_succ] using h
    obtain ⟨R', s, hR⟩ := Star.clears n (a + 1) (R := put R a (.num 0)) h'.tail
    refine ⟨R', (Star.num h'.head).trans ?_, fun y hy => ?_⟩
    · rwa [show pc + (n + 1) = pc + 1 + n by omega]
    · rw [hR y (by omega), Builds.look_put_ne _ _ (Nat.ne_of_lt hy)]

/-! ## What the code of an expression does -/

/-- From the state `s`, the program stops at the length of a list of 2^63 elements or more. The
calculus goes through such a list, and no machine holds one. -/
def Vast (P : Prog) (s : State (List Val) Val) : Prop :=
  ∃ s', Star P s s' ∧ step byValue P s' = .error (.panic .overflow) ∧
    ∃ f ∈ s'.frames, ∃ vs, .node vs ∈ f.regs ∧ 2 ^ 63 ≤ vs.length

theorem Vast.from {s s' : State (List Val) Val} (h : Vast P s') (hs : Star P s s') : Vast P s := by
  obtain ⟨t, h₁, h₂⟩ := h; exact ⟨t, hs.trans h₁, h₂⟩

theorem look_mem {vs : List Val} : ∀ {R : List Val} {x : Nat}, look R x = .node vs → .node vs ∈ R
  | [], _, h => by simp only [look] at h; cases h
  | _ :: _, 0, h => h ▸ List.mem_cons_self
  | _ :: R, x + 1, h => List.mem_cons_of_mem _ (look_mem (R := R) (x := x) h)

theorem Vast.len {x : Nat} {vs : List Val} (h : instr? P K.fn pc = some (.len d x))
    (hx : look R x = .node vs) (hn : ¬ vs.length < 2 ^ 63) : Vast P (K.at pc R wd) := by
  obtain ⟨s', hs, he, _⟩ := Panics.len (wd := wd) h hx hn
  -- The step that stops is the first.
  cases hs with
  | refl => exact ⟨_, .refl _, he, _, List.mem_cons_self, vs, look_mem hx, Nat.le_of_not_lt hn⟩
  | head h₁ _ =>
    have h₂ : step byValue P (K.at pc R wd) = .error (.panic .overflow) := by
      have h' : P[K.fn]? >>= (·[pc]?) = some (.len d x) := h
      have h₃ : byValue.len K.store (.node vs) = .error (.panic .overflow) := by
        show lenOf vs.length = _
        rw [lenOf, ite_eq_right hn]
      simp only [step, Site.at, h', exec, hx, h₃]; rfl
    rw [h₂] at h₁; cases h₁

/-- What the code from the state `S`, whose registers are `R`, has done once the calculus has an
outcome. With a value, it is at `fin`, its registers hold what `V` says of the value, those under
`r` that are no variable's are as they were, and the variables have their values. With a jump, it is
where the jump goes, and with a `return`, at an instruction that returns the value and the `inout`
parameters. With a panic, it comes to an instruction that panics alike, when the variables had
their values in some registers. No code of the fragment raises or performs, and of a run without
fuel, or stuck, nothing is said. -/
def Does (P : Prog) (D : Known) (K : Site) (F : Fn) (l : Exits) (Γ : Slots)
    (r fin : Nat) (R : List Val) {α : Type} (V : α → List Val → Prop) (S : State (List Val) Val) :
    Outcome Copy.State α → Prop
  | .done v (ρ, w) => ∃ R' wd', Star P S (K.at fin R' wd') ∧ V v R' ∧ Env D R' ρ Γ ∧
      Keeps Γ r R R' ∧ w.out = text wd'.out
  | .jumped .brk (ρ, w) => ∃ q R' wd', l.1 = some q ∧ Star P S (K.at q R' wd') ∧ Env D R' ρ Γ ∧
      Keeps Γ r R R' ∧ w.out = text wd'.out
  | .jumped .cont (ρ, w) => ∃ q R' wd', l.2 = some q ∧ Star P S (K.at q R' wd') ∧ Env D R' ρ Γ ∧
      Keeps Γ r R R' ∧ w.out = text wd'.out
  | .jumped (.ret v) (ρ, w) => ∃ pc q R' wd', Star P S (K.at pc R' wd') ∧
      instr? P K.fn pc = some (.ret (q :: F.outs)) ∧ q ∉ F.outs ∧ Rep D F.ret v (look R' q) ∧
      Env D R' ρ Γ ∧ w.out = text wd'.out
  | .panicked k (ρ, w) => ∃ R' wd', Panics P S k wd' ∧ Env D R' ρ Γ ∧ w.out = text wd'.out
  | .raised .. | .ended .raisedAfterResume _ | .performed .. => False
  | .outOfFuel | .stuck => True

/-- The code does what the calculus does, unless it comes to a list that no machine holds. -/
def Post (P : Prog) (D : Known) (K : Site) (F : Fn) (l : Exits) (Γ : Slots)
    (r fin : Nat) (R : List Val) {α : Type} (V : α → List Val → Prop) (S : State (List Val) Val)
    (o : Outcome Copy.State α) : Prop :=
  Vast P S ∨ Does P D K F l Γ r fin R V S o

variable {D : Known} {F : Fn} {l : Exits} {Γ : Slots} {r' mid fin : Nat}
  {R' : List Val} {α β : Type} {V : α → List Val → Prop} {W : β → List Val → Prop}
  {S S' : State (List Val) Val}

/-- Code that starts later does what it does from there on. -/
theorem Post.from {o : Outcome Copy.State α} (h : Post P D K F l Γ r' fin R' V S' o)
    (hs : Star P S S') (hk : Keeps Γ r R R') (hr : r ≤ r') : Post P D K F l Γ r fin R V S o := by
  refine h.imp (·.from hs) fun h => ?_
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    exact ⟨R₁, wd₁, hs.trans s, hv, e, hk.trans k hr, hw⟩
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, hs.trans s, e, hk.trans k hr, hw⟩
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, hs.trans s, e, hk.trans k hr, hw⟩
  | .jumped (.ret v) (ρ, w), ⟨pc, q, R₁, wd₁, s, hi, hq, hv, e, hw⟩ =>
    exact ⟨pc, q, R₁, wd₁, hs.trans s, hi, hq, hv, e, hw⟩
  | .panicked k (ρ, w), ⟨R₁, wd₁, s, e, hw⟩ => exact ⟨R₁, wd₁, s.from hs, e, hw⟩
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

/-- **Code after code**: what follows starts where the first ends. -/
theorem Post.bind {m : Outcome Copy.State α} {g : α → Copy.State → Outcome Copy.State β}
    (h : Post P D K F l Γ r mid R V S m) (hr : r ≤ r')
    (hg : ∀ a ρ w R₁ wd₁, V a R₁ → Env D R₁ ρ Γ → Keeps Γ r R R₁ → w.out = text wd₁.out →
      Post P D K F l Γ r' fin R₁ W (K.at mid R₁ wd₁) (g a (ρ, w))) :
    Post P D K F l Γ r fin R W S (m.bind g) := by
  rcases h with h | h
  · exact .inl h
  match m, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    exact (hg v ρ w R₁ wd₁ hv e k hw).from s k hr
  | .jumped .brk (ρ, w), h => exact .inr h
  | .jumped .cont (ρ, w), h => exact .inr h
  | .jumped (.ret v) (ρ, w), h => exact .inr h
  | .panicked k (ρ, w), h => exact .inr h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => exact .inr trivial

end Translate

end Counts

end Stilt
