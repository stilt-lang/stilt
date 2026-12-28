import Stilt.Counts.Kept

/-!
# Storage of a binding's own

A **claim** says which registers hold storage of their own before each instruction of each function
(facts.own-storage), and which of the values that a function returns do. `Claims.Holds` checks one:
a new object is its register's own, a move passes it on, and a copy ends it for both. A call passes
it on for what it moves, so a caller claims a parameter for its callee only when its argument has
storage of its own: a new object, a last use, or one that `own` copied first (facts.copy-at-call).

The check is by the instructions of the machine. That of the Reference reads a body in source order,
and `Stilt.Alloc` has it.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put)

/-- Which registers hold storage of their own, by function and place, and which of a function's
returned values do, by function and position. -/
structure Claims where
  held : Nat → Nat → List Var
  gives : Nat → List Nat

/-- The register that an instruction gives storage of its own, when those of `O` have theirs. -/
def Instr.made (O : List Var) : Instr → Option Var
  | .node d _ | .rebuild d _ _ => some d
  | .set x _ _ | .push x _ | .own x => some x
  | .move d x => if x ∈ O then some d else none
  | _ => none

/-- What the claim `C` must say of the instruction `i`, at the place `pc` of the function `f`: each
register that it names next was given storage of its own, or had it and was neither copied nor
changed. -/
def Claims.Fits (C : Claims) (f pc : Nat) (i : Instr) : Prop :=
  match i with
  | .call g xs ys => xs.Nodup ∧ ys.Nodup ∧
      (∀ k ∈ C.held g 0, ∃ x ∈ C.held f pc, xs[k]? = some x) ∧
      ∀ x ∈ C.held f (pc + 1),
        (∃ k ∈ C.gives g, ys[k]? = some x) ∨ x ∈ C.held f pc ∧ x ∉ xs ∧ x ∉ ys
  | .ret xs => xs.Nodup ∧ ∀ k ∈ C.gives f, ∃ x ∈ C.held f pc, xs[k]? = some x
  | i => ∀ to ∈ i.to pc, ∀ x ∈ C.held f to, i.made (C.held f pc) = some x ∨
      x ∈ C.held f pc ∧ x ∉ i.copied ∧ x ∉ i.changed

instance (C : Claims) (f pc : Nat) (i : Instr) : Decidable (C.Fits f pc i) := by
  cases i <;> unfold Claims.Fits <;> infer_instance

/-- The claim holds of a program: of each instruction, and of its first function, which starts with
no value. -/
structure Claims.Holds (C : Claims) (P : Prog) : Prop where
  start : C.held 0 0 = []
  fits : ∀ f pc i, P[f]? >>= (·[pc]?) = some i → C.Fits f pc i

/-- A check that a claim holds. -/
def Claims.check (C : Claims) (P : Prog) : Bool :=
  C.held 0 0 == [] && P.zipIdx.all fun (c, f) => c.zipIdx.all fun (i, pc) => decide (C.Fits f pc i)

theorem Claims.check_holds {C : Claims} {P : Prog} (h : C.check P = true) : C.Holds P := by
  simp only [Claims.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun f pc i hi => ?_⟩
  obtain ⟨c, hc, hi⟩ := Option.bind_eq_some_iff.1 hi
  exact h.2 (c, f) (List.mem_zipIdx_iff_getElem?.2 hc) (i, pc) (List.mem_zipIdx_iff_getElem?.2 hi)

/-! ## What a claim says of a state -/

/-- How many references to the object at `b` the calls hold. -/
def refsIn (b : Nat) (fs : List (Frame Word)) : Nat := (fs.flatMap (·.regs)).count (.ref b)

theorem refsIn_cons (b : Nat) (f : Frame Word) (fs : List (Frame Word)) :
    refsIn b (f :: fs) = f.regs.count (.ref b) + refsIn b fs := by
  simp [refsIn, List.count_append]

/-- `w` is the one reference there is to its object, which is no handle's. -/
def Alone (s : State Mem Word) (w : Word) : Prop :=
  ∃ b, w = .ref b ∧ Loose s.mem b ∧ refsIn b s.frames ≤ 1

/-- The registers that the claim names hold their own storage in the calls that wait for `g` to
return: each does, or `g` gives it one that does. -/
def Waits (C : Claims) (P : Word → Prop) : (fn : Nat) → (rets : List Var) → List (Frame Word) → Prop
  | _, _, [] => True
  | fn, rets, f :: fs => rets.Nodup ∧
      (∀ x ∈ C.held f.fn f.pc, (∃ k ∈ C.gives fn, rets[k]? = some x) ∨
        x ∉ rets ∧ P (look f.regs x)) ∧ Waits C P f.fn f.rets fs

/-- The registers that the claim names hold their own storage, in every call. -/
def Claimed (C : Claims) (s : State Mem Word) : Prop :=
  match s.frames with
  | [] => True
  | f :: fs => (∀ x ∈ C.held f.fn f.pc, Alone s (look f.regs x)) ∧
      Waits C (Alone s) f.fn f.rets fs

theorem Waits.imp {C : Claims} {P Q : Word → Prop} : ∀ {fs : List (Frame Word)} {fn : Nat}
    {rets : List Var}, Waits C P fn rets fs →
      (∀ f ∈ fs, ∀ x, P (look f.regs x) → Q (look f.regs x)) → Waits C Q fn rets fs
  | [], _, _, _, _ => trivial
  | f :: _, _, _, ⟨hn, h, hw⟩, hi =>
    ⟨hn, fun x hx => (h x hx).imp id fun h => ⟨h.1, hi f List.mem_cons_self x h.2⟩,
      hw.imp fun f hf => hi f (List.mem_cons_of_mem _ hf)⟩

theorem refsIn_of_mem {b : Nat} {f : Frame Word} {x : Var} (h : look f.regs x = .ref b) :
    ∀ {fs : List (Frame Word)}, f ∈ fs → 1 ≤ refsIn b fs
  | g :: fs, hf => by
    rw [refsIn_cons]
    rcases List.mem_cons.1 hf with rfl | hf
    · have := look_count h; omega
    · have := refsIn_of_mem h hf; omega

/-! ## Each step keeps a claim -/

variable {C : Claims} {m : Mem} {f f' : Frame Word} {fs : List (Frame Word)} {wd wd' : World}
  {m' : Mem} {i : Instr}

/-- An instruction that doesn't leave the call keeps what is alone, but in what it copies. -/
theorem Stays.alone (h : Stays i m f m' f') {w : Word} (hw : Alone ⟨m, f :: fs, wd⟩ w)
    (hc : ∀ y ∈ i.copied, look f.regs y ≠ w) : Alone ⟨m', f' :: fs, wd'⟩ w := by
  obtain ⟨b, rfl, l, hr⟩ := hw
  obtain ⟨l', hc'⟩ := h.loose b l hc
  refine ⟨b, rfl, l', ?_⟩
  rw [refsIn_cons] at hr ⊢; omega

/-- **An instruction keeps the claim**, when it gives the register that it makes storage of its
own. -/
theorem Stays.claimed (h : Stays i m f m' f') (hi : i.leaves = false)
    (hf : C.Fits f.fn f.pc i) (hs : Claimed C ⟨m, f :: fs, wd⟩)
    (hmade : ∀ d, i.made (C.held f.fn f.pc) = some d → Alone ⟨m', f' :: fs, wd'⟩ (look f'.regs d)) :
    Claimed C ⟨m', f' :: fs, wd'⟩ := by
  obtain ⟨h₁, h₂⟩ := hs
  have hf' : ∀ to ∈ i.to f.pc, ∀ x ∈ C.held f.fn to, i.made (C.held f.fn f.pc) = some x ∨
      x ∈ C.held f.fn f.pc ∧ x ∉ i.copied ∧ x ∉ i.changed := by
    cases i <;> first | exact hf | cases hi
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [h.fn] at hx
    rcases hf' _ h.pc x hx with hm | ⟨ho, hc, hn⟩
    · exact hmade x hm
    · rw [h.same x hn]
      refine h.alone (h₁ x ho) fun y hy he => ?_
      obtain ⟨b, hb, _, hr⟩ := h₁ x ho
      have hne : y ≠ x := fun e => hc (e ▸ hy)
      have := look_two hne hb (he.trans hb)
      rw [refsIn_cons] at hr; omega
  · rw [h.fn, h.rets]
    refine h₂.imp fun g hg x ha => h.alone ha fun y _ he => ?_
    obtain ⟨b, hb, _, hr⟩ := ha
    have h₃ := refsIn_of_mem hb hg
    have h₄ := look_count (he.trans hb)
    rw [refsIn_cons] at hr; omega

end Counts

end Stilt
