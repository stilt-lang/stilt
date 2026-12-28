import Stilt.Counts.Claimed

/-!
# Writes in place copy nothing

`run_owns`: at each step of a run, a register that a right claim names holds an object whose count
is 1, so the test of a write to it gives back the memory as it was. `limited_makes_nothing`: a
function whose every instruction is quiet, given what the claim says, makes no object
(facts.in-place-promise). An address is never used twice here, so the length of the heap is the
number of objects that a run has made.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put slot?)

variable {m m' : Mem} {σ : List Val} {ps : List Pair} {w x r : Word} {v : Val} {ws : List Word}

/-! ## Operations that make no object -/

theorem Mem.dup_made (h : m.dup w = .ok m') : m'.heap.length = m.heap.length := by
  cases w with
  | num n => cases h; rfl
  | ref a =>
    unfold Mem.dup at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Except.ok.injEq] at h
      subst h; exact dup_length m.heap (.ref a)

theorem Mem.dropN_made : ∀ (n : Nat) {m m' : Mem} (ws : List Word), Mem.dropN n m ws = .ok m' →
    m'.heap.length = m.heap.length
  | 0, _, _, _, h => by cases h; rfl
  | _ + 1, _, _, [], h => by cases h; rfl
  | n + 1, _, _, .num _ :: ws, h => Mem.dropN_made n ws h
  | n + 1, m, _, .ref a :: ws, h => by
    simp only [Mem.dropN] at h
    split at h
    · cases h
    · exact (Mem.dropN_made n _ h).trans (letGo_length ..)

theorem Mem.drop_made (h : m.drop ws = .ok m') : m'.heap.length = m.heap.length :=
  Mem.dropN_made _ _ h

theorem Mem.edit_made {f : List Word → List Word × List Word} (h : m.edit x f = .ok m') :
    m'.heap.length = m.heap.length := by
  cases x with
  | num n => cases h
  | ref a =>
    simp only [Mem.edit] at h
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · exact (Mem.drop_made h).trans (by simp)
      · cases h

/-- **The test of a write to what nothing else holds copies nothing**: it gives the memory and the
object that it was given. -/
theorem Sound.own_alone (s : Sound m σ ((w, v) :: ps)) (hf : Fresh m (words ps) w) :
    Counts.counted.own m w = .ok (m, w) := by
  obtain ⟨b, rfl, _, _⟩ := id hf
  obtain ⟨c, hc, h1, hh⟩ := s.count_one hf
  show m.own (.ref b) = _
  simp [Mem.own, hc, h1, hh]

/-- Building in the memory of what nothing else holds makes no object (values.consumed-parameters):
the last use of a value, passed on, leaves its memory to what is built. -/
theorem Sound.rebuild_alone (s : Sound m σ ((w, v) :: ps)) (hf : Fresh m (words ps) w)
    (h : Counts.counted.rebuild m w ws = .ok (m', r)) : m'.heap.length = m.heap.length := by
  obtain ⟨b, rfl, _, _⟩ := id hf
  obtain ⟨c, hc, h1, hh⟩ := s.count_one hf
  have h' : m.rebuild (.ref b) ws = .ok (m', r) := h
  simp only [Mem.rebuild, hc, h1, hh, not_false_eq_true, and_self, ite_true] at h'
  split at h'
  · rename_i h₂; cases h'; exact Mem.edit_made h₂
  · cases h'

theorem copy_made (h : counted.copy m w = .ok (m', r)) : m'.heap.length = m.heap.length := by
  obtain ⟨m₁, h₁, h₂⟩ := bind_ok.1 h
  cases h₂; exact Mem.dup_made h₁

theorem part_made {i : Int64} (h : counted.part m x i = .ok (m', r)) :
    m'.heap.length = m.heap.length := by
  obtain ⟨ws, _, h₂⟩ := bind_ok.1 h
  cases hk : slot? i ws.length with
  | none => rw [hk] at h₂; cases h₂
  | some k =>
    rw [hk] at h₂
    obtain ⟨m₁, h₃, h₄⟩ := bind_ok.1 h₂
    cases h₄; exact Mem.dup_made h₃

theorem set_made {i : Int64} (ho : counted.own m x = .ok (m, x))
    (h : counted.set m x i w = .ok (m', r)) : m'.heap.length = m.heap.length := by
  obtain ⟨ws, _, h₂⟩ := bind_ok.1 h
  cases hk : slot? i ws.length with
  | none => rw [hk] at h₂; cases h₂
  | some k =>
    rw [hk] at h₂
    obtain ⟨⟨m₁, x₁⟩, h₃, h₄⟩ := bind_ok.1 h₂
    have h₃' : counted.own m x = .ok (m₁, x₁) := h₃
    rw [ho] at h₃'; cases h₃'
    obtain ⟨m₂, h₅, h₆⟩ := bind_ok.1 h₄
    cases h₆; exact Mem.edit_made h₅

theorem swap_made (h : counted.swap m x w = .ok (m', r)) : m'.heap.length = m.heap.length := by
  have h' : m.swap x w = .ok (m', r) := h
  cases x with
  | num n => cases h'
  | ref a =>
    simp only [Mem.swap] at h'
    cases hc : m.heap.cell? a with
    | none => simp [hc] at h'
    | some c =>
      simp only [hc] at h'
      split at h'
      · cases h'; simp
      · cases h'

theorem copyAll_made {rs : List Word} : ∀ (xs : List Var) {m m' : Mem} {ws : List Word},
    copyAll counted rs m xs = .ok (m', ws) → m'.heap.length = m.heap.length
  | [], _, _, _, h => by cases h; rfl
  | x :: xs, _, _, _, h => by
    simp only [copyAll] at h
    obtain ⟨⟨m₁, w⟩, h₁, h₂⟩ := bind_ok.1 h
    obtain ⟨⟨m₂, ws₂⟩, h₃, h₄⟩ := bind_ok.1 h₂
    cases h₄; exact (copyAll_made xs h₃).trans (copy_made h₁)

theorem setReg_made {rs rs' : List Word} {d : Var} (h : setReg counted m rs d w = .ok (m', rs')) :
    m'.heap.length = m.heap.length := Mem.drop_made (setReg_ok h).1

theorem setRegs_made : ∀ (ds : List Var) {m m' : Mem} {rs rs' ws : List Word},
    setRegs counted m rs ds ws = .ok (m', rs') → m'.heap.length = m.heap.length
  | [], _, _, _, _, _, h => by
    simp only [setRegs] at h
    obtain ⟨m₁, h₁, h₂⟩ := bind_ok.1 h
    cases h₂; exact Mem.drop_made h₁
  | _ :: _, _, _, _, _, [], h => by cases h; rfl
  | d :: ds, _, _, _, _, w :: ws, h => by
    simp only [setRegs] at h
    obtain ⟨⟨m₁, rs₁⟩, h₁, h₂⟩ := bind_ok.1 h
    exact (setRegs_made ds h₂).trans (setReg_made h₁)

/-! ## Instructions that make no object -/

/-- Whether an instruction makes no object, when the registers of `O` hold storage of their own: it
isn't a list literal, a new handle, an append or an operation that may give a string, and what it
writes to is one of `O`, whose object it doesn't put in itself. -/
def Instr.quiet (O : List Var) : Instr → Bool
  | .node .. | .share .. | .push .. | .compute .. => false
  | .rebuild _ x xs => decide (x ∈ O ∧ x ∉ xs)
  | .set x _ y => decide (x ∈ O ∧ x ≠ y)
  | .own x => decide (x ∈ O)
  | _ => true

variable {g : Frame Pair} {gs : List (Frame Pair)} {wd : World} {i : Instr}
  {st : State Mem Word} {O : List Var} {y : Var}

/-- What is alone in a register is fresh beside all that the calls hold but it. -/
theorem Alone.fresh (h : Alone ⟨m, g.map (·.1) :: gs.map (Frame.map (·.1)), wd⟩
    (look (words g.regs) y)) :
    Fresh m (words (put g.regs y default ++ holds gs)) (look g.regs y).1 := by
  obtain ⟨b, hb, l, hr⟩ := h
  refine ⟨b, (look_words ..).symm.trans hb, l, List.count_eq_zero.1 ?_⟩
  have h₁ := put_count g.regs y default b
  rw [← look_words, one_eq hb, show one (default : Pair).1 b = 0 from rfl] at h₁
  rw [refsIn_cons, refsIn_map] at hr
  have h₂ : (g.map (·.1)).regs = words g.regs := rfl
  rw [h₂] at hr
  simp only [words, List.map_append, List.count_append] at h₁ hr ⊢
  omega

/-- What stays fresh when another reference is counted. -/
theorem Fresh.copied (h : Fresh m ws x) (hc : counted.copy m w = .ok (m', r))
    (hne : w ≠ x) : Fresh m' (r :: ws) x := by
  obtain ⟨b, rfl, l, hn⟩ := h
  obtain ⟨l', rfl⟩ := copy_loose hc l
  exact ⟨b, rfl, l', by simp only [List.mem_cons, not_or]; exact ⟨fun h => hne h.symm, hn⟩⟩

/-- **A quiet instruction makes no object.** -/
theorem exec_quiet (s : Sound m σ (g.regs ++ holds gs)) (hq : i.quiet O = true)
    (ho : ∀ x ∈ O, Alone ⟨m, g.map (·.1) :: gs.map (Frame.map (·.1)), wd⟩ (look (words g.regs) x))
    (h : exec counted i m (g.map (·.1)) (gs.map (Frame.map (·.1))) wd = .ok st) :
    st.mem.heap.length = m.heap.length := by
  have hin : ∀ q ∈ g.regs, q ∈ g.regs ++ holds gs := fun q hq => List.mem_append_left _ hq
  -- Two registers that hold the same object count for two references to it.
  have apart : ∀ {x y}, x ∈ O → y ≠ x → look (words g.regs) y ≠ look (words g.regs) x := by
    intro x y hx hne he
    obtain ⟨b, hb, _, hr⟩ := ho x hx
    have := look_two hne hb (he.trans hb)
    rw [refsIn_cons] at hr
    have h₂ : (g.map (·.1)).regs = words g.regs := rfl
    rw [h₂] at hr; omega
  have sets : ∀ {m₁ d w} {ws : List Word} {wd : World} {s : State Mem Word},
      (setReg counted m₁ ws d w >>= fun r => Except.ok
        (⟨r.1, ⟨g.fn, g.pc + 1, r.2, g.rets⟩ :: gs.map (Frame.map (·.1)), wd⟩ :
          State Mem Word)) = .ok s → s.mem.heap.length = m₁.heap.length := by
    intro m₁ d w ws wd s h
    obtain ⟨⟨m₂, rs₂⟩, h₁, h₂⟩ := bind_ok.1 h
    cases h₂; exact setReg_made h₁
  cases i with
  | node | share | push | compute => cases hq
  | num d n => exact sets h
  | op d f xs =>
    obtain ⟨ns, _, h⟩ := bind_ok.1 h
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    exact sets h
  | copy d x =>
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    exact (sets h).trans (copy_made h₁)
  | move d x => exact sets h
  | part d x k =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    exact (sets h).trans (part_made h₁)
  | len d x => obtain ⟨n, _, h⟩ := bind_ok.1 h; exact sets h
  | input d => exact sets (wd := { wd with input := wd.input.tail }) h
  | print x => obtain ⟨n, _, h⟩ := bind_ok.1 h; cases h; rfl
  | jump l => cases h; rfl
  | branch x l => obtain ⟨n, _, h⟩ := bind_ok.1 h; cases h; rfl
  | call f xs ys => cases h; rfl
  | swap x y =>
    simp only [exec] at h
    split at h
    · cases h
    · obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
      cases h; exact swap_made h₂
  | own x =>
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    have ha := (s.take x).own_alone (ho x (by simpa [Instr.quiet] using hq)).fresh
    have h₂' : counted.own m (look g.regs x).1 = .ok (m₂, w') := by rw [← look_words]; exact h₂
    rw [ha] at h₂'; cases h₂'; rfl
  | set x k y =>
    simp only [Instr.quiet, decide_eq_true_eq] at hq
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨σ₁, v⟩, _, s₁⟩ := (copy_same s hin y).ok h₁
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    have s₂ : Sound m₁ σ₁ (look g.regs x :: (w, v) :: (put g.regs x default ++ holds gs)) :=
      ((s₁.perm List.perm_middle.symm).take x).perm (List.Perm.cons _ List.perm_middle)
    have hf : Fresh m₁ (words ((w, v) :: (put g.regs x default ++ holds gs))) (look g.regs x).1 :=
      (ho x hq.1).fresh.copied h₁ (by
        rw [← look_words g.regs x]; exact apart hq.1 fun he => hq.2 he.symm)
    have h₂' : counted.set m₁ (look g.regs x).1 n w = .ok (m₂, w') := by
      rw [← look_words]; exact h₂
    exact (set_made (s₂.own_alone hf) h₂').trans (copy_made h₁)
  | rebuild d x xs =>
    simp only [Instr.quiet, decide_eq_true_eq] at hq
    obtain ⟨⟨m₁, ws⟩, h₁, h⟩ := bind_ok.1 h
    have hl := (copyAll_ok xs h₁).1
    have hw := (copyAll_ok xs h₁).2
    obtain ⟨⟨σ₁, vs⟩, _, as, hw', _, s₁⟩ := (copyAll_same xs m σ _ s hin).ok h₁
    simp only at hw'; subst hw'
    obtain ⟨⟨m₂, w⟩, h₂, h⟩ := bind_ok.1 h
    have s₂ : Sound m₁ σ₁ (look g.regs x :: (as ++ (put g.regs x default ++ holds gs))) :=
      ((s₁.perm (perm_left_comm _ _ _)).take x).perm
        (List.Perm.cons _ (perm_left_comm _ _ _))
    have hf : Fresh m₁ (words (as ++ (put g.regs x default ++ holds gs))) (look g.regs x).1 := by
      obtain ⟨b, hb, l, hn⟩ := (ho x hq.1).fresh
      refine ⟨b, hb, hl b l, fun hm => ?_⟩
      rw [show words (as ++ (put g.regs x default ++ holds gs)) = words as ++
        words (put g.regs x default ++ holds gs) by simp [words], List.mem_append, hw] at hm
      refine hm.elim (fun hm => ?_) hn
      obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
      exact apart hq.1 (fun e => hq.2 (e ▸ hy)) (he.trans (hb.symm.trans (look_words ..).symm))
    have h₂' : counted.rebuild m₁ (look g.regs x).1 (words as) = .ok (m₂, w) := by
      rw [← look_words]; exact h₂
    exact ((sets h).trans (s₂.rebuild_alone hf h₂')).trans (copyAll_made xs h₁)
  | ret xs =>
    obtain ⟨m₁, hd, h⟩ := bind_ok.1 h
    cases gs with
    | nil =>
      obtain ⟨m₂, h₂, h⟩ := bind_ok.1 h
      cases h; exact (Mem.drop_made h₂).trans (Mem.drop_made hd)
    | cons g' gs =>
      obtain ⟨⟨m₂, rs⟩, hr, h⟩ := bind_ok.1 h
      cases h; exact (setRegs_made _ hr).trans (Mem.drop_made hd)

/-! ## Runs -/

variable {C : Claims} {P : Prog} {f : Frame Word} {fs : List (Frame Word)}

theorem start_claimed (hC : C.Holds P) (input : List Int64) :
    Claimed C (start ⟨[], [], []⟩ input) :=
  ⟨fun x hx => absurd (hC.start ▸ hx : x ∈ []) List.not_mem_nil, trivial⟩

/-- **A binding that holds its own storage is written in place** (facts.own-storage): at each step
of a run, the object of a register that the claim names has a count of 1, no other register and no
object holds it, and the test of a write to it changes nothing. A call's parameters that the claim
names are among them where its body starts. -/
theorem run_owns (hC : C.Holds P) (sched : Nat → Bool) (n : Nat) (input : List Int64)
    (he : (runs P sched n input).2.frames = f :: fs) {x : Var} (hx : x ∈ C.held f.fn f.pc) :
    Alone (runs P sched n input).2 (look f.regs x) ∧
      counted.own (runs P sched n input).2.mem (look f.regs x) =
        .ok ((runs P sched n input).2.mem, look f.regs x) := by
  have hc := run_claimed hC sched n (start_agree input) (start_claimed hC input)
  obtain ⟨_, ⟨gs, h₁, _, _, s⟩, _⟩ := run_same P sched (fun _ => false) n (start_agree input)
  unfold runs at he ⊢
  generalize run counted P sched n _ = r at *
  obtain ⟨e, m, frs, wd⟩ := r
  simp only at he h₁ s hc ⊢
  subst he
  cases gs with
  | nil => cases h₁
  | cons g gs =>
    injection h₁ with hg hgs
    subst hg hgs
    have ha := hc.1 x hx
    refine ⟨ha, ?_⟩
    have := (Sound.take (rs := g.regs) s x).own_alone (Alone.fresh ha)
    rwa [← look_words] at this

/-- A function that a claim limits: each of its instructions is quiet, given what the claim says
there. -/
def Claims.Limits (C : Claims) (P : Prog) (fn : Nat) : Prop :=
  ∀ (pc : Nat) (i : Instr), P[fn]? >>= (·[pc]?) = some i → i.quiet (C.held fn pc) = true

/-- **A function limited so copies nothing and allocates nothing in its body**
(facts.in-place-promise): no step of a run whose innermost call is of it makes an object, whatever
its callers did, since they gave each parameter that it claims storage of its own.
Missing from facts.in-place-promise: that a function which `Stilt.Alloc` accepts is translated to
one that a claim limits. -/
theorem limited_makes_nothing (hC : C.Holds P) (sched : Nat → Bool) (n : Nat) (input : List Int64)
    (he : (runs P sched n input).2.frames = f :: fs) (hl : C.Limits P f.fn)
    (h : step counted P (runs P sched n input).2 = .ok st) :
    st.mem.heap.length = (runs P sched n input).2.mem.heap.length := by
  have hc := run_claimed hC sched n (start_agree input) (start_claimed hC input)
  obtain ⟨_, ⟨gs, h₁, _, _, s⟩, _⟩ := run_same P sched (fun _ => false) n (start_agree input)
  unfold runs at he h ⊢
  generalize run counted P sched n _ = r at *
  obtain ⟨e, m, frs, wd⟩ := r
  simp only at he h₁ s hc h ⊢
  subst he
  cases gs with
  | nil => cases h₁
  | cons g gs =>
    injection h₁ with hg hgs
    subst hg hgs
    simp only [step] at h
    cases hi : P[(g.map (·.1)).fn]? >>= (·[(g.map (·.1)).pc]?) with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; exact exec_quiet s (hl _ _ hi) hc.1 h

end Counts

end Stilt
