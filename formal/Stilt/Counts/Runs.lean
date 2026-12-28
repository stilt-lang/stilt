import Stilt.Counts.Steps
import Stilt.Counts.Whole

/-!
# A run over the counted heap gives what the run over values gives

`runs_same`: for any program, any input and any schedule of collections, a run over the counted heap
shows after `n` steps what the program means after `n` steps. So when an object is freed, a cycle's
or another's, changes nothing that a program shows (`freeing_unseen`,
cycles.freeing-is-unseen), and no run meets a fault (`runs_no_fault`): it reads no object that was
freed, frees none twice, and writes in place only where nothing else sees it.

`ended_empty`: once a program has ended and its last cycles are collected, nothing that it made is
left (cycles.freeing).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put)

/-- A frame whose registers are read through `f`. -/
def Frame.map {α β : Type} (f : α → β) (g : Frame α) : Frame β :=
  ⟨g.fn, g.pc, g.regs.map f, g.rets⟩

/-- What the calls that haven't returned hold. -/
abbrev holds (gs : List (Frame Pair)) : List Pair := gs.flatMap (·.regs)

/-- The states of the two runs agree: the same calls at the same places, the same world, registers
whose words stand for the values, and a memory that is sound for them all. -/
def Agree (s : State Mem Word) (s' : State (List Val) Val) : Prop :=
  ∃ gs : List (Frame Pair), s.frames = gs.map (Frame.map (·.1)) ∧
    s'.frames = gs.map (Frame.map (·.2)) ∧ s.world = s'.world ∧ Sound s.mem s'.mem (holds gs)

variable {m : Mem} {σ : List Val} {gs : List (Frame Pair)} {g : Frame Pair}

/-- A step that ends in the innermost call, whose registers and place are the next. -/
theorem Regs.agree {r : Mem × List Word} {r' : List Val × List Val} (h : Regs (holds gs) r r')
    (fn pc : Nat) (rets : List Var) (wd : World) :
    Agree ⟨r.1, ⟨fn, pc, r.2, rets⟩ :: gs.map (Frame.map (·.1)), wd⟩
      ⟨r'.1, ⟨fn, pc, r'.2, rets⟩ :: gs.map (Frame.map (·.2)), wd⟩ := by
  obtain ⟨rs, h₁, h₂, s⟩ := h
  exact ⟨⟨fn, pc, rs, rets⟩ :: gs, by simp [Frame.map, h₁], by simp [Frame.map, h₂], rfl, s⟩

/-- What is in hand goes back in the register that was emptied for it. -/
theorem Hand.regs {rs ps : List Pair} {x : Var} {m : Mem} {σ : List Val} {w : Word} {v : Val}
    (h : Hand (put rs x default ++ ps) (m, w) (σ, v)) :
    Regs ps (m, put (words rs) x w) (σ, put (vals rs) x v) :=
  ⟨put rs x (w, v), put_words rs x (w, v), put_vals rs x (w, v), Sound.give h⟩

/-- **One instruction does the same in both runs**. -/
theorem exec_same (i : Instr) (s : Sound m σ (g.regs ++ holds gs)) (wd : World) :
    Same Agree (exec counted i m (g.map (·.1)) (gs.map (Frame.map (·.1))) wd)
      (exec byValue i σ (g.map (·.2)) (gs.map (Frame.map (·.2))) wd) := by
  have hin : ∀ q ∈ g.regs, q ∈ g.regs ++ holds gs := fun q hq => List.mem_append_left _ hq
  -- A register set, and the call goes on.
  have goes : ∀ {m σ w v} {rs : List Pair} (d : Var) (wd : World),
      Sound m σ ((w, v) :: (rs ++ holds gs)) →
      Same Agree
        (setReg counted m (words rs) d w >>= fun r => pure
          ⟨r.1, ⟨g.fn, g.pc + 1, r.2, g.rets⟩ :: gs.map (Frame.map (·.1)), wd⟩)
        (setReg byValue σ (vals rs) d v >>= fun r => pure
          ⟨r.1, ⟨g.fn, g.pc + 1, r.2, g.rets⟩ :: gs.map (Frame.map (·.2)), wd⟩) :=
    fun d wd s => (setReg_same s d).bind fun _ _ h => h.agree ..
  cases i with
  | num d n => exact goes d wd (s.num n)
  | op d f xs =>
    refine (nums_same s xs).bind fun a b hab => ?_
    subst hab
    exact (panics_same (f a)).bind fun a b hab => by subst hab; exact goes d wd (s.num _)
  | compute d f xs =>
    refine (reads_same s xs).bind fun a b hab => ?_
    subst hab
    refine (panics_same (f a)).bind fun a b hab => ?_
    subst hab
    have := goes d wd (build_sound a s)
    simp only [build_value]
    exact this
  | copy d x =>
    refine (copy_same s hin x).bind ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    exact goes d wd s₁
  | move d x =>
    have := goes d wd (s.take x)
    simp only [exec, Frame.map]
    rw [show put (List.map (·.1) g.regs) x default = words (put g.regs x default) from
      put_words g.regs x default, show put (List.map (·.2) g.regs) x default =
      vals (put g.regs x default) from put_vals g.regs x default,
      show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    exact this
  | node d xs =>
    refine (copyAll_same xs m σ _ s hin).bind ?_
    rintro ⟨m₁, ws⟩ ⟨σ₁, vs⟩ ⟨as, rfl, rfl, s₁⟩
    exact goes d wd s₁.node
  | rebuild d x xs =>
    refine (copyAll_same xs m σ _ s hin).bind ?_
    rintro ⟨m₁, ws⟩ ⟨σ₁, vs⟩ ⟨as, rfl, rfl, s₁⟩
    have s₂ : Sound m₁ σ₁ (look g.regs x :: (as ++ (put g.regs x default ++ holds gs))) :=
      ((s₁.perm (perm_left_comm _ _ _)).take x).perm
        (List.Perm.cons _ (perm_left_comm _ _ _))
    simp only [Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (rebuild_same s₂).bind ?_
    rintro ⟨m₂, w⟩ ⟨σ₂, v⟩ s₃
    have := goes d wd s₃
    rwa [← put_words, ← put_vals] at this
  | part d x i =>
    simp only [exec, Frame.map]
    rw [show look (List.map (·.1) g.regs) i = _ from look_words g.regs i,
      show look (List.map (·.2) g.regs) i = _ from look_vals g.regs i,
      show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (toNum_same (s.stands_look hin i)).bind fun a b hab => ?_
    subst hab
    refine (part_same s (s.stands_look hin x) a).bind ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    exact goes d wd s₁
  | len d x =>
    simp only [exec, Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (len_same (s.stands_look hin x)).bind fun a b hab => ?_
    subst hab; exact goes d wd (s.num _)
  | set x i y =>
    simp only [exec]
    refine Same.bind (R := fun n n' => n = n') ?_ fun a b hab => ?_
    · simp only [Frame.map]
      rw [show look (List.map (·.1) g.regs) i = _ from look_words g.regs i,
        show look (List.map (·.2) g.regs) i = _ from look_vals g.regs i]
      exact toNum_same (s.stands_look hin i)
    subst hab
    refine (copy_same s hin y).bind ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    have s₂ : Sound m₁ σ₁ ((w, v) :: look g.regs x :: (put g.regs x default ++ holds gs)) :=
      ((s₁.perm List.perm_middle.symm).take x).perm
        ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
    simp only [Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (set_same s₂ a).bind ?_
    rintro ⟨m₂, w'⟩ ⟨σ₂, v'⟩ s₃
    exact (Hand.regs s₃).agree ..
  | push x y =>
    refine (copy_same s hin y).bind ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    have s₂ : Sound m₁ σ₁ ((w, v) :: look g.regs x :: (put g.regs x default ++ holds gs)) :=
      ((s₁.perm List.perm_middle.symm).take x).perm
        ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
    simp only [Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (push_same s₂).bind ?_
    rintro ⟨m₂, w'⟩ ⟨σ₂, v'⟩ s₃
    exact (Hand.regs s₃).agree ..
  | own x =>
    simp only [exec, Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (own_same (s.take x)).bind ?_
    rintro ⟨m₂, w'⟩ ⟨σ₂, v'⟩ s₃
    exact (Hand.regs s₃).agree ..
  | share d x =>
    refine (copy_same s hin x).bind ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    exact goes d wd s₁.share
  | swap x y =>
    simp only [exec]
    split
    · exact .stuck
    · rename_i hxy
      have s₁ := s.take y
      have hx : look g.regs x ∈ put g.regs y default ++ holds gs ∨ look g.regs x = default := by
        have : look (put g.regs y default) x = look g.regs x := Builds.look_put_ne _ _ hxy
        rcases look_mem (put g.regs y default) x with h | h
        · exact .inl (List.mem_append_left _ (this ▸ h))
        · exact .inr (this ▸ h)
      simp only [Frame.map]
      rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
        show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x,
        show look (List.map (·.1) g.regs) y = _ from look_words g.regs y,
        show look (List.map (·.2) g.regs) y = _ from look_vals g.regs y]
      rcases hx with hx | hx
      · refine (swap_same s₁ hx).bind ?_
        rintro ⟨m₂, w'⟩ ⟨σ₂, v'⟩ s₃
        exact (Hand.regs s₃).agree ..
      · rw [hx]; exact .stuck
  | print x =>
    simp only [exec, Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (whole_same (σ := σ) s.nodup (s.stands_look hin x)).bind fun a b hab => ?_
    subst hab
    exact Regs.agree (r := (m, words g.regs)) (r' := (σ, vals g.regs)) ⟨g.regs, rfl, rfl, s⟩ ..
  | input d => exact goes d _ (s.num _)
  | jump l =>
    exact Regs.agree (r := (m, words g.regs)) (r' := (σ, vals g.regs)) ⟨g.regs, rfl, rfl, s⟩ ..
  | branch x l =>
    simp only [exec, Frame.map]
    rw [show look (List.map (·.1) g.regs) x = _ from look_words g.regs x,
      show look (List.map (·.2) g.regs) x = _ from look_vals g.regs x]
    refine (toNum_same (s.stands_look hin x)).bind fun a b hab => ?_
    subst hab
    exact Regs.agree (r := (m, words g.regs)) (r' := (σ, vals g.regs)) ⟨g.regs, rfl, rfl, s⟩ ..
  | call f xs ys =>
    obtain ⟨as, rs', h₁, h₂, s₁⟩ := takeAll_same xs g.regs (holds gs) s
    simp only [exec, Frame.map]
    rw [show takeAll (List.map (·.1) g.regs) xs = _ from h₁,
      show takeAll (List.map (·.2) g.regs) xs = _ from h₂]
    exact ⟨⟨f, 0, as, ys⟩ :: ⟨g.fn, g.pc + 1, rs', g.rets⟩ :: gs, rfl, rfl, rfl, s₁⟩
  | ret xs =>
    obtain ⟨as, rs', h₁, h₂, s₁⟩ := takeAll_same xs g.regs (holds gs) s
    obtain ⟨m₂, h₃, s₂, _⟩ := (s₁.perm (perm_left_comm _ _ _)).drop
    simp only [exec, Frame.map]
    rw [show takeAll (List.map (·.1) g.regs) xs = _ from h₁,
      show takeAll (List.map (·.2) g.regs) xs = _ from h₂]
    have h₃' : counted.drop m (words rs') = .ok m₂ := h₃
    simp only [h₃']
    cases gs with
    | nil =>
      obtain ⟨m₃, h₄, s₃, _⟩ := s₂.drop
      have h₄' : counted.drop m₂ (words as) = .ok m₃ := h₄
      change Same Agree (do let m ← counted.drop m₂ (words as); pure ⟨m, [], wd⟩) (.ok ⟨σ, [], wd⟩)
      rw [h₄']
      exact ⟨[], rfl, rfl, rfl, s₃⟩
    | cons g' gs =>
      refine Same.bind (R := Regs (holds gs)) (setRegs_same g.rets as g'.regs m₂ σ s₂) ?_
      exact fun _ _ h => h.agree ..

/-- **One step does the same in both runs.** -/
theorem step_same (P : Prog) {s : State Mem Word} {s' : State (List Val) Val} (h : Agree s s') :
    Same Agree (step counted P s) (step byValue P s') := by
  obtain ⟨gs, h₁, h₂, hw, hs⟩ := h
  obtain ⟨m, fs, wd⟩ := s
  obtain ⟨σ, fs', wd'⟩ := s'
  subst h₁ h₂ hw
  cases gs with
  | nil => exact ⟨[], rfl, rfl, rfl, hs⟩
  | cons g gs =>
    simp only [step, List.map_cons, Frame.map]
    cases P[g.fn]? >>= (·[g.pc]?) with
    | none => exact .stuck
    | some i => exact exec_same i hs wd

/-- **Runs agree at every step**, whatever the schedule of collections. -/
theorem run_same (P : Prog) (sched sched' : Nat → Bool) : ∀ (n : Nat) {s : State Mem Word}
    {s' : State (List Val) Val}, Agree s s' →
      (run counted P sched n s).1 = (run byValue P sched' n s').1 ∧
        Agree (run counted P sched n s).2 (run byValue P sched' n s').2 ∧
        (run counted P sched n s).1 ≠ some .fault
  | 0, _, _, h => ⟨rfl, h, by simp [run]⟩
  | n + 1, s, s', h => by
    have hc : Agree (if sched n then { s with mem := counted.collect s.mem } else s)
        (if sched' n then { s' with mem := byValue.collect s'.mem } else s') := by
      have he : (if sched' n then { s' with mem := byValue.collect s'.mem } else s') = s' := by
        split <;> rfl
      rw [he]
      split
      · obtain ⟨gs, h₁, h₂, hw, hs⟩ := h
        exact ⟨gs, h₁, h₂, hw, hs.collect⟩
      · exact h
    have hstep := step_same P hc
    simp only [run]
    generalize step counted P _ = x at hstep ⊢
    generalize step byValue P _ = y at hstep ⊢
    match x, y, hstep with
    | .ok t, .ok t', hs => exact run_same P sched sched' n hs
    | .error _, .error _, ⟨he, hf⟩ => exact ⟨by rw [he], hc, by simpa using hf⟩

/-- The memory that a run starts with holds nothing. -/
theorem Sound.empty : Sound ⟨[], [], []⟩ [] [] := by
  have hn : ∀ (a : Nat) c, Heap.cell? [] a = some c → False := fun a c hc => by
    simp [Heap.cell?] at hc
  exact {
    right := ⟨fun a c hc => (hn a c hc).elim, fun a b ⟨c, hc, _⟩ => (hn a c hc).elim,
      fun a hm => by cases hm⟩
    suspected := fun a ⟨c, hc⟩ => (hn a c hc).elim
    counted := fun a ⟨c, hc, _⟩ => (hn a c hc).elim
    stands := fun p hp => by cases hp
    nodup := List.nodup_nil
    made := fun a ha => by cases ha
    size := rfl
    shared := fun k a c _ hc => (hn a c hc).elim
    nodes := fun a ⟨c, hc⟩ => (hn a c hc).elim }

theorem start_agree (input : List Int64) : Agree (start ⟨[], [], []⟩ input) (start [] input) :=
  ⟨[⟨0, 0, [], []⟩], rfl, rfl, rfl, .empty⟩

/-- **A run over the counted heap shows what the program means**, after any number of steps,
whenever cycles are collected: the same output, the same input read, and the same end
(cycles.freeing-is-unseen, values.independent-copies). -/
theorem runs_same (P : Prog) (sched : Nat → Bool) (n : Nat) (input : List Int64) :
    shown (runs P sched n input) = means P n input := by
  obtain ⟨h₁, ⟨gs, h₂, h₃, hw, _⟩, _⟩ := run_same P sched (fun _ => false) n (start_agree input)
  unfold means runs shown
  rw [h₁, h₂, h₃, hw]
  simp

/-- **When a value is freed changes nothing that a program shows** (cycles.freeing-is-unseen): two
runs that collect cycles at different points show the same after every step. -/
theorem freeing_unseen (P : Prog) (sched sched' : Nat → Bool) (n : Nat) (input : List Int64) :
    shown (runs P sched n input) = shown (runs P sched' n input) :=
  (runs_same P sched n input).trans (runs_same P sched' n input).symm

/-- **No run meets a fault**: none reads or releases an object that was freed, and none writes in
place an object that something else holds. -/
theorem runs_no_fault (P : Prog) (sched : Nat → Bool) (n : Nat) (input : List Int64) :
    (runs P sched n input).1 ≠ some .fault :=
  (run_same P sched (fun _ => false) n (start_agree input)).2.2

/-- **At every step, the memory is right for what the calls hold**: each count is the references
there are, and a collection there would leave only what the program reaches (cycles.freeing). -/
theorem runs_reached (P : Prog) (sched : Nat → Bool) (n : Nat) (input : List Int64) (a : Nat)
    (hl : Live (runs P sched n input).2.mem.collect.heap a) :
    Reached (runs P sched n input).2.mem.collect.heap
      ((runs P sched n input).2.frames.flatMap (·.regs)) a := by
  obtain ⟨_, ⟨gs, h₁, _, _, s⟩, _⟩ := run_same P sched (fun _ => false) n (start_agree input)
  have hw : (runs P sched n input).2.frames.flatMap (·.regs) = words (holds gs) := by
    rw [runs, h₁]
    simp [List.flatMap_map, words, List.map_flatMap, Frame.map]
  rw [hw]
  exact s.right.collected_all s.suspected hl

/-- **A program that has ended has freed all that it made**, those of cycles once they are collected
(cycles.freeing). -/
theorem ended_empty (P : Prog) (sched : Nat → Bool) (n : Nat) (input : List Int64)
    (he : (runs P sched n input).2.frames = []) (a : Nat) :
    ¬ Live (runs P sched n input).2.mem.collect.heap a := by
  obtain ⟨_, ⟨gs, h₁, _, _, s⟩, _⟩ := run_same P sched (fun _ => false) n (start_agree input)
  have hg : gs = [] := by
    have := h₁.symm.trans he
    simpa using this
  subst hg
  exact s.right.collected_ended s.suspected s.counted a

end Counts

end Stilt
