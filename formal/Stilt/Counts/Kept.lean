import Stilt.Counts.Own
import Stilt.Counts.Runs

/-!
# What a step keeps

An instruction gives out no reference to a loose object but those that it moves: an object that no
register it copies from holds is still loose after it, and the calls hold no more references to it
than before (`exec_loose`). So one that a single register holds is still held by nothing else.
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put)

variable {m m' : Mem} {rs rs' ws ws' : List Word} {d x y : Var} {w : Word} {b : Nat}

/-! ## Registers, as words -/

theorem words_of (ws : List Word) : words (ws.map fun w => (w, (default : Val))) = ws := by
  simp [words, List.map_map, Function.comp_def]

theorem put_count_words (ws : List Word) (x : Var) (w : Word) (b : Nat) :
    (put ws x w).count (.ref b) + one (look ws x) b = ws.count (.ref b) + one w b := by
  have := put_count (ws.map fun w => (w, (default : Val))) x (w, default) b
  rwa [← put_words, ← look_words, words_of] at this

theorem one_eq (h : w = .ref b) : one w b = 1 := by simp [one, h]

theorem one_ne (h : w ≠ .ref b) : one w b = 0 := by simp [one, h]

theorem one_le (w : Word) (b : Nat) : one w b ≤ 1 := by unfold one; split <;> omega

/-- A register that holds the object counts for one reference. -/
theorem look_count (h : look ws x = .ref b) : 1 ≤ ws.count (.ref b) := by
  have := put_count_words ws x default b
  rw [one_eq h, show one (default : Word) b = 0 from rfl] at this
  omega

/-- Two registers that hold it count for two. -/
theorem look_two (hne : y ≠ x) (hx : look ws x = .ref b) (hy : look ws y = .ref b) :
    2 ≤ ws.count (.ref b) := by
  have h₁ := put_count_words ws x default b
  have h₂ := look_count (ws := put ws x default) ((Builds.look_put_ne ws default hne).trans hy)
  rw [one_eq hx, show one (default : Word) b = 0 from rfl] at h₁
  omega

theorem look_of_getElem? : ∀ {ws : List Word} {k : Nat}, ws[k]? = some w → look ws k = w
  | v :: ws, 0, h => by simpa [look] using h
  | v :: ws, k + 1, h => look_of_getElem? (ws := ws) (k := k) (by simpa using h)

/-! ## Setting and taking registers -/

theorem setReg_ok (h : setReg counted m rs d w = .ok (m', rs')) :
    counted.drop m [look rs d] = .ok m' ∧ rs' = put rs d w := by
  obtain ⟨m₁, h₁, h₂⟩ := bind_ok.1 h
  cases h₂; exact ⟨h₁, rfl⟩

theorem setRegs_ok : ∀ (ds : List Var) {m m' : Mem} {rs rs' ws : List Word},
    setRegs counted m rs ds ws = .ok (m', rs') → (∀ b, Loose m b → Loose m' b) ∧
      (∀ b, rs'.count (.ref b) ≤ ws.count (.ref b) + rs.count (.ref b)) ∧
      (∀ y, y ∉ ds → look rs' y = look rs y) ∧
      (ds.Nodup → ∀ (k : Nat) x w, ds[k]? = some x → ws[k]? = some w → look rs' x = w)
  | [], m, m', rs, rs', ws, h => by
    simp only [setRegs] at h
    obtain ⟨m₁, h₁, h₂⟩ := bind_ok.1 h
    cases h₂
    exact ⟨fun b l => Mem.drop_loose h₁ l, fun b => by omega, fun _ _ => rfl, by simp⟩
  | d :: ds, m, m', rs, rs', [], h => by
    cases h
    exact ⟨fun b l => l, fun b => by omega, fun _ _ => rfl, by simp⟩
  | d :: ds, m, m', rs, rs', w :: ws, h => by
    simp only [setRegs] at h
    obtain ⟨⟨m₁, rs₁⟩, h₁, h₂⟩ := bind_ok.1 h
    obtain ⟨hd, rfl⟩ := setReg_ok h₁
    obtain ⟨l, c, o, g⟩ := setRegs_ok ds h₂
    refine ⟨fun b lb => l b (Mem.drop_loose hd lb), fun b => ?_, fun y hy => ?_, ?_⟩
    · have h₃ : rs'.count (.ref b) ≤ ws.count (.ref b) + (put rs d w).count (.ref b) := c b
      have h₄ := put_count_words rs d w b
      rw [count_cons]; omega
    · simp only [List.mem_cons, not_or] at hy
      rw [o y hy.2, Builds.look_put_ne _ _ hy.1]
    · intro hn k x v hk hv
      obtain ⟨hdn, hn⟩ := List.nodup_cons.1 hn
      cases k with
      | zero =>
        cases hk; cases hv
        rw [o _ hdn, Builds.look_put_same]
      | succ k => exact g hn k x v (by simpa using hk) (by simpa using hv)

theorem takeAll_ok : ∀ (xs : List Var) (rs : List Word),
    (∀ b, (takeAll rs xs).1.count (.ref b) + (takeAll rs xs).2.count (.ref b) =
      rs.count (.ref b)) ∧
    (∀ y, y ∉ xs → look (takeAll rs xs).2 y = look rs y) ∧
    (xs.Nodup → ∀ (k : Nat) x, xs[k]? = some x → (takeAll rs xs).1[k]? = some (look rs x))
  | [], rs => ⟨fun b => by simp [takeAll], fun _ _ => rfl, by simp⟩
  | x :: xs, rs => by
    obtain ⟨c, o, g⟩ := takeAll_ok xs (put rs x default)
    refine ⟨fun b => ?_, fun y hy => ?_, fun hn k z hk => ?_⟩
    · have h₁ := c b
      have h₂ := put_count_words rs x default b
      rw [show one (default : Word) b = 0 from rfl] at h₂
      simp only [takeAll, count_cons]; omega
    · simp only [List.mem_cons, not_or] at hy
      exact (o y hy.2).trans (Builds.look_put_ne _ _ hy.1)
    · obtain ⟨hxn, hn⟩ := List.nodup_cons.1 hn
      cases k with
      | zero => cases hk; rfl
      | succ k =>
        have hk' : xs[k]? = some z := by simpa using hk
        have hz : z ≠ x := fun he => hxn (he ▸ List.mem_of_getElem? hk')
        simp only [takeAll, List.getElem?_cons_succ]
        rw [g hn k z hk', Builds.look_put_ne _ _ hz]

theorem copyAll_ok : ∀ (xs : List Var) {m m' : Mem} {ws : List Word},
    copyAll counted rs m xs = .ok (m', ws) →
      (∀ b, Loose m b → Loose m' b) ∧ ws = xs.map (look rs)
  | [], m, m', ws, h => by cases h; exact ⟨fun _ => id, rfl⟩
  | x :: xs, m, m', ws, h => by
    simp only [copyAll] at h
    obtain ⟨⟨m₁, w⟩, h₁, h₂⟩ := bind_ok.1 h
    obtain ⟨⟨m₂, ws₂⟩, h₃, h₄⟩ := bind_ok.1 h₂
    cases h₄
    obtain ⟨l, rfl⟩ := copyAll_ok xs h₃
    refine ⟨fun b lb => l b (copy_loose h₁ lb).1, ?_⟩
    obtain ⟨m₃, h₅, h₆⟩ := bind_ok.1 h₁
    cases h₆; rfl

/-! ## Instructions -/

/-- The registers that an instruction copies a reference from. -/
def Instr.copied : Instr → List Var
  | .copy _ x | .share _ x => [x]
  | .node _ xs | .rebuild _ _ xs => xs
  | .set _ _ y | .push _ y => [y]
  | .swap _ y => [y]
  | _ => []

/-- The registers that an instruction changes, but a call or a return. -/
def Instr.changed : Instr → List Var
  | .num d _ | .op d _ _ | .compute d _ _ | .copy d _ | .node d _ | .part d _ _ | .len d _
  | .share d _ | .input d => [d]
  | .move d x | .rebuild d x _ => [d, x]
  | .set x _ _ | .push x _ | .own x => [x]
  | .swap _ y => [y]
  | .print _ | .jump _ | .branch _ _ | .call .. | .ret _ => []

/-- Where an instruction at `pc` may go, but a call or a return. -/
def Instr.to (pc : Nat) : Instr → List Nat
  | .jump l => [l]
  | .branch _ l => [pc + 1, l]
  | _ => [pc + 1]

/-- Whether an instruction is a call or a return. -/
def Instr.leaves : Instr → Bool
  | .call .. | .ret _ => true
  | _ => false

/-- What an instruction does to the innermost call, if it doesn't leave it: the call is where the
instruction goes, the registers that it doesn't change hold what they held, and an object that is
loose and that no register it copies from holds stays so, held by no more registers. -/
structure Stays (i : Instr) (m : Mem) (f : Frame Word) (m' : Mem) (f' : Frame Word) : Prop where
  fn : f'.fn = f.fn
  rets : f'.rets = f.rets
  pc : f'.pc ∈ i.to f.pc
  same : ∀ y, y ∉ i.changed → look f'.regs y = look f.regs y
  loose : ∀ b, Loose m b → (∀ y ∈ i.copied, look f.regs y ≠ .ref b) →
    Loose m' b ∧ f'.regs.count (.ref b) ≤ f.regs.count (.ref b)

mutual

/-- A tree made of new objects leaves a loose object loose, and isn't it. -/
theorem build_loose : ∀ (t : Tree) {m : Mem}, Loose m b →
    Loose (build counted m t).1 b ∧ (build counted m t).2 ≠ .ref b
  | .num _, _, l => ⟨l, nofun⟩
  | .node ts, _, l => Mem.node_loose (builds_loose ts l).1 (builds_loose ts l).2

theorem builds_loose : ∀ (ts : List Tree) {m : Mem}, Loose m b →
    Loose (builds counted m ts).1 b ∧ .ref b ∉ (builds counted m ts).2
  | [], _, l => ⟨l, nofun⟩
  | t :: ts, _, l => by
    have h := build_loose t l
    have h' := builds_loose ts h.1
    refine ⟨h'.1, fun hm => ?_⟩
    rcases List.mem_cons.1 hm with he | hm
    · exact h.2 he.symm
    · exact h'.2 hm

end

theorem exec_stays {i : Instr} {f : Frame Word} {fs : List (Frame Word)} {wd : World}
    {s : State Mem Word} (hi : i.leaves = false) (h : exec counted i m f fs wd = .ok s) :
    ∃ f', s.frames = f' :: fs ∧ Stays i m f s.mem f' := by
  -- A register set to a word that isn't the object.
  have sets : ∀ {m₁ d w} {i : Instr} {wd : World} {s : State Mem Word},
      (setReg counted m₁ f.regs d w >>= fun r => Except.ok
        (⟨r.1, ⟨f.fn, f.pc + 1, r.2, f.rets⟩ :: fs, wd⟩ : State Mem Word)) = .ok s →
      (∀ b, Loose m b → (∀ y ∈ i.copied, look f.regs y ≠ .ref b) → Loose m₁ b ∧ w ≠ .ref b) →
      i.changed = [d] → i.to f.pc = [f.pc + 1] →
      ∃ f', s.frames = f' :: fs ∧ Stays i m f s.mem f' := by
    intro m₁ d w i wd s h hl hc ht
    obtain ⟨⟨m₂, rs₂⟩, h₁, h₂⟩ := bind_ok.1 h
    cases h₂
    obtain ⟨hd, rfl⟩ := setReg_ok h₁
    refine ⟨_, rfl, rfl, rfl, by simp [ht], fun y hy => ?_, fun b lb hb => ?_⟩
    · rw [hc, List.mem_singleton] at hy; exact Builds.look_put_ne _ _ hy
    · obtain ⟨l₁, hw⟩ := hl b lb hb
      refine ⟨Mem.drop_loose hd l₁, ?_⟩
      have := put_count_words f.regs d w b
      rw [one_ne hw] at this
      simp only; omega
  -- A register that gets another word in the place of its own, which may be the same object.
  have gets : ∀ {m₁ x w} {i : Instr} {wd : World},
      (∀ b, Loose m b → (∀ y ∈ i.copied, look f.regs y ≠ .ref b) →
        Loose m₁ b ∧ (w = .ref b → look f.regs x = .ref b)) →
      i.changed = [x] → i.to f.pc = [f.pc + 1] →
      ∃ f', (⟨m₁, ⟨f.fn, f.pc + 1, put f.regs x w, f.rets⟩ :: fs, wd⟩ : State Mem Word).frames =
        f' :: fs ∧ Stays i m f m₁ f' := by
    intro m₁ x w i wd hl hc ht
    refine ⟨_, rfl, rfl, rfl, by simp [ht], fun y hy => ?_, fun b lb hb => ?_⟩
    · rw [hc, List.mem_singleton] at hy; exact Builds.look_put_ne _ _ hy
    · obtain ⟨l₁, hw⟩ := hl b lb hb
      refine ⟨l₁, ?_⟩
      have h₁ := put_count_words f.regs x w b
      by_cases he : w = .ref b
      · rw [one_eq he, one_eq (hw he)] at h₁; simp only; omega
      · rw [one_ne he] at h₁; simp only; omega
  -- A register set to a word that may be what another held, which is emptied.
  have moves : ∀ {m₁ d x w} {i : Instr} {wd : World} {s : State Mem Word},
      (setReg counted m₁ (put f.regs x default) d w >>= fun r => Except.ok
        (⟨r.1, ⟨f.fn, f.pc + 1, r.2, f.rets⟩ :: fs, wd⟩ : State Mem Word)) = .ok s →
      (∀ b, Loose m b → (∀ y ∈ i.copied, look f.regs y ≠ .ref b) →
        Loose m₁ b ∧ (w = .ref b → look f.regs x = .ref b)) →
      i.changed = [d, x] → i.to f.pc = [f.pc + 1] →
      ∃ f', s.frames = f' :: fs ∧ Stays i m f s.mem f' := by
    intro m₁ d x w i wd s h hl hc ht
    obtain ⟨⟨m₂, rs₂⟩, h₁, h₂⟩ := bind_ok.1 h
    cases h₂
    obtain ⟨hd, rfl⟩ := setReg_ok h₁
    refine ⟨_, rfl, rfl, rfl, by simp [ht], fun y hy => ?_, fun b lb hb => ?_⟩
    · simp only [hc, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      exact (Builds.look_put_ne _ _ hy.1).trans (Builds.look_put_ne _ _ hy.2)
    · obtain ⟨l₁, hw⟩ := hl b lb hb
      refine ⟨Mem.drop_loose hd l₁, ?_⟩
      have h₁ := put_count_words f.regs x default b
      have h₂ := put_count_words (put f.regs x default) d w b
      rw [show one (default : Word) b = 0 from rfl] at h₁
      by_cases he : w = .ref b
      · rw [one_eq (hw he)] at h₁; rw [one_eq he] at h₂; simp only; omega
      · rw [one_ne he] at h₂; simp only; omega
  have stay : ∀ {pc} {i : Instr} {wd : World}, pc ∈ i.to f.pc →
      ∃ f', (⟨m, ⟨f.fn, pc, f.regs, f.rets⟩ :: fs, wd⟩ : State Mem Word).frames = f' :: fs ∧
        Stays i m f m f' := fun hp =>
    ⟨_, rfl, rfl, rfl, hp, fun _ _ => rfl, fun b lb _ => ⟨lb, Nat.le_refl _⟩⟩
  cases i with
  | num d n => exact sets h (fun b l _ => ⟨l, by simp [counted]⟩) rfl rfl
  | op d g xs =>
    obtain ⟨ns, _, h⟩ := bind_ok.1 h
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    exact sets h (fun b l _ => ⟨l, by simp [counted]⟩) rfl rfl
  | compute d g xs =>
    obtain ⟨vs, _, h⟩ := bind_ok.1 h
    obtain ⟨r, _, h⟩ := bind_ok.1 h
    exact sets h (fun b l _ => build_loose r l) rfl rfl
  | copy d x =>
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    refine sets h (fun b l hb => ?_) rfl rfl
    obtain ⟨l₁, rfl⟩ := copy_loose h₁ l
    exact ⟨l₁, hb x (by simp [Instr.copied])⟩
  | node d xs =>
    obtain ⟨⟨m₁, ws⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨lc, rfl⟩ := copyAll_ok xs h₁
    refine sets h (fun b l hb => Mem.node_loose (lc b l) fun hm => ?_) rfl rfl
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact hb y hy he
  | part d x i =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    exact sets h (fun b l _ => part_loose h₁ l) rfl rfl
  | len d x =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    exact sets h (fun b l _ => ⟨l, by simp [counted]⟩) rfl rfl
  | share d x =>
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    refine sets h (fun b l hb => ?_) rfl rfl
    obtain ⟨l₁, rfl⟩ := copy_loose h₁ l
    exact Mem.share_loose l₁ (hb x (by simp [Instr.copied]))
  | input d =>
    exact sets (wd := { wd with input := wd.input.tail }) h
      (fun b l _ => ⟨l, by simp [counted]⟩) rfl rfl
  | move d x => exact moves h (fun b l _ => ⟨l, id⟩) rfl rfl
  | rebuild d x xs =>
    obtain ⟨⟨m₁, ws⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨lc, rfl⟩ := copyAll_ok xs h₁
    obtain ⟨⟨m₂, w⟩, h₂, h⟩ := bind_ok.1 h
    refine moves h (fun b l hb => Mem.rebuild_loose h₂ (lc b l) fun hm => ?_) rfl rfl
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    exact hb y hy he
  | set x i y =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    refine gets (fun b l hb => ?_) rfl rfl
    obtain ⟨l₁, rfl⟩ := copy_loose h₁ l
    exact set_loose h₂ l₁ (hb y (by simp [Instr.copied]))
  | push x y =>
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    refine gets (fun b l hb => ?_) rfl rfl
    obtain ⟨l₁, rfl⟩ := copy_loose h₁ l
    exact push_loose' h₂ l₁ (hb y (by simp [Instr.copied]))
  | own x =>
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    exact gets (fun b l _ => Mem.own_loose h₂ l) rfl rfl
  | swap x y =>
    simp only [exec] at h
    split at h
    · cases h
    · obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
      cases h
      refine gets (fun b l hb => ?_) rfl rfl
      obtain ⟨l₁, hw⟩ := Mem.swap_loose h₂ l (hb y (by simp [Instr.copied]))
      exact ⟨l₁, fun he => absurd he hw⟩
  | print x =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    cases h; exact stay (by simp [Instr.to])
  | jump l => cases h; exact stay (by simp [Instr.to])
  | branch x l =>
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    cases h; exact stay (by simp only [Instr.to]; split <;> simp)
  | call g xs ys => cases hi
  | ret xs => cases hi

end Counts

end Stilt
