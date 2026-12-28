import Stilt.Counts.Owned

/-!
# A run keeps its claims

`run_claimed`: when a claim holds of a program, each register that it names holds storage of its own
at every step of every run. An instruction gives such storage by making an object, or by `own`
(`exec_made`), and a call and a return pass it on (`call_claimed`, `ret_claimed`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put)

variable {C : Claims} {m m₁ m' : Mem} {σ : List Val} {g : Frame Pair} {gs : List (Frame Pair)}
  {wd : World} {i : Instr} {st : State Mem Word}

theorem refsIn_map (b : Nat) (gs : List (Frame Pair)) :
    refsIn b (gs.map (Frame.map (·.1))) = (words (holds gs)).count (.ref b) := by
  simp [refsIn, List.flatMap_map, words, List.map_flatMap, Frame.map]

/-- A fresh word goes in a register, and is alone there. -/
theorem Fresh.alone {ws : List Word} {w : Word} {d : Var} {fn pc : Nat} {rets : List Var}
    (h : Fresh m₁ (ws ++ words (holds gs)) w) (hl : ∀ b, Loose m₁ b → Loose m' b) :
    Alone ⟨m', ⟨fn, pc, put ws d w, rets⟩ :: gs.map (Frame.map (·.1)), wd⟩
      (look (put ws d w) d) := by
  obtain ⟨b, rfl, l, hn⟩ := h
  refine ⟨b, Builds.look_put_same .., hl b l, ?_⟩
  have h₀ := List.count_eq_zero.2 hn
  have h₁ := put_count_words ws d (.ref b) b
  rw [List.count_append] at h₀
  rw [one_eq rfl] at h₁
  simp only [refsIn_cons, refsIn_map]; omega

/-- **What an instruction makes has storage of its own.** -/
theorem exec_made (s : Sound m σ (g.regs ++ holds gs)) (hi : i.leaves = false)
    (h : exec counted i m (g.map (·.1)) (gs.map (Frame.map (·.1))) wd = .ok st) {O : List Var}
    {d : Var} (hd : i.made O = some d)
    (ho : ∀ x ∈ O, Alone ⟨m, g.map (·.1) :: gs.map (Frame.map (·.1)), wd⟩ (look (words g.regs) x)) :
    ∃ f', st.frames = f' :: gs.map (Frame.map (·.1)) ∧ Alone st (look f'.regs d) := by
  have hin : ∀ q ∈ g.regs, q ∈ g.regs ++ holds gs := fun q hq => List.mem_append_left _ hq
  have app : ∀ rs : List Pair, words (rs ++ holds gs) = words rs ++ words (holds gs) := fun rs => by
    simp [words]
  have sets : ∀ {m₁ d w} {ws : List Word} {wd : World} {s : State Mem Word},
      (setReg counted m₁ ws d w >>= fun r => Except.ok
        (⟨r.1, ⟨g.fn, g.pc + 1, r.2, g.rets⟩ :: gs.map (Frame.map (·.1)), wd⟩ :
          State Mem Word)) = .ok s →
      Fresh m₁ (ws ++ words (holds gs)) w →
      ∃ f', s.frames = f' :: gs.map (Frame.map (·.1)) ∧ Alone s (look f'.regs d) := by
    intro m₁ d w ws wd s h hf
    obtain ⟨⟨m₂, rs₂⟩, h₁, h₂⟩ := bind_ok.1 h
    cases h₂
    obtain ⟨hd, rfl⟩ := setReg_ok h₁
    exact ⟨_, rfl, hf.alone fun b l => Mem.drop_loose hd l⟩
  -- A register that is given a word in the place of its own.
  have gets : ∀ {m₁ x w} {wd : World},
      Fresh m₁ (words (put g.regs x default ++ holds gs)) w →
      Alone ⟨m₁, ⟨g.fn, g.pc + 1, put (words g.regs) x w, g.rets⟩ :: gs.map (Frame.map (·.1)), wd⟩
        (look (put (words g.regs) x w) x) := by
    intro m₁ x w wd hf
    rw [app, ← put_words] at hf
    have := hf.alone (d := x) (fn := g.fn) (pc := g.pc + 1) (rets := g.rets) (wd := wd)
      fun _ => id
    have he : put (put (words g.regs) x (default : Pair).1) x w = put (words g.regs) x w := by
      have h := congrArg words (put_put g.regs x (w, default) default)
      rwa [← put_words, ← put_words, ← put_words] at h
    rwa [he] at this
  cases i with
  | node d' xs =>
    cases hd
    obtain ⟨⟨m₁, ws⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨σ₁, vs⟩, _, as, hw, _, s₁⟩ := (copyAll_same xs m σ _ s hin).ok h₁
    simp only at hw; subst hw
    exact sets h (app g.regs ▸ node_fresh s₁)
  | rebuild d' x xs =>
    cases hd
    obtain ⟨⟨m₁, ws⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨σ₁, vs⟩, _, as, hw, _, s₁⟩ := (copyAll_same xs m σ _ s hin).ok h₁
    simp only at hw; subst hw
    obtain ⟨⟨m₂, w⟩, h₂, h⟩ := bind_ok.1 h
    have s₂ : Sound m₁ σ₁ (look g.regs x :: (as ++ (put g.regs x default ++ holds gs))) :=
      ((s₁.perm (perm_left_comm _ _ _)).take x).perm
        (List.Perm.cons _ (perm_left_comm _ _ _))
    have h₂' : counted.rebuild m₁ (look g.regs x).1 (words as) = .ok (m₂, w) := by
      rw [← look_words]; exact h₂
    have hf := rebuild_fresh s₂ h₂'
    rw [app, ← put_words] at hf
    exact sets h hf
  | set x k y =>
    injection hd with hd; subst hd
    obtain ⟨n, _, h⟩ := bind_ok.1 h
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨σ₁, v⟩, _, s₁⟩ := (copy_same s hin y).ok h₁
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    have s₂ : Sound m₁ σ₁ ((w, v) :: look g.regs x :: (put g.regs x default ++ holds gs)) :=
      ((s₁.perm List.perm_middle.symm).take x).perm
        ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
    have h₂' : counted.set m₁ (look g.regs x).1 n w = .ok (m₂, w') := by
      rw [← look_words]; exact h₂
    exact ⟨_, rfl, gets (set_fresh s₂ h₂')⟩
  | push x y =>
    injection hd with hd; subst hd
    obtain ⟨⟨m₁, w⟩, h₁, h⟩ := bind_ok.1 h
    obtain ⟨⟨σ₁, v⟩, _, s₁⟩ := (copy_same s hin y).ok h₁
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    have s₂ : Sound m₁ σ₁ ((w, v) :: look g.regs x :: (put g.regs x default ++ holds gs)) :=
      ((s₁.perm List.perm_middle.symm).take x).perm
        ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
    have h₂' : counted.push m₁ (look g.regs x).1 w = .ok (m₂, w') := by
      rw [← look_words]; exact h₂
    exact ⟨_, rfl, gets (push_fresh s₂ h₂')⟩
  | own x =>
    injection hd with hd; subst hd
    obtain ⟨⟨m₂, w'⟩, h₂, h⟩ := bind_ok.1 h
    cases h
    have h₂' : counted.own m (look g.regs x).1 = .ok (m₂, w') := by
      rw [← look_words]; exact h₂
    exact ⟨_, rfl, gets (own_fresh (s.take x) h₂').1⟩
  | move d' x =>
    simp only [Instr.made] at hd
    split at hd
    · rename_i hx
      cases hd
      obtain ⟨⟨m₂, rs₂⟩, h₁, h₂⟩ := bind_ok.1 h
      cases h₂
      obtain ⟨hdr, rfl⟩ := setReg_ok h₁
      obtain ⟨b, hb, l, hr⟩ := ho x hx
      have hb' : look (g.map (·.1)).regs x = .ref b := hb
      refine ⟨_, rfl, b, (Builds.look_put_same ..).trans hb', Mem.drop_loose hdr l, ?_⟩
      have h₃ := put_count_words (words g.regs) x default b
      have h₄ := put_count_words (put (words g.regs) x default) d (.ref b) b
      rw [one_eq hb, show one (default : Word) b = 0 from rfl] at h₃
      rw [one_eq rfl] at h₄
      rw [refsIn_cons] at hr ⊢
      have h₅ : (g.map (·.1)).regs = words g.regs := rfl
      rw [h₅] at hr
      simp only [h₅, hb]; omega
    · cases hd
  | call | ret => cases hi
  | _ => cases hd

/-! ## Calls and returns -/

variable {f : Frame Word} {fs : List (Frame Word)} {xs ys : List Var} {fn : Nat}

theorem getElem?_look {ws : List Word} {k : Nat} {w : Word} (h : ws[k]? = some w) :
    look ws k = w := look_of_getElem? h

/-- **A call passes on** the storage of its arguments that its callee claims. -/
theorem call_claimed (hf : C.Fits f.fn f.pc (.call fn xs ys)) (hs : Claimed C ⟨m, f :: fs, wd⟩)
    (h : exec counted (.call fn xs ys) m f fs wd = .ok st) : Claimed C st := by
  cases h
  obtain ⟨hx, hy, hin, hout⟩ := hf
  obtain ⟨h₁, h₂⟩ := hs
  obtain ⟨c, o, t⟩ := takeAll_ok xs f.regs
  have keep : ∀ {w}, Alone ⟨m, f :: fs, wd⟩ w → Alone ⟨m, ⟨fn, 0, (takeAll f.regs xs).1, ys⟩ ::
      { f with pc := f.pc + 1, regs := (takeAll f.regs xs).2 } :: fs, wd⟩ w := by
    rintro w ⟨b, rfl, l, hr⟩
    refine ⟨b, rfl, l, ?_⟩
    have := c b
    simp only [refsIn_cons] at hr ⊢; omega
  refine ⟨fun k hk => ?_, hy, fun x hx' => ?_, h₂.imp fun _ _ _ => keep⟩
  · obtain ⟨x, hx', hk'⟩ := hin k hk
    have he : look (takeAll f.regs xs).1 k = look f.regs x := getElem?_look (t hx k x hk')
    simp only [he]; exact keep (h₁ x hx')
  · rcases hout x hx' with h | ⟨h, hnx, hny⟩
    · exact .inl h
    · refine .inr ⟨hny, ?_⟩
      simp only [o x hnx]; exact keep (h₁ x h)

/-- **A return gives** the storage that it claims for what it returns. -/
theorem ret_claimed (hf : C.Fits f.fn f.pc (.ret xs)) (hs : Claimed C ⟨m, f :: fs, wd⟩)
    (h : exec counted (.ret xs) m f fs wd = .ok st) : Claimed C st := by
  obtain ⟨hx, hg⟩ := hf
  obtain ⟨h₁, h₂⟩ := hs
  obtain ⟨m₁, hd, h⟩ := bind_ok.1 h
  cases fs with
  | nil =>
    obtain ⟨m₂, _, h⟩ := bind_ok.1 h
    cases h; trivial
  | cons f' fs =>
    obtain ⟨⟨m₂, rs⟩, hr, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨c, _, t⟩ := takeAll_ok xs f.regs
    obtain ⟨l, c', o', t'⟩ := setRegs_ok f.rets hr
    obtain ⟨hn, hw, h₃⟩ := h₂
    have keep : ∀ {w}, Alone ⟨m, f :: f' :: fs, wd⟩ w →
        Alone ⟨m₂, { f' with regs := rs } :: fs, wd⟩ w := by
      rintro w ⟨b, rfl, lb, hr⟩
      refine ⟨b, rfl, l b (Mem.drop_loose hd lb), ?_⟩
      have := c b
      have := c' b
      simp only [refsIn_cons] at hr ⊢; omega
    refine ⟨fun x hx' => ?_, h₃.imp fun _ _ _ => keep⟩
    rcases hw x hx' with ⟨k, hk, hk'⟩ | ⟨hnr, ha⟩
    · obtain ⟨y, hy, hky⟩ := hg k hk
      have he : look rs x = look f.regs y := t' hn k x _ hk' (t hx k y hky)
      simp only [he]; exact keep (h₁ y hy)
    · simp only [o' x hnr]; exact keep ha

/-! ## Runs -/

/-- **A step keeps the claim.** -/
theorem step_claimed {P : Prog} (hC : C.Holds P) {s : State Mem Word} {s' : State (List Val) Val}
    (ha : Agree s s') (hs : Claimed C s) (h : step counted P s = .ok st) : Claimed C st := by
  obtain ⟨gs, h₁, _, _, hm⟩ := ha
  obtain ⟨m, fs, wd⟩ := s
  subst h₁
  cases gs with
  | nil => cases h; exact hs
  | cons g gs =>
    simp only [step, List.map_cons] at h
    cases hi : P[(g.map (·.1)).fn]? >>= (·[(g.map (·.1)).pc]?) with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      have hf := hC.fits _ _ i hi
      cases hl : i.leaves with
      | false =>
        obtain ⟨f', he, hst⟩ := exec_stays hl h
        obtain ⟨m', fs', wd'⟩ := st
        simp only at he; subst he
        refine hst.claimed hl hf hs fun d hd => ?_
        obtain ⟨f₂, he, h₂⟩ := exec_made hm hl h hd hs.1
        cases he; exact h₂
      | true =>
        cases i with
        | call => exact call_claimed hf hs h
        | ret => exact ret_claimed hf hs h
        | _ => cases hl

theorem collect_claimed {s : State Mem Word} {s' : State (List Val) Val} (ha : Agree s s')
    (hs : Claimed C s) : Claimed C { s with mem := counted.collect s.mem } := by
  obtain ⟨gs, h₁, _, _, hm⟩ := ha
  obtain ⟨m, fs, wd⟩ := s
  have keep : ∀ {w}, Alone ⟨m, fs, wd⟩ w → Alone ⟨m.collect, fs, wd⟩ w :=
    fun ⟨b, he, l, hr⟩ => ⟨b, he, hm.collect_loose l, hr⟩
  cases fs with
  | nil => trivial
  | cons f fs => exact ⟨fun x hx => keep (hs.1 x hx), hs.2.imp fun _ _ _ => keep⟩

/-- **A run keeps the claim**, whenever cycles are collected. -/
theorem run_claimed {P : Prog} (hC : C.Holds P) (sched : Nat → Bool) : ∀ (n : Nat)
    {s : State Mem Word} {s' : State (List Val) Val}, Agree s s' → Claimed C s →
      Claimed C (run counted P sched n s).2
  | 0, _, _, _, hs => hs
  | n + 1, s, s', ha, hs => by
    have hc : Agree (if sched n then { s with mem := counted.collect s.mem } else s) s' ∧
        Claimed C (if sched n then { s with mem := counted.collect s.mem } else s) := by
      split
      · refine ⟨?_, collect_claimed ha hs⟩
        obtain ⟨gs, h₁, h₂, hw, hm⟩ := ha
        exact ⟨gs, h₁, h₂, hw, hm.collect⟩
      · exact ⟨ha, hs⟩
    have hstep := step_same P hc.1
    simp only [run]
    cases hx : step counted P (if sched n then { s with mem := counted.collect s.mem } else s) with
    | error e => exact hc.2
    | ok t =>
      obtain ⟨t', _, ht⟩ := hstep.ok hx
      exact run_claimed hC sched n ht (step_claimed hC hc.1 hc.2 hx)

end Counts

end Stilt
