import Stilt.Counts.Machine
import Stilt.Counts.Writes

/-!
# Registers of both runs

The registers of a run over values and of one over the counted heap, taken as one list of pairs, a
word with the value it stands for. So what the program holds is that list, for every call that
hasn't returned, and setting a register is one step of it (`setReg_same`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap Var look put look_map map_put)

/-- Two results that agree: both give something, and what they give is related, or both stop alike,
by one panic or stuck. Neither is a fault. -/
def Same {A B : Type} (R : A → B → Prop) : Except Stop A → Except Stop B → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e' ∧ e ≠ .fault
  | _, _ => False

theorem Same.bind {A B A' B' : Type} {R : A → B → Prop} {S : A' → B' → Prop} {x : Except Stop A}
    {y : Except Stop B} {f : A → Except Stop A'} {g : B → Except Stop B'} (h : Same R x y)
    (k : ∀ a b, R a b → Same S (f a) (g b)) : Same S (x >>= f) (y >>= g) := by
  match x, y, h with
  | .ok a, .ok b, h => exact k a b h
  | .error _, .error _, h => exact h

/-- Two operations that the program has on no such value. -/
theorem Same.stuck {A B : Type} {R : A → B → Prop} : Same R (.error .stuck) (.error .stuck) :=
  ⟨rfl, nofun⟩

/-- Two panics of one kind. -/
theorem Same.panic {A B : Type} {R : A → B → Prop} {k : PanicKind} :
    Same R (.error (.panic k)) (.error (.panic k)) := ⟨rfl, nofun⟩

theorem panics_same {β : Type} (x : Except PanicKind β) :
    Same (fun n n' => n = n') (panics x) (panics x) := by
  cases x with
  | ok n => exact rfl
  | error k => exact .panic

variable {m : Mem} {σ : List Val} {ps rs : List Pair} {p : Pair} {d x : Var}

/-- The words of a frame's pairs are the frame's words. -/
theorem look_words (rs : List Pair) (x : Var) : look (words rs) x = (look rs x).1 :=
  look_map (fun p : Pair => p.1) rfl rs x

theorem look_vals (rs : List Pair) (x : Var) : look (vals rs) x = (look rs x).2 :=
  look_map (fun p : Pair => p.2) rfl rs x

theorem put_words (rs : List Pair) (x : Var) (p : Pair) :
    put (words rs) x p.1 = words (put rs x p) := (map_put (fun p : Pair => p.1) rfl rs x p).symm

theorem put_vals (rs : List Pair) (x : Var) (p : Pair) :
    put (vals rs) x p.2 = vals (put rs x p) := (map_put (fun p : Pair => p.2) rfl rs x p).symm

/-- What a register holds is one of the frame's pairs, or 0. -/
theorem look_mem (rs : List Pair) (x : Var) : look rs x ∈ rs ∨ look rs x = default := by
  induction rs generalizing x with
  | nil => exact .inr rfl
  | cons r rs ih =>
    cases x with
    | zero => exact .inl List.mem_cons_self
    | succ x => exact (ih x).imp (List.mem_cons_of_mem _) id

theorem mem_put {q : Pair} (hq : q ∈ put rs x p) : q = p ∨ q ∈ rs ∨ q = default := by
  induction x generalizing rs with
  | zero =>
    cases rs with
    | nil => exact .inl (by simpa [put] using hq)
    | cons r rs => exact (List.mem_cons.1 hq).imp id fun h => .inl (List.mem_cons_of_mem _ h)
  | succ x ih =>
    cases rs with
    | nil =>
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inr (.inr rfl)
      · exact (ih hq).imp id (Or.imp (fun h => by cases h) id)
    | cons r rs =>
      rcases List.mem_cons.1 hq with rfl | hq
      · exact .inr (.inl List.mem_cons_self)
      · exact (ih hq).imp id (Or.imp (List.mem_cons_of_mem _) id)

/-- How many references to the object at `b` a word is. -/
def one (w : Word) (b : Nat) : Nat := if w = .ref b then 1 else 0

theorem count_cons (w : Word) (ws : List Word) (b : Nat) :
    (w :: ws).count (.ref b) = ws.count (.ref b) + one w b := by
  simp [one, List.count_cons]

theorem one_default (b : Nat) : one (default : Pair).1 b = 0 := rfl

/-- Setting a register puts one word in the place of another. -/
theorem put_count (rs : List Pair) (x : Var) (p : Pair) (b : Nat) :
    (words (put rs x p)).count (.ref b) + one (look rs x).1 b =
      (words rs).count (.ref b) + one p.1 b := by
  have h0 := one_default b
  induction x generalizing rs with
  | zero =>
    cases rs with
    | nil => simp only [put, look, words, List.map_cons, List.map_nil, count_cons, h0, Nat.add_zero]
    | cons r rs => simp only [put, look, words, List.map_cons, count_cons]; omega
  | succ x ih =>
    cases rs with
    | nil =>
      have := ih []
      simp only [put, words, List.map_cons, List.map_nil, count_cons, h0] at this ⊢
      simpa using this
    | cons r rs =>
      have := ih rs
      simp only [put, look, words, List.map_cons, count_cons] at this ⊢
      omega

theorem Sound.stands_look (s : Sound m σ ps) (hs : ∀ q ∈ rs, q ∈ ps) (x : Var) :
    Stands m.heap m.handles (look rs x).1 (look rs x).2 := by
  rcases look_mem rs x with h | h
  · exact s.stands _ (hs _ h)
  · rw [h]; exact .num 0

/-- A pair in hand goes in a register, and what the register held is in hand. -/
theorem Sound.exchange (s : Sound m σ (p :: (rs ++ ps))) (x : Var) :
    Sound m σ (look rs x :: (put rs x p ++ ps)) := by
  refine s.of_count (fun q hq => ?_) fun b => ?_
  · simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact s.stands_look (fun q hq => by simp [hq]) x
    · rcases mem_put hq with rfl | hq | rfl
      · exact s.stands _ List.mem_cons_self
      · exact s.stands q (by simp [hq])
      · exact .num 0
    · exact s.stands q (by simp [hq])
  · have := put_count rs x p b
    simp only [words, List.map_cons, List.map_append, List.count_append, count_cons] at this ⊢
    omega

/-- A number in hand is nothing to release. -/
theorem Sound.zero (s : Sound m σ ps) : Sound m σ (default :: ps) :=
  s.of_count (fun q hq => (List.mem_cons.1 hq).elim (fun h => h ▸ .num 0) (s.stands q)) fun b => by
    simp [show (default : Pair).1 = .num 0 from rfl]

theorem Sound.unzero (s : Sound m σ (default :: ps)) : Sound m σ ps :=
  s.of_count (fun q hq => s.stands q (List.mem_cons_of_mem _ hq)) fun b => by
    simp [show (default : Pair).1 = .num 0 from rfl]

/-- What a register holds is taken out of it. -/
theorem Sound.take (s : Sound m σ (rs ++ ps)) (x : Var) :
    Sound m σ (look rs x :: (put rs x default ++ ps)) := s.zero.exchange x

theorem look_put_default (rs : List Pair) (x : Var) : look (put rs x default) x = default :=
  Builds.look_put_same rs x default

theorem put_put (rs : List Pair) (x : Var) (p q : Pair) : put (put rs x q) x p = put rs x p := by
  induction x generalizing rs with
  | zero => cases rs <;> rfl
  | succ x ih => cases rs <;> simp [put, ih]

/-- A pair in hand goes back in the register that was emptied for it. -/
theorem Sound.give (s : Sound m σ (p :: (put rs x default ++ ps))) :
    Sound m σ (put rs x p ++ ps) := by
  have := s.exchange (rs := put rs x default) x
  rw [look_put_default, put_put] at this
  exact this.unzero

/-! ## Setting a register -/

/-- What both runs hold after a step that changes the registers `rs`, whose callers and hands hold
`ps`. -/
def Regs (ps : List Pair) (r : Mem × List Word) (r' : List Val × List Val) : Prop :=
  ∃ rs, r.2 = words rs ∧ r'.2 = vals rs ∧ Sound r.1 r'.1 (rs ++ ps)

/-- What both runs hold with a word more in hand. -/
def Hand (ps : List Pair) (r : Mem × Word) (r' : List Val × Val) : Prop :=
  Sound r.1 r'.1 ((r.2, r'.2) :: ps)

/-- **Setting a register** does the same in both runs: what it held is released. -/
theorem setReg_same {w : Word} {v : Val} (s : Sound m σ ((w, v) :: (rs ++ ps))) (d : Var) :
    Same (Regs ps) (setReg counted m (words rs) d w) (setReg byValue σ (vals rs) d v) := by
  obtain ⟨m', h', s', _⟩ := (show Sound m σ ([look rs d] ++ (put rs d (w, v) ++ ps)) from
    s.exchange d).drop
  have h₁ : setReg counted m (words rs) d w = .ok (m', put (words rs) d w) := by
    unfold setReg
    rw [look_words]
    have : counted.drop m [(look rs d).1] = .ok m' := h'
    rw [this]; rfl
  rw [h₁]
  exact ⟨put rs d (w, v), put_words rs d (w, v), put_vals rs d (w, v), s'⟩

theorem perm_left_comm (as bs cs : List Pair) : (as ++ (bs ++ cs)).Perm (bs ++ (as ++ cs)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- What registers hold is taken out of them alike in both runs. -/
theorem takeAll_same (xs : List Var) : ∀ (rs ps : List Pair), Sound m σ (rs ++ ps) →
    ∃ as rs', takeAll (words rs) xs = (words as, words rs') ∧
      takeAll (vals rs) xs = (vals as, vals rs') ∧ Sound m σ (as ++ (rs' ++ ps)) := by
  induction xs with
  | nil => exact fun rs ps s => ⟨[], rs, rfl, rfl, s⟩
  | cons x xs ih =>
    intro rs ps s
    obtain ⟨as, rs', h₁, h₂, s₂⟩ := ih (put rs x default) (look rs x :: ps)
      ((s.take x).perm List.perm_middle.symm)
    refine ⟨look rs x :: as, rs', ?_, ?_, s₂.perm ?_⟩
    · simp only [takeAll, look_words]
      rw [show put (words rs) x default = words (put rs x default) from put_words rs x default, h₁]
      rfl
    · simp only [takeAll, look_vals]
      rw [show put (vals rs) x default = vals (put rs x default) from put_vals rs x default, h₂]
      rfl
    · rw [← List.append_assoc]
      refine List.perm_middle.trans ?_
      rw [List.append_assoc]; exact .refl _

theorem setRegs_same (ds : List Var) : ∀ (as rs : List Pair) (m : Mem) (σ : List Val),
    Sound m σ (as ++ (rs ++ ps)) →
      Same (Regs ps) (setRegs counted m (words rs) ds (words as))
        (setRegs byValue σ (vals rs) ds (vals as)) := by
  induction ds with
  | nil =>
    intro as rs m σ s
    obtain ⟨m', h', s', _⟩ := s.drop
    have h₁ : setRegs counted m (words rs) [] (words as) = .ok (m', words rs) := by
      have : counted.drop m (words as) = .ok m' := h'
      simp only [setRegs, this]; rfl
    have h₂ : setRegs byValue σ (vals rs) [] (vals as) = .ok (σ, vals rs) := by
      simp only [setRegs]; rfl
    rw [h₁, h₂]
    exact ⟨rs, rfl, rfl, s'⟩
  | cons d ds ih =>
    intro as rs m σ s
    cases as with
    | nil => exact ⟨rs, rfl, rfl, s⟩
    | cons a as =>
      refine Same.bind (setReg_same (rs := rs) (ps := as ++ ps) (s.perm ?_) d) ?_
      · exact List.Perm.cons _ (perm_left_comm as rs ps)
      · rintro ⟨m', ws⟩ ⟨σ', vs⟩ ⟨rs', rfl, rfl, s'⟩
        exact ih as rs' m' σ' (s'.perm (perm_left_comm rs' as ps))

/-! ## Reading registers -/

theorem toNum_same (hs : Stands m.heap m.handles p.1 p.2) :
    Same (fun n n' => n = n') (counted.toNum p.1) (byValue.toNum p.2) := by
  obtain ⟨w, v⟩ := p
  cases hs with
  | num n => exact rfl
  | node => exact .stuck
  | handle => exact .stuck

theorem nums_same (s : Sound m σ (rs ++ ps)) : ∀ xs : List Var,
    Same (fun n n' => n = n') (nums counted (words rs) xs) (nums byValue (vals rs) xs)
  | [] => rfl
  | x :: xs => by
    refine Same.bind (R := fun n n' => n = n') ?_ fun a b hab => ?_
    · rw [look_words, look_vals]
      exact toNum_same (s.stands_look (fun q hq => List.mem_append_left _ hq) x)
    · refine Same.bind (nums_same s xs) fun c d hcd => ?_
      subst hab hcd; exact rfl

/-- **A copy of a register** counts a reference. -/
theorem copy_same (s : Sound m σ ps) (hs : ∀ q ∈ rs, q ∈ ps) (x : Var) :
    Same (Hand ps) (counted.copy m (look (words rs) x)) (byValue.copy σ (look (vals rs) x)) := by
  obtain ⟨m', h', s', _⟩ := s.dup (s.stands_look hs x)
  have h₁ : counted.copy m (look (words rs) x) = .ok (m', (look rs x).1) := by
    rw [look_words]; simp only [counted, h']; rfl
  rw [h₁, look_vals]
  exact s'

theorem copyAll_same (xs : List Var) : ∀ (m : Mem) (σ : List Val) (qs : List Pair),
    Sound m σ qs → (∀ q ∈ rs, q ∈ qs) →
      Same (fun r r' => ∃ as, r.2 = words as ∧ r'.2 = vals as ∧ Sound r.1 r'.1 (as ++ qs))
        (copyAll counted (words rs) m xs) (copyAll byValue (vals rs) σ xs) := by
  induction xs with
  | nil => exact fun m σ qs s _ => ⟨[], rfl, rfl, s⟩
  | cons x xs ih =>
    intro m σ qs s hs
    refine Same.bind (copy_same s hs x) ?_
    rintro ⟨m₁, w⟩ ⟨σ₁, v⟩ s₁
    refine Same.bind (ih m₁ σ₁ ((w, v) :: qs) s₁ fun q hq => List.mem_cons_of_mem _ (hs q hq)) ?_
    rintro ⟨m₂, ws⟩ ⟨σ₂, vs⟩ ⟨as, rfl, rfl, s₂⟩
    exact ⟨(w, v) :: as, rfl, rfl, s₂.perm List.perm_middle⟩

end Counts

end Stilt
