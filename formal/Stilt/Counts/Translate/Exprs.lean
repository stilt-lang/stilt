import Stilt.Counts.Translate.Operations

/-!
# Pieces of code, put together

What the code of each form of expression does, given what the code of its parts does: a binding ends
with its body, an assignment gives a slot its new value, and a loop goes back to its start.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {K : Site} {outs : List Nat} {l : Option (Nat × Nat)} {Γ : Slots}
  {r mid fin pc : Nat} {R R' : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {S : State (List Val) Val} {α β : Type} {V W : α → List Val → Prop} {o : Outcome Copy.State α}

theorem CodeAt.cast {f pc pc' : Nat} {c : List Instr} (h : CodeAt P f pc c) (he : pc = pc') :
    CodeAt P f pc' c := he ▸ h

/-- What the code leaves in its register. -/
abbrev InReg (r : Nat) : Value → List Val → Prop := fun v R => Rep v (look R r)

/-- An expression that has ended, where it is. -/
theorem Post.here {v : α} (hv : V v R) (e : Env R ρ Γ) (hw : w.out = text wd.out) :
    Post P K outs l Γ r pc R V (K.at pc R wd) (.done v (ρ, w)) :=
  ⟨R, wd, .refl _, hv, e, .refl, hw⟩

/-- An expression that has ended, some instructions further. -/
theorem Post.ends {v : α} (s : Star P (K.at pc R wd) (K.at fin R' wd)) (hv : V v R')
    (e : Env R' ρ Γ) (k : Keeps Γ r R R') (hw : w.out = text wd.out) :
    Post P K outs l Γ r fin R V (K.at pc R wd) (.done v (ρ, w)) := ⟨R', wd, s, hv, e, k, hw⟩

/-- Instructions after a value. -/
theorem Post.finish (h : Post P K outs l Γ r mid R V S o)
    (hf : ∀ v ρ (w : Stilt.World) R₁ wd₁, V v R₁ → Env R₁ ρ Γ → w.out = text wd₁.out →
      ∃ R₂, Star P (K.at mid R₁ wd₁) (K.at fin R₂ wd₁) ∧ W v R₂ ∧ Env R₂ ρ Γ ∧ Keeps Γ r R₁ R₂) :
    Post P K outs l Γ r fin R W S o := by
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    obtain ⟨R₂, s₂, hv₂, e₂, k₂⟩ := hf v ρ w R₁ wd₁ hv e hw
    exact ⟨R₂, wd₁, s.trans s₂, hv₂, e₂, k.trans k₂ (Nat.le_refl _), hw⟩
  | .jumped .brk (ρ, w), h => exact h
  | .jumped .cont (ρ, w), h => exact h
  | .jumped (.ret v) (ρ, w), h => exact h
  | .panicked k (ρ, w), h => exact h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

/-- Code after code, where what follows may use the first's outcome. -/
theorem Post.bind_eq {m : Outcome Copy.State α} {g : α → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (h : Post P K outs l Γ r mid R V S m)
    (hg : ∀ a ρ (w : Stilt.World) R₁ wd₁, m = .done a (ρ, w) → V a R₁ → Env R₁ ρ Γ →
      w.out = text wd₁.out → Post P K outs l Γ r fin R₁ W (K.at mid R₁ wd₁) (g a (ρ, w))) :
    Post P K outs l Γ r fin R W S (m.bind g) := by
  match m, h, hg with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩, hg =>
    exact (hg v ρ w R₁ wd₁ rfl hv e hw).from s k (Nat.le_refl _)
  | .jumped .brk (ρ, w), h, _ => exact h
  | .jumped .cont (ρ, w), h, _ => exact h
  | .jumped (.ret v) (ρ, w), h, _ => exact h
  | .panicked k (ρ, w), h, _ => exact h
  | .raised .., h, _ | .ended .raisedAfterResume _, h, _ | .performed .., h, _ => exact h.elim
  | .outOfFuel, _, _ | .stuck, _, _ => trivial

/-- Code after code that keeps the register `r` too, which what follows may change. -/
theorem Post.low {r₁ : Nat} {m : Outcome Copy.State α} {g : α → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (h : Post P K outs l Γ r₁ mid R V S m) (hr : r ≤ r₁)
    (hg : ∀ a ρ (w : Stilt.World) R₁ wd₁, V a R₁ → Env R₁ ρ Γ → Keeps Γ r₁ R R₁ →
      w.out = text wd₁.out → Post P K outs l Γ r fin R₁ W (K.at mid R₁ wd₁) (g a (ρ, w))) :
    Post P K outs l Γ r fin R W S (m.bind g) := by
  have low : ∀ {R₁}, Keeps Γ r₁ R R₁ → Keeps Γ r R R₁ := fun k y hy hn =>
    k y (Nat.lt_of_lt_of_le hy hr) hn
  match m, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    exact (hg v ρ w R₁ wd₁ hv e k hw).from s (low k) (Nat.le_refl _)
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ => exact ⟨q, R₁, wd₁, hl, s, e, low k, hw⟩
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ => exact ⟨q, R₁, wd₁, hl, s, e, low k, hw⟩
  | .jumped (.ret v) (ρ, w), h => exact h
  | .panicked k (ρ, w), h => exact h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

/-- A jump to the end. -/
theorem Post.jump (h : Post P K outs l Γ r mid R V S o)
    (hi : instr? P K.fn mid = some (.jump fin)) :
    Post P K outs l Γ r fin R V S o :=
  h.finish fun _ _ _ R₁ _ hv e _ => ⟨R₁, .jump hi, hv, e, .refl⟩

/-- **A binding ends with its body**, whose value goes to the binding's register. -/
theorem Post.unbind {x : Name} {o : Outcome Copy.State Value}
    (h : Post P K outs l ((x, r) :: Γ) (r + 1) mid R (InReg (r + 1)) S o)
    (hi : instr? P K.fn mid = some (.move r (r + 1))) (hb : Below outs Γ r) :
    Post P K outs l Γ r (mid + 1) R (InReg r) S (o.unbind Copy.memory) := by
  have keep : ∀ {R'}, Keeps ((x, r) :: Γ) (r + 1) R R' → Keeps Γ r R R' := fun k y hy hn =>
    k y (Nat.lt_succ_of_lt hy) fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Nat.ne_of_gt hy
      · exact hn q hq
  have tail : ∀ {R' ρ}, Env R' ρ ((x, r) :: Γ) → Env R' ρ.tail Γ := fun e => by
    cases e with | cons _ t => exact t
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    refine ⟨_, wd₁, s.trans (.move hi), ?_, ?_, ?_, hw⟩
    · simp only [InReg, Builds.look_put_same]; exact hv
    · exact ((tail e).put hb (Nat.le_succ _) _).put hb (Nat.le_refl _) _
    · exact ((keep k).trans (.put (Nat.le_succ _) _) (Nat.le_refl _)).trans
        (.put (Nat.le_refl _) _) (Nat.le_refl _)
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, s, tail e, keep k, hw⟩
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, s, tail e, keep k, hw⟩
  | .jumped (.ret v) (ρ, w), ⟨pc, q, R₁, wd₁, s, hi, hq, hv, e, hw⟩ =>
    exact ⟨pc, q, R₁, wd₁, s, hi, hq, hv, tail e, hw⟩
  | .panicked k (ρ, w), ⟨R₁, wd₁, s, e, hw⟩ => exact ⟨R₁, wd₁, s, tail e, hw⟩
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

theorem bindInit_copy (x : Name) (init : Expr) (v : Value) :
    Copy.memory.bindInit (ρ, w) x init v = ((x, v) :: ρ, w) := by cases init <;> rfl

/-! ## Values read as integers, Booleans and parts -/

/-- An integer, read from a register. -/
theorem Post.int {x : Nat} {v : Value} {g : Int → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (hv : Rep v (look R x))
    (h : ∀ n : Int64, look R x = .num n → Post P K outs l Γ r fin R W S (g n.toInt (ρ, w))) :
    Post P K outs l Γ r fin R W S ((Eval.asInt v (ρ, w)).bind g) := by
  generalize hu : look R x = u at hv
  cases hv with
  | int n => exact h n hu
  | _ => trivial

theorem Post.bool {x : Nat} {v : Value} {g : Bool → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (hv : Rep v (look R x))
    (h : ∀ b : Bool, look R x = .num (if b then 1 else 0) →
      Post P K outs l Γ r fin R W S (g b (ρ, w))) :
    Post P K outs l Γ r fin R W S ((Eval.asBool v (ρ, w)).bind g) := by
  generalize hu : look R x = u at hv
  cases hv with
  | bool b => exact h b hu
  | _ => trivial

/-- An index that is in a list is in the node that stands for it. -/
theorem elem_slot {vs : List Value} {ws : List Val} {n : Int64} {v : Value}
    (h : elemAt? vs n.toInt = some v) (hl : vs.length = ws.length) :
    slot? n ws.length = some n.toInt.toNat ∧ vs[n.toInt.toNat]? = some v ∧
      n.toInt.toNat < ws.length := by
  unfold elemAt? at h
  split at h
  · rename_i h0
    have hi := (List.getElem?_eq_some_iff.1 h).1
    refine ⟨?_, h, hl ▸ hi⟩
    unfold slot?
    rw [ite_eq_left ⟨h0, by omega⟩]
  · cases h

/-- An index that isn't in a list isn't in the node that stands for it. -/
theorem no_slot {vs : List Value} {ws : List Val} {n : Int64} (h : elemAt? vs n.toInt = none)
    (hl : vs.length = ws.length) : slot? n ws.length = none := by
  unfold elemAt? at h
  unfold slot?
  refine ite_eq_right fun hn => ?_
  rw [ite_eq_left hn.1] at h
  have := List.getElem?_eq_none_iff.1 h
  omega

theorem getD_eq {ws : List Val} {k : Nat} (h : k < ws.length) :
    ws[k]? = some (ws.getD k default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **Reading an element**, or a panic when the list has none there. -/
theorem index_post {x y : Nat} {v : Value} {n : Int64} (hv : Rep v (look R x))
    (hn : look R y = .num n) (hi : instr? P K.fn pc = some (.part r x y))
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (InReg r) (K.at pc R wd)
      (Eval.ofExcept (v.get [.index n.toInt]) (ρ, w)) := by
  generalize hu : look R x = u at hv
  cases hv with
  | @list vs ws hl hs =>
    simp only [Value.get]
    cases he : elemAt? vs n.toInt with
    | none => exact ⟨R, wd, .part hi hu hn (no_slot he hl), e, hw⟩
    | some v' =>
      obtain ⟨hk, hv', hlt⟩ := elem_slot he hl
      refine Post.ends (.part hi hu hn hk) ?_ (e.put hb (Nat.le_refl _) _)
        (.put (Nat.le_refl _) _) hw
      simp only [InReg, Builds.look_put_same]
      exact hs _ _ _ hv' (getD_eq hlt)
  | _ => trivial

/-! ## Assignments -/

theorem write_var {x : Name} {u v : Value} (h : ρ.lookup x = some u) :
    Copy.memory.write (ρ, w) x [] v = .ok (assocSet ρ x v, w) := by
  show (·, w) <$> Copy.write ρ x [] v = _
  simp only [Copy.write, h, Value.set]; rfl

/-- **An assignment of a variable** moves the value to its slot. -/
theorem assign_post {x : Name} {p : Nat} {v : Value} (hv : Rep v (look R r))
    (hp : Γ.lookup x = some p) (hi : instr? P K.fn pc = some (.move p r)) (e : Env R ρ Γ)
    (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (InReg r) (K.at pc R wd)
      ((Eval.update (fun s => Copy.memory.write s x [] v) (ρ, w)).bind
        fun _ s => .done .unit s) := by
  obtain ⟨u, hu, _⟩ := e.lookup hp
  have hpr : p < r := hb.lt _ (mem_of_lookup' hp)
  simp only [Eval.update, write_var hu, Outcome.bind]
  refine Post.ends (.move hi) ?_ (e.assign hb.nodup hp (fun q hq hne => ?_) ?_)
    (fun y hy hn => ?_) hw
  · simp only [InReg]
    rw [Builds.look_put_ne _ _ (Nat.ne_of_gt hpr), Builds.look_put_same]; exact .unit
  · rw [Builds.look_put_ne _ _ hne, Builds.look_put_ne _ _ (Nat.ne_of_lt (hb.lt q hq))]
  · rw [Builds.look_put_same]; exact hv
  · rw [Builds.look_put_ne _ _ fun he => hn _ (mem_of_lookup' hp) he.symm,
      Builds.look_put_ne _ _ (Nat.ne_of_lt hy)]

/-- **An assignment of an element** writes it where the list is. -/
theorem assign_elem_post {x : Name} {p : Nat} {v : Value} {n : Int64} (hn : look R r = .num n)
    (hv : Rep v (look R (r + 1))) (hp : Γ.lookup x = some p)
    (hc : CodeAt P K.fn pc [.set p r (r + 1), .num r 0, .num (r + 1) 0]) (e : Env R ρ Γ)
    (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 3) R (InReg r) (K.at pc R wd)
      ((Eval.update (fun s => Copy.memory.write s x [.index n.toInt] v) (ρ, w)).bind
        fun _ s => .done .unit s) := by
  obtain ⟨u, hu, hr⟩ := e.lookup hp
  have hpr : p < r := hb.lt _ (mem_of_lookup' hp)
  have hwr : Copy.memory.write (ρ, w) x [.index n.toInt] v =
      (·, w) <$> ((assocSet ρ x ·) <$> u.set [.index n.toInt] v) := by
    show (·, w) <$> Copy.write ρ x [.index n.toInt] v = _
    simp only [Copy.write, hu]
  simp only [Eval.update, hwr]
  generalize hq : look R p = q at hr
  cases hr with
  | @list vs ws hl hs =>
    simp only [Value.set]
    cases he : elemAt? vs n.toInt with
    | none => exact ⟨R, wd, .set hc.head hq hn (no_slot he hl), e, hw⟩
    | some v' =>
      obtain ⟨hk, hv', hlt⟩ := elem_slot he hl
      have hst := (Star.set (wd := wd) hc.head hq hn hk).trans
        ((Star.num hc.tail.head).trans (Star.num hc.tail.tail.head))
      refine Post.ends hst ?_ ?_ (fun y hy hny => ?_) hw
      · simp only [InReg]
        rw [Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self r)), Builds.look_put_same]
        exact .unit
      · refine ((e.assign (R' := put R p _) hb.nodup hp (fun q hq hne =>
          Builds.look_put_ne _ _ hne) ?_).put hb (Nat.le_refl _) _).put hb (Nat.le_succ _) _
        rw [Builds.look_put_same]
        refine .list (by simp [hl]) fun i a b ha hb' => ?_
        by_cases hik : n.toInt.toNat = i
        · subst hik
          rw [List.getElem?_set_self (hl ▸ hlt)] at ha
          rw [List.getElem?_set_self hlt] at hb'
          cases ha; cases hb'; exact hv
        · rw [List.getElem?_set_ne hik] at ha hb'
          exact hs i a b ha hb'
      · rw [Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hy)),
          Builds.look_put_ne _ _ (Nat.ne_of_lt hy),
          Builds.look_put_ne _ _ fun he => hny _ (mem_of_lookup' hp) he.symm]
  | _ => trivial

end Translate

end Counts

end Stilt
