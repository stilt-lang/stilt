import Stilt.Counts.Translate.Operations

/-!
# Pieces of code, put together

What the code of each form of expression does, given what the code of its parts does: a binding ends
with its body, a read takes a part, and an assignment writes a part where it is, however deep.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Known} {K : Site} {F : Fn} {l : Exits} {Γ : Slots}
  {r mid fin pc : Nat} {R R' : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {S : State (List Val) Val} {α β : Type} {V W : α → List Val → Prop} {o : Outcome Copy.State α}
  {σ φ τ : Ty}

theorem CodeAt.cast {f pc pc' : Nat} {c : List Instr} (h : CodeAt P f pc c) (he : pc = pc') :
    CodeAt P f pc' c := he ▸ h

/-- Instructions after a value. -/
theorem Post.finish (h : Post P D K F l Γ r mid R V S o)
    (hf : ∀ v ρ (w : Stilt.World) R₁ wd₁, V v R₁ → Env D R₁ ρ Γ → w.out = text wd₁.out →
      ∃ R₂, Star P (K.at mid R₁ wd₁) (K.at fin R₂ wd₁) ∧ W v R₂ ∧ Env D R₂ ρ Γ ∧ Keeps Γ r R₁ R₂) :
    Post P D K F l Γ r fin R W S o := by
  refine h.imp id fun h => ?_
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
    {W : β → List Val → Prop} (h : Post P D K F l Γ r mid R V S m)
    (hg : ∀ a ρ (w : Stilt.World) R₁ wd₁, m = .done a (ρ, w) → V a R₁ → Env D R₁ ρ Γ →
      w.out = text wd₁.out → Post P D K F l Γ r fin R₁ W (K.at mid R₁ wd₁) (g a (ρ, w))) :
    Post P D K F l Γ r fin R W S (m.bind g) := by
  rcases h with h | h
  · exact .inl h
  match m, h, hg with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩, hg =>
    exact (hg v ρ w R₁ wd₁ rfl hv e hw).from s k (Nat.le_refl _)
  | .jumped .brk (ρ, w), h, _ => exact .inr h
  | .jumped .cont (ρ, w), h, _ => exact .inr h
  | .jumped (.ret v) (ρ, w), h, _ => exact .inr h
  | .panicked k (ρ, w), h, _ => exact .inr h
  | .raised .., h, _ | .ended .raisedAfterResume _, h, _ | .performed .., h, _ => exact h.elim
  | .outOfFuel, _, _ | .stuck, _, _ => exact .inr trivial

/-- Code after code that keeps the register `r` too, which what follows may change. -/
theorem Post.low {r₁ : Nat} {m : Outcome Copy.State α} {g : α → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (h : Post P D K F l Γ r₁ mid R V S m) (hr : r ≤ r₁)
    (hg : ∀ a ρ (w : Stilt.World) R₁ wd₁, V a R₁ → Env D R₁ ρ Γ → Keeps Γ r₁ R R₁ →
      w.out = text wd₁.out → Post P D K F l Γ r fin R₁ W (K.at mid R₁ wd₁) (g a (ρ, w))) :
    Post P D K F l Γ r fin R W S (m.bind g) := by
  have low : ∀ {R₁}, Keeps Γ r₁ R R₁ → Keeps Γ r R R₁ := fun k y hy hn =>
    k y (Nat.lt_of_lt_of_le hy hr) hn
  rcases h with h | h
  · exact .inl h
  match m, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ =>
    exact (hg v ρ w R₁ wd₁ hv e k hw).from s (low k) (Nat.le_refl _)
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact .inr ⟨q, R₁, wd₁, hl, s, e, low k, hw⟩
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact .inr ⟨q, R₁, wd₁, hl, s, e, low k, hw⟩
  | .jumped (.ret v) (ρ, w), h => exact .inr h
  | .panicked k (ρ, w), h => exact .inr h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => exact .inr trivial

/-- A jump to the end. -/
theorem Post.jump (h : Post P D K F l Γ r mid R V S o)
    (hi : instr? P K.fn mid = some (.jump fin)) :
    Post P D K F l Γ r fin R V S o :=
  h.finish fun _ _ _ R₁ _ hv e _ => ⟨R₁, .jump hi, hv, e, .refl⟩

/-! ## Scopes -/

/-- **A binding ends with its body**: its variable goes, and its register is free again. -/
theorem Post.pop {x : Name} {s : Slot} {r' : Nat} (h : Post P D K F l ((x, s) :: Γ) r' fin R V S o)
    (hs : r ≤ s.reg) (hr : r ≤ r') : Post P D K F l Γ r fin R V S (o.unbind Copy.memory) := by
  have keep : ∀ {R'}, Keeps ((x, s) :: Γ) r' R R' → Keeps Γ r R R' := fun k y hy hn =>
    k y (Nat.lt_of_lt_of_le hy hr) fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hy hs)
      · exact hn q hq
  have tail : ∀ {R' ρ}, Env D R' ρ ((x, s) :: Γ) → Env D R' ρ.tail Γ := fun e => by
    cases e with | cons _ t => exact t
  refine h.imp id fun h => ?_
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, hv, e, k, hw⟩ => exact ⟨R₁, wd₁, s, hv, tail e, keep k, hw⟩
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, s, tail e, keep k, hw⟩
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hl, s, e, k, hw⟩ =>
    exact ⟨q, R₁, wd₁, hl, s, tail e, keep k, hw⟩
  | .jumped (.ret v) (ρ, w), ⟨pc, q, R₁, wd₁, s, hi, hq, hv, e, hw⟩ =>
    exact ⟨pc, q, R₁, wd₁, s, hi, hq, hv, tail e, hw⟩
  | .panicked k (ρ, w), ⟨R₁, wd₁, s, e, hw⟩ => exact ⟨R₁, wd₁, s, tail e, hw⟩
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

/-- Several variables, each in a register of its own from `b` on, and the code of their scope. -/
theorem vars_post {r' : Nat} {m : Eval Copy.State α} : ∀ {xs : List Name} {us : List Value}
    {ts : List Ty} {b : Nat} {Γ : Slots} {ρ : List (Name × Value)}, ts.length = xs.length →
      Holds D b ts us R → Env D R ρ Γ → r ≤ b → r ≤ r' →
      (∀ ρ', Env D R ρ' (binds xs ts b Γ) →
        Post P D K F l (binds xs ts b Γ) r' fin R V S (m (ρ', w))) →
      Post P D K F l Γ r fin R V S (Eval.withVars Copy.memory (xs.zip us) m (ρ, w))
  | [], us, [], b, Γ, ρ, _, _, e, _, hr, h => (h ρ e).from (.refl _) .refl hr
  | x :: xs, us, τ :: ts, b, Γ, ρ, hl, hu, e, hb, hr, h => by
    obtain ⟨v, us, rfl, hv, hu⟩ := hu.uncons
    have := vars_post (xs := xs) (ts := ts) (Γ := (x, ⟨b, τ⟩) :: Γ) (ρ := (x, v) :: ρ)
      (by simpa using hl) hu (.cons (.inr hv) e) (Nat.le_succ_of_le hb) hr h
    exact this.pop hb (Nat.le_refl r)
  | [], _, _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl

theorem Below.binds {outs : List Nat} : ∀ {xs : List Name} {ts : List Ty} {b : Nat} {Γ : Slots},
    ts.length = xs.length → Below outs Γ b → Below outs (binds xs ts b Γ) (b + xs.length)
  | [], [], _, _, _, h => h
  | x :: xs, τ :: ts, b, Γ, hl, h => by
    have := Below.binds (xs := xs) (ts := ts) (by simpa using hl) (h.bind x τ)
    rwa [show b + 1 + xs.length = b + (x :: xs).length by simp only [List.length_cons]; omega]
      at this
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

theorem bindInit_copy (x : Name) (init : Expr) (v : Value) :
    Copy.memory.bindInit (ρ, w) x init v = ((x, v) :: ρ, w) := by cases init <;> rfl

/-! ## Values read as integers, Booleans and parts -/

/-- An integer, read from a register. -/
theorem Post.int {x : Nat} {v : Value} {g : Int → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (hv : Rep D .i64 v (look R x))
    (h : ∀ n : Int64, look R x = .num n → Post P D K F l Γ r fin R W S (g n.toInt (ρ, w))) :
    Post P D K F l Γ r fin R W S ((Eval.asInt v (ρ, w)).bind g) := by
  obtain ⟨n, rfl, hn⟩ := hv.int_inv; exact h n hn

theorem Post.bool {x : Nat} {v : Value} {g : Bool → Copy.State → Outcome Copy.State β}
    {W : β → List Val → Prop} (hv : Rep D .bool v (look R x))
    (h : ∀ b : Bool, look R x = .num (if b then 1 else 0) →
      Post P D K F l Γ r fin R W S (g b (ρ, w))) :
    Post P D K F l Γ r fin R W S ((Eval.asBool v (ρ, w)).bind g) := by
  obtain ⟨b, rfl, hb⟩ := hv.bool_inv; exact h b hb

/-- **Reading a part**, or a panic when the list has none there. -/
theorem part_post {x y : Nat} {v : Value} {n : Int64} {s : Step} (hv : Rep D σ v (look R x))
    (hs : Elem D σ s n φ) (hn : look R y = .num n) (hi : instr? P K.fn pc = some (.part r x y))
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D φ r) (K.at pc R wd)
      (Eval.ofExcept (v.get [s]) (ρ, w)) := by
  obtain ⟨ws, hu, ⟨hk, hg, _⟩ | ⟨k, a, _, hk, _, ha, hg, _⟩⟩ := hv.part hs
  · rw [hg]; exact .inr ⟨R, wd, .part hi hu hn hk, e, hw⟩
  · rw [hg]; exact set_post (.part hi hu hn hk) ha e hb hw

/-! ## Assignments -/

/-- The positions on the way `p` into a value of the type `σ`, to a part of the type `τ`, are in the
registers from `r` on. -/
inductive Way (D : Known) (R : List Val) : Ty → List Step → Nat → Ty → Prop
  | nil (σ : Ty) (r : Nat) : Way D R σ [] r σ
  | cons {σ φ τ : Ty} {s : Step} {n : Int64} {p : List Step} {r : Nat} (hs : Elem D σ s n φ)
      (hr : look R r = .num n) (t : Way D R φ p (r + 1) τ) : Way D R σ (s :: p) r τ

theorem Way.same {p : List Step} (h : Way D R σ p r τ)
    (hs : ∀ y, r ≤ y → y < r + p.length → look R' y = look R y) : Way D R' σ p r τ := by
  induction h with
  | nil => exact .nil _ _
  | cons he hr _ ih =>
    refine .cons he ?_ (ih fun y hy hl => hs y (Nat.le_of_succ_le hy) ?_)
    · rw [hs _ (Nat.le_refl _) (by simp)]; exact hr
    · simp only [List.length_cons]; omega

/-- **A write at any depth**: what is on the way is taken out, written and put back. -/
theorem store_star : ∀ {p : List Step} {σ : Ty} {q r v t pc : Nat} {R : List Val} {u b : Value},
    Way D R σ p r τ → Rep D σ u (look R q) → Rep D τ b (look R v) → (q < r ∨ v < q) → q < t →
      r + p.length ≤ v → v < t → CodeAt P K.fn pc (store p.length q r v t) →
        match u.set p b with
        | .ok u' => ∃ R', Star P (K.at pc R wd)
            (K.at (pc + (store p.length q r v t).length) R' wd) ∧ Rep D σ u' (look R' q) ∧
              ∀ y < t, y ≠ q → y ≠ v → look R' y = look R y
        | .error (.panic k) => Panics P (K.at pc R wd) k wd
        | .error .stuck => True
  | [], σ, q, r, v, t, pc, R, u, b, hw, _, hb, _, _, _, _, hc => by
    cases hw
    refine ⟨_, .move hc.head, ?_, fun y _ hq hv => ?_⟩
    · rw [Builds.look_put_same]; exact hb
    · rw [Builds.look_put_ne _ _ hq, Builds.look_put_ne _ _ hv]
  | [s], σ, q, r, v, t, pc, R, u, b, hw, hu, hb, _, _, _, _, hc => by
    cases hw with
    | cons he hr hw =>
      cases hw
      obtain ⟨ws, hq, ⟨hk, _, hs⟩ | ⟨k, a, g, hk, _, _, _, hs, hg⟩⟩ := hu.part he
      · rw [hs]; exact .set hc.head hq hr hk
      · rw [hs]
        refine ⟨_, .set hc.head hq hr hk, ?_, fun y _ hy _ => Builds.look_put_ne _ _ hy⟩
        rw [Builds.look_put_same]; exact hg _ _ hb
  | s :: s' :: p, σ, q, r, v, t, pc, R, u, b, hw, hu, hb, hqr, hqt, hrv, hvt, hc => by
    cases hw with
    | cons he hr hw =>
      simp only [List.length_cons] at hrv
      have hlen : (store (s :: s' :: p).length q r v t).length =
          3 + (store (s' :: p).length t (r + 1) v (t + 1)).length + 2 := by
        simp only [List.length_cons, store, List.length_append, List.length_nil]
      rw [hlen, show ∀ L, pc + (3 + L + 2) = pc + 3 + L + 1 + 1 from fun L => by omega]
      have hc' : CodeAt P K.fn pc ([.part t q r, .num (t + 1) 0, .set q r (t + 1)] ++
        store (s' :: p).length t (r + 1) v (t + 1) ++ [.set q r t, .num t 0]) := hc
      have h₁ := hc'.left.left
      have h₂ := hc'.left.right
      have h₃ := hc'.right.cast
        (pc' := pc + 3 + (store (s' :: p).length t (r + 1) v (t + 1)).length) (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      obtain ⟨ws, hq, ⟨hk, _, hs⟩ | ⟨k, a, g, hk, hlt, ha, _, hs, hg⟩⟩ := hu.part he
      · rw [hs]; exact .part h₁.head hq hr hk
      -- The part is taken out, and a number is left in its place.
      let R₁ := put (put R t (ws.getD k default)) (t + 1) (.num 0)
      let R₃ := put R₁ q (.node (ws.set k (look R₁ (t + 1))))
      have hR₁ : ∀ y < t, look R₁ y = look R y := fun y hy =>
        (Builds.look_put_ne _ _ (by omega : y ≠ t + 1)).trans
          (Builds.look_put_ne _ _ (by omega : y ≠ t))
      have hR₃ : ∀ y < t, y ≠ q → look R₃ y = look R y := fun y hy hne =>
        (Builds.look_put_ne _ _ hne).trans (hR₁ y hy)
      have hstar : Star P (K.at pc R wd) (K.at (pc + 3) R₃ wd) :=
        ((Star.part h₁.head hq hr hk).trans (.num h₁.tail.head)).trans
          (.set h₁.tail.tail.head ((hR₁ q hqt).trans hq) ((hR₁ r (by omega)).trans hr) hk)
      have ht : look R₃ t = ws.getD k default :=
        ((Builds.look_put_ne _ _ (by omega : t ≠ q)).trans
          (Builds.look_put_ne _ _ (by omega : t ≠ t + 1))).trans (Builds.look_put_same ..)
      have ih := store_star (p := s' :: p) (q := t) (r := r + 1) (v := v) (t := t + 1) (R := R₃)
        (pc := pc + 3) (u := a) (b := b)
        (hw.same fun y hy hl => hR₃ y (by simp only [List.length_cons] at hl; omega)
          (by simp only [List.length_cons] at hl; omega))
        (by rw [ht]; exact ha) (by rw [hR₃ v hvt (by omega)]; exact hb) (.inr hvt)
        (Nat.lt_succ_self t) (by simp only [List.length_cons]; omega) (Nat.lt_succ_of_lt hvt) h₂
      rw [hs]
      cases hset : a.set (s' :: p) b with
      | error f =>
        rw [hset] at ih
        cases f with
        | stuck => trivial
        | panic k => exact Panics.from ih hstar
      | ok a' =>
        rw [hset] at ih
        obtain ⟨R₄, s₄, ha', hR₄⟩ := ih
        have hq₄ : look R₄ q = .node (ws.set k (look R₁ (t + 1))) := by
          rw [hR₄ q (by omega) (by omega) (by omega)]; exact Builds.look_put_same ..
        have hr₄ := ((hR₄ r (by omega) (by omega) (by omega)).trans
          (hR₃ r (by omega) (by omega))).trans hr
        have s₅ := Star.set (wd := wd) h₃.head hq₄ hr₄ (by rw [List.length_set]; exact hk)
        refine ⟨_, ((hstar.trans s₄).trans s₅).trans (.num h₃.tail.head), ?_,
          fun y hy hne hv => ?_⟩
        · rw [Builds.look_put_ne _ _ (by omega : q ≠ t), Builds.look_put_same, List.set_set]
          exact hg _ _ ha'
        · rw [Builds.look_put_ne _ _ (by omega : y ≠ t), Builds.look_put_ne _ _ hne,
            hR₄ y (by omega) (by omega) hv, hR₃ y hy hne]

/-- **An assignment** of a variable or of a part of one. -/
theorem assign_post {x : Name} {s : Slot} {p : List Step} {b : Value} (hw : Way D R s.type p r σ)
    (hv : Rep D σ b (look R (r + p.length))) (hx : Γ.lookup x = some s)
    (hc : CodeAt P K.fn pc (store p.length s.reg r (r + p.length) (r + p.length + 1) ++
      .num r 0 :: clears r p.length)) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (ho : w.out = text wd.out) :
    Post P D K F l Γ r (pc + (store p.length s.reg r (r + p.length) (r + p.length + 1) ++
        Instr.num r 0 :: clears r p.length).length) R (InReg D .unit r) (K.at pc R wd)
      ((Eval.update (fun s => Copy.memory.write s x p b) (ρ, w)).bind
        fun _ s => .done .unit s) := by
  obtain ⟨u, hu, hr⟩ := e.lookup hx
  have hq : s.reg < r := hb.lt _ (mem_of_lookup' hx)
  have hwr : Copy.memory.write (ρ, w) x p b = (·, w) <$> ((assocSet ρ x ·) <$> u.set p b) := by
    show (·, w) <$> Copy.write ρ x p b = _
    simp only [Copy.write, hu]
  have h := store_star (wd := wd) (P := P) (K := K) hw hr hv (.inl hq) (by omega)
    (Nat.le_refl _) (Nat.lt_succ_self _) hc.left
  simp only [Eval.update, hwr]
  cases hset : u.set p b with
  | error f =>
    rw [hset] at h
    cases f with
    | stuck => exact .inr trivial
    | panic k => exact .inr ⟨R, wd, h, e, ho⟩
  | ok u' =>
    rw [hset] at h
    obtain ⟨R₁, s₁, hu', hR₁⟩ := h
    obtain ⟨R₂, s₂, hR₂⟩ := Star.clears (P := P) (K := K) (wd := wd) p.length (r + 1)
      (R := put R₁ r (.num 0)) hc.right.tail
    have low : ∀ y < r, look R₂ y = look R₁ y := fun y hy => by
      rw [hR₂ y (Nat.lt_succ_of_lt hy), Builds.look_put_ne _ _ (Nat.ne_of_lt hy)]
    refine Post.ends ((s₁.trans (.num hc.right.head)).trans ?_) ?_
      (e.assign (R' := R₂) hb.nodup hx (fun q hm hne => ?_) ?_) (fun y hy hn => ?_) ho
    · rw [show pc + (store p.length s.reg r (r + p.length) (r + p.length + 1) ++
        Instr.num r 0 :: clears r p.length).length = pc +
          (store p.length s.reg r (r + p.length) (r + p.length + 1)).length + 1 + p.length by
        simp only [clears, List.length_append, List.length_cons, List.length_map,
          List.length_range']; omega]
      exact s₂
    · simp only [InReg, hR₂ r (Nat.lt_succ_self r), Builds.look_put_same]; exact .unit
    · have := hb.lt q hm
      rw [low _ this, hR₁ _ (by omega) hne (by omega)]
    · rw [low _ hq]; exact hu'
    · rw [low y hy, hR₁ y (by omega) (fun he => hn _ (mem_of_lookup' hx) he.symm) (by omega)]

end Translate

end Counts

end Stilt
