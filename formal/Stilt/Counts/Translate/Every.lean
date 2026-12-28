import Stilt.Counts.Translate.Values

/-!
# Every expression of the fragment

`sim`: whatever the fuel, the code of an expression does what the calculus's evaluator does. The
proof is by induction on the fuel, with a case for each form that `comp` translates.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {n : Nat} {F : Fn} {l : Option (Nat × Nat)} {K : Site}
  {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World} {τ : Ty}

/-! ## Reads of a variable where it is -/

/-- An expression that changes no variable leaves the state as it was. -/
theorem still_state : ∀ (n : Nat) {e : Expr} {s s' : Copy.State} {v : Value}, still e = true →
    eval D Copy.memory n e s = .done v s' → s' = s
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, e, s, s', v, he, h => by
    have read : ∀ x, Eval.inspect (fun s => Copy.memory.read s x []) s = .done v s' → s' = s := by
      intro x h
      simp only [Eval.inspect] at h
      cases hr : Copy.memory.read s x [] with
      | ok u => rw [hr] at h; cases h; rfl
      | error f => rw [hr] at h; cases f <;> cases h
    cases e with
    | var x => exact read x h
    | move x => exact read x h
    | int k => cases h; rfl
    | op o es =>
      simp only [still, Bool.and_eq_true] at he
      have list : ∀ {es : List Expr} {s s' : Copy.State} {vs : List Value}, stills es = true →
          Eval.list (eval D Copy.memory n) es s = .done vs s' → s' = s := by
        intro es
        induction es with
        | nil => intro s s' vs _ h; cases h; rfl
        | cons x es ih =>
          intro s s' vs he h
          simp only [stills, Bool.and_eq_true] at he
          obtain ⟨u, s₁, h₁, h⟩ := Outcome.bind_eq_done h
          obtain ⟨us, s₂, h₂, h⟩ := Outcome.bind_eq_done h
          cases h
          exact (ih he.2 h₂).trans (still_state n he.1 h₁)
      obtain ⟨vs, s₁, h₁, h₂⟩ := Outcome.bind_eq_done h
      have hs := list he.2 h₁
      subst hs
      obtain ⟨ρ, w⟩ := s₁
      have hne : ∀ k, o ≠ .world k := by rintro k rfl; simp [numeric] at he
      have h₃ : Eval.world Copy.memory (o.run vs) (ρ, w) = .done v s' := h₂
      cases hr : o.run vs w with
      | error f =>
        rw [show Eval.world Copy.memory (o.run vs) (ρ, w) = .fault f (ρ, w) from
          Eval.world_error hr] at h₃
        cases f <;> cases h₃
      | ok q =>
        obtain ⟨u, w'⟩ := q
        rw [world_ok hr] at h₃
        cases h₃
        rw [Op.run_of_ne hne] at hr
        obtain ⟨a, _, hq⟩ := map_ok_inv hr
        cases hq; rfl
    | _ => simp [still] at he

/-- A variable's value, with any fuel that is enough. -/
theorem direct_eval {e : Expr} {p : Nat} (hd : direct e τ Γ = some p) (he : Env D R ρ Γ) :
    ∃ x s v, Γ.lookup x = some s ∧ s.type = τ ∧ s.reg = p ∧ ρ.lookup x = some v ∧
      Rep D τ v (look R p) ∧ ∀ n w, eval D Copy.memory (n + 1) e (ρ, w) = .done v (ρ, w) := by
  obtain ⟨x, s, hx, hs, rfl, rfl⟩ := direct_inv hd
  obtain ⟨v, hv, hr⟩ := he.lookup hs
  have : ∀ w, Eval.inspect (fun s => Copy.memory.read s x []) (ρ, w) = .done v (ρ, w) := by
    intro w
    have : Copy.memory.read (ρ, w) x [] = .ok v := by
      show Copy.read ρ x [] = _
      simp only [Copy.read, hv, Value.get]
    simp only [Eval.inspect, this]; rfl
  refine ⟨x, s, v, hs, rfl, rfl, hv, hr, fun n w => ?_⟩
  rcases hx with rfl | rfl <;> exact this w

theorem var_post {e : Expr} (hc : (direct e τ Γ).map (fun p => [Instr.copy r p]) = some code)
    (ha : CodeAt P K.fn pc code) (he : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) e (ρ, w)) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨_, _, v, _, _, _, _, hr, hev⟩ := direct_eval hp he
  rw [hev]
  exact set_post (.copy ha.head) hr he hb hw

/-- `xs.len()`, read where `xs` is. -/
theorem len_at_post {o : Op} {es : List Expr} {p : Nat} (hp : lenAt D o es Γ = some p)
    (ha : CodeAt P K.fn pc [.len r p]) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D .i64 r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.op o es) (ρ, w)) := by
  unfold lenAt at hp
  split at hp
  · rename_i x
    split at hp
    · obtain ⟨_, _, v, _, _, _, _, hr, hev⟩ := direct_eval hp e
      cases n with
      | zero => trivial
      | succ m =>
        show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory (m + 1) x (ρ, w)).bind fun v s =>
          Outcome.done [v] s).bind fun vs s => Eval.world Copy.memory ((Op.list .len).run vs) s)
        rw [hev]
        exact len_post hr ha.head e hb hw
    · cases hp
  · cases hp

/-- `xs[i]`, read where `xs` is. -/
theorem read_at_post (h : Sim P D n) {x i : Expr} {b : List Instr} {p : Nat}
    (hp : readAt x i τ Γ = some p) (h₁ : comp D F i .i64 Γ r l pc = some b)
    (ha : CodeAt P K.fn pc (b ++ [.part r p r])) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + (b ++ [Instr.part r p r]).length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.index x i) (ρ, w)) := by
  simp only [readAt, ensure_some] at hp
  obtain ⟨hi, hp⟩ := hp
  obtain ⟨y, s, v, hy, ht, rfl, hv, _, hev⟩ := direct_eval (D := D) hp e
  cases n with
  | zero => trivial
  | succ m =>
    rw [List.length_append, ← Nat.add_assoc]
    show Post P D K F l Γ r _ R _ _ ((eval D Copy.memory (m + 1) x (ρ, w)).bind fun v s =>
      ((eval D Copy.memory (m + 1) i s).bind Eval.asInt).bind
        fun k s => Eval.ofExcept (v.get [.index k]) s)
    rw [hev]
    refine Post.assoc ?_
    refine (h K F l i .i64 Γ r pc b ρ w R wd h₁ ha.left e hb hw).bind_eq ?_
    intro u ρ₁ w₁ R₁ wd₁ hm hu e₁ hw₁
    -- The index has changed no variable, so the register holds what was read before it.
    have hs := still_state (m + 1) hi hm
    cases hs
    obtain ⟨v', hv', hr⟩ := e₁.lookup hy
    rw [hv] at hv'
    cases hv'
    rw [ht] at hr
    exact Post.int hu fun k hk => part_post hr (.index k) hk ha.right.head e₁ hb hw₁

/-! ## Bindings and assignments -/

/-- A binding, whose variable has the register `r` while its body runs. -/
theorem bind_post (h : Sim P D n) {x : Name} {σ : Ty} {i b : Expr} {a c : List Instr}
    (h₁ : comp D F i σ Γ r l pc = some a)
    (h₂ : comp D F b τ ((x, ⟨r, σ⟩) :: Γ) (r + 1) l (pc + a.length) = some c)
    (ha : CodeAt P K.fn pc (a ++ c ++ [.move r (r + 1)])) (e : Env D R ρ Γ)
    (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + (a ++ c ++ [Instr.move r (r + 1)]).length) R (InReg D τ r)
      (K.at pc R wd) ((eval D Copy.memory n i (ρ, w)).bind fun v =>
        Eval.withInit Copy.memory x i v (eval D Copy.memory n b)) := by
  rw [show pc + (a ++ c ++ [Instr.move r (r + 1)]).length = pc + a.length + c.length + 1 by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  refine (h K F l i σ Γ r pc a ρ w R wd h₁ ha.left.left e hb hw).bind (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  show Post P D K F l Γ r _ R₁ _ _
    ((eval D Copy.memory n b (Copy.memory.bindInit (ρ₁, w₁) x i v)).unbind Copy.memory)
  rw [bindInit_copy]
  refine Post.finish ((h K F l b τ _ (r + 1) _ c _ w₁ R₁ wd₁ h₂ ha.left.right
    (.cons (.inr hv) e₁) (hb.bind x σ) hw₁).pop (Nat.le_refl r) (Nat.le_succ r)) ?_
  intro u ρ₂ w₂ R₂ wd₂ hu e₂ _
  have keep : ∀ y < r, look (put (put R₂ (r + 1) default) r (look R₂ (r + 1))) y = look R₂ y :=
    fun y hy => (Builds.look_put_ne _ _ (by omega : y ≠ r)).trans
      (Builds.look_put_ne _ _ (by omega : y ≠ r + 1))
  refine ⟨_, .move (ha.right.cast (by simp only [List.length_append, Nat.add_assoc])).head, ?_,
    e₂.same fun q hq _ => keep _ (hb.lt q hq), fun y hy _ => keep y hy⟩
  simp only [InReg, Builds.look_put_same]
  exact hu

theorem Below.more {outs : List Nat} (h : Below outs Γ r) : ∀ k, Below outs Γ (r + k)
  | 0 => h
  | k + 1 => (h.more k).next

/-- **An assignment** of a variable or of a part of one, however deep: the positions, the value,
then the store (values.assignment-order). -/
theorem assign_case (h : Sim P D n) {x : Name} {path : List Projection} {v : Expr}
    (hc : comp D F (.assign ⟨x, path⟩ v) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.assign ⟨x, path⟩ v) (ρ, w)) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Prod.exists,
    Option.some.injEq] at hc
  obtain ⟨s, hs, a, σ, h₁, b, h₂, rfl, rfl⟩ := hc
  have ha' : CodeAt P K.fn pc (a ++ b ++
      (store path.length s.reg r (r + path.length) (r + path.length + 1) ++
        .num r 0 :: clears r path.length)) := by rw [← List.append_assoc]; exact ha
  rw [show pc + (a ++ b ++ store path.length s.reg r (r + path.length) (r + path.length + 1) ++
      Instr.num r 0 :: clears r path.length).length = pc + a.length + b.length +
      (store path.length s.reg r (r + path.length) (r + path.length + 1) ++
        Instr.num r 0 :: clears r path.length).length by
    simp only [List.length_append]; omega]
  show Post P D K F l Γ r _ R _ _ ((Eval.path (eval D Copy.memory n) path (ρ, w)).bind
    fun p s => (eval D Copy.memory n v s).bind
      fun u s => (Eval.update (fun s => Copy.memory.write s x p u) s).bind
        fun _ s => .done Value.unit s)
  refine (path_post h path h₁ ha'.left.left e hb hw).bind (Nat.le_refl r) ?_
  intro p ρ₁ w₁ R₁ wd₁ hp e₁ _ hw₁
  obtain ⟨hl, hp⟩ := hp
  refine (h K F l v σ Γ (r + path.length) _ b ρ₁ w₁ R₁ wd₁ h₂ ha'.left.right e₁ (hb.more _)
    hw₁).low (Nat.le_add_right ..) ?_
  intro u ρ₂ w₂ R₂ wd₂ hu e₂ k₂ hw₂
  have hc' := ha'.right.cast (pc' := pc + a.length + b.length) (by
    simp only [List.length_append]; omega)
  rw [← hl] at hu hc' ⊢
  refine assign_post (hp.same fun y h₃ h₄ => ?_) hu hs hc' e₂ hb hw₂
  exact k₂ y (hl ▸ h₄) fun q hq => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hb.lt q hq) h₃)

/-! ## Control -/

theorem if_post (h : Sim P D n) {c a b : Expr} {cc ca cb : List Instr}
    (h₁ : comp D F c .bool Γ r l pc = some cc)
    (h₂ : comp D F b τ Γ r l (pc + cc.length + 1) = some cb)
    (h₃ : comp D F a τ Γ r l (pc + cc.length + 1 + cb.length + 1) = some ca)
    (ha : CodeAt P K.fn pc (cc ++ [.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca)) (e : Env D R ρ Γ)
    (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + cc.length + 1 + cb.length + 1 + ca.length) R (InReg D τ r)
      (K.at pc R wd)
      ((eval D Copy.memory n c (ρ, w)).bind fun v s => (Eval.asBool v s).bind fun v s =>
        (if v then eval D Copy.memory n a else eval D Copy.memory n b) s) := by
  have hbr := ha.left.left.left.right.head
  have hcb := ha.left.left.right.cast (pc' := pc + cc.length + 1) (by simp; omega)
  have hj := (ha.left.right.cast (pc' := pc + cc.length + 1 + cb.length) (by simp; omega)).head
  have hca := ha.right.cast (pc' := pc + cc.length + 1 + cb.length + 1) (by simp; omega)
  refine (h K F l c .bool Γ r pc cc ρ w R wd h₁ ha.left.left.left.left e hb hw).bind
    (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  refine Post.bool hv fun t ht => ?_
  have hs := Star.branch (wd := wd₁) hbr ht
  cases t with
  | true =>
    exact (h K F l a τ Γ r _ ca ρ₁ w₁ R₁ wd₁ h₃ hca e₁ hb hw₁).from hs .refl (Nat.le_refl _)
  | false =>
    exact ((h K F l b τ Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ hcb e₁ hb hw₁).jump hj).from hs .refl
      (Nat.le_refl _)

/-- A `while`, whose turns go back to its first instruction. -/
theorem while_case (h : Sim P D n) {c b : Expr}
    (hc : comp D F (.while c b) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.while c b) (ρ, w)) := by
  have again := fun ρ w R wd => h K F l (.while c b) τ Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨cc, h₁, cb, h₂, rfl, rfl⟩ := hc
  generalize hen : pc + 2 + cc.length + 2 + cb.length + 1 = en at ha again ⊢
  have hlen : pc + ([Instr.jump (pc + 2), Instr.jump en] ++ cc ++
      [Instr.branch r (pc + 2 + cc.length + 2), Instr.jump en] ++ cb ++ [Instr.jump pc] ++
      [Instr.num r 0]).length =
      en + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen] at again ⊢
  have h0 := ha.left.left.left.left.left
  have hcc := ha.left.left.left.left.right.cast (pc' := pc + 2) (by simp)
  have hbr := ha.left.left.left.right.cast (pc' := pc + 2 + cc.length) (by simp; omega)
  have hcb := ha.left.left.right.cast (pc' := pc + 2 + cc.length + 2) (by simp; omega)
  have hj := (ha.left.right.cast (pc' := pc + 2 + cc.length + 2 + cb.length) (by simp; omega)).head
  have hnum := (ha.right.cast (pc' := en) (by simp; omega)).head
  have hend : ∀ {R₁ wd₁}, Star P (K.at en R₁ wd₁) (K.at (en + 1) (put R₁ r (.num 0)) wd₁) :=
    .num hnum
  show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory n c (ρ, w)).bind Eval.asBool).bind
    fun t s => (if t then (do
      if ← Eval.turn (eval D Copy.memory n b) then eval D Copy.memory n (.while c b)
      else pure .unit) else pure .unit : Eval Copy.State Value) s)
  refine Post.assoc ?_
  refine Post.from (r' := r) ?_ (.jump h0.head) .refl (Nat.le_refl _)
  refine (h K F l c .bool Γ r _ cc ρ w R wd h₁ hcc e hb hw).bind (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  refine Post.bool hv fun t ht => ?_
  have hs := Star.branch (wd := wd₁) hbr.head ht
  cases t with
  | false =>
    refine Post.ends (hs.trans ((Star.jump hbr.tail.head).trans hend)) ?_
      (e₁.put hb (Nat.le_refl _) _) (.put (Nat.le_refl _) _) hw₁
    simp only [InReg, Builds.look_put_same]; exact .unit
  | true =>
    refine Post.from (r' := r) ?_ hs .refl (Nat.le_refl _)
    exact turn_post (h K F (some (pc + 1, pc)) b _ Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ hcb e₁ hb hw₁) hj
      ((Star.jump h0.tail.head).trans hend) hb
      fun ρ' w' R' wd' e' hw' => again ρ' w' R' wd' e' hb hw'

/-- A `loop`. -/
theorem loop_case (h : Sim P D n) {b : Expr} (hc : comp D F (.loop b) τ Γ r l pc = some code)
    (ha : CodeAt P K.fn pc code) (e : Env D R ρ Γ) (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.loop b) (ρ, w)) := by
  have again := fun ρ w R wd => h K F l (.loop b) τ Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨cb, h₂, rfl, rfl⟩ := hc
  generalize hen : pc + 2 + cb.length + 1 = en at ha again ⊢
  have hlen : pc + ([Instr.jump (pc + 2), Instr.jump en] ++ cb ++ [Instr.jump pc] ++
      [Instr.num r 0]).length = en + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen] at again ⊢
  have h0 := ha.left.left.left
  have hcb := ha.left.left.right.cast (pc' := pc + 2) (by simp)
  have hj := (ha.left.right.cast (pc' := pc + 2 + cb.length) (by simp; omega)).head
  have hnum := (ha.right.cast (pc' := en) (by simp; omega)).head
  refine Post.from (r' := r) ?_ (.jump h0.head) .refl (Nat.le_refl _)
  exact turn_post (h K F (some (pc + 1, pc)) b _ Γ r _ cb ρ w R wd h₂ hcb e hb hw) hj
    ((Star.jump h0.tail.head).trans (.num hnum)) hb
    fun ρ' w' R' wd' e' hw' => again ρ' w' R' wd' e' hb hw'

/-- A call of a function by its name. -/
theorem call_case (h : Sim P D n) (ht : Table P D) {f : Expr} {as : List Arg} {σ : Ty}
    (hc : comp D F (.call f as σ) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.call f as σ) (ρ, w)) := by
  cases f with
  | fnRef f tys rows =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
      Option.some.injEq] at hc
    obtain ⟨g, d, hg, a, xs, ios, h₁, ⟨rfl, hn⟩, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    cases n with
    | zero => trivial
    | succ m =>
      show Post P D K F l Γ r _ R _ _ ((Eval.args (eval D Copy.memory (m + 1)) as (ρ, w)).bind
        fun ps s => Eval.callAs D Copy.memory (eval D Copy.memory (m + 1)) false
          (.function f tys rows) ps s)
      refine (args_post h as h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
      intro ps ρ₁ w₁ R₁ wd₁ hp e₁ _ hw₁
      exact call_post h ht hg ha.right.head hp hn e₁ hb hw₁
  | _ => simp only [comp, reduceCtorEq] at hc

/-- **The code of an expression does what the expression does.** -/
theorem sim_succ (h : Sim P D n) (ht : Table P D) : Sim P D (n + 1) := by
  intro K F l e τ Γ r pc code ρ w R wd hc ha he hb hw
  cases e with
  | var x => simp only [comp] at hc; exact var_post hc ha he hb hw
  | move x => simp only [comp] at hc; exact var_post hc ha he hb hw
  | int k =>
    simp only [comp, ensure_some, Option.some.injEq] at hc
    obtain ⟨⟨rfl, hk⟩, rfl⟩ := hc
    have := Rep.int (D := D) (.ofInt k)
    rw [ofInt_toInt hk] at this
    exact set_post (.num ha.head) this he hb hw
  | bool b =>
    simp only [comp, ensure_some, Option.some.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact set_post (.num ha.head) (.bool b) he hb hw
  | unit =>
    simp only [comp, ensure_some, Option.some.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact set_post (.num ha.head) .unit he hb hw
  | record N args es => exact record_post h hc ha he hb hw
  | variant T args C es => exact variant_post h hc ha he hb hw
  | list σ es => exact list_lit_post h hc ha he hb hw
  | op o es =>
    simp only [comp] at hc
    split at hc
    · rename_i p hp
      simp only [ensure_some, Option.some.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact len_at_post hp ha he hb hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists] at hc
    obtain ⟨τs, i, h₂, c, h₁, rfl⟩ := hc
    rw [comps_length h₁] at ha ⊢
    rw [List.length_append, ← Nat.add_assoc]
    refine (list_post h es h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro vs ρ₁ w₁ R₁ wd₁ hvs e₁ _ hw₁
    exact op_post h₂ ha.right hvs e₁ hb hw₁
  | field x f =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, ensure_some,
      Prod.exists] at hc
    obtain ⟨k, φ, hk, a, h₁, rfl, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (h K F l x _ Γ r pc a ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine Post.from (r' := r) (R' := put R₁ (r + 1) (.num (.ofNat k))) ?_ (.num ha.right.head)
      (.put (Nat.le_succ r) _) (Nat.le_refl _)
    refine part_post ?_ (.field hk) (Builds.look_put_same ..) ha.right.tail.head
      (e₁.put hb (Nat.le_succ r) _) hb hw₁
    rw [Builds.look_put_ne _ _ (by omega : r ≠ r + 1)]; exact hv
  | index x i =>
    simp only [comp] at hc
    split at hc
    · rename_i p hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨b, h₁, rfl⟩ := hc
      exact read_at_post h hp h₁ ha he hb hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, b, h₂, rfl⟩ := hc
    rw [show pc + (a ++ b ++ [Instr.part r r (r + 1)]).length = pc + a.length + b.length + 1 by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega]
    refine (h K F l x _ Γ r pc a ρ w R wd h₁ ha.left.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    show Post P D K F l Γ r _ R₁ _ _ (((eval D Copy.memory n i (ρ₁, w₁)).bind
      Eval.asInt).bind fun k s => Eval.ofExcept (v.get [.index k]) s)
    refine Post.assoc ?_
    refine (h K F l i .i64 Γ (r + 1) _ b ρ₁ w₁ R₁ wd₁ h₂ ha.left.right e₁ hb.next hw₁).low
      (Nat.le_succ r) ?_
    intro u ρ₂ w₂ R₂ wd₂ hu e₂ k₂ hw₂
    refine Post.int hu fun m hm => ?_
    have hkept := k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)
    exact part_post (by rw [hkept]; exact hv) (.index m) hm (ha.right.cast (by
      simp only [List.length_append, Nat.add_assoc])).head e₂ hb hw₂
  | letIn x σ i b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, c, h₂, rfl⟩ := hc
    exact bind_post h h₁ h₂ ha he hb hw
  | varIn x σ i b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, c, h₂, rfl⟩ := hc
    exact bind_post h h₁ h₂ ha he hb hw
  | assign t v =>
    obtain ⟨x, path⟩ := t
    exact assign_case h hc ha he hb hw
  | seq a b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨ca, h₁, cb, h₂, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (h K F l a _ Γ r pc ca ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ _ e₁ _ hw₁
    exact h K F l b τ Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ ha.right e₁ hb hw₁
  | «if» c σ a b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨cc, h₁, cb, h₂, ca, h₃, rfl⟩ := hc
    have hp := if_post h h₁ h₂ h₃ ha he hb hw
    rw [show pc + cc.length + 1 + cb.length + 1 + ca.length = pc + (cc ++
      [Instr.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [Instr.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca).length by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega] at hp
    show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory n c (ρ, w)).bind Eval.asBool).bind
      fun v s => (if v then eval D Copy.memory n a else eval D Copy.memory n b) s)
    exact Post.assoc hp
  | «match» x σ arms =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, b, h₂, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (h K F l x _ Γ r pc a ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    exact arms_post h arms h₂ ha.right hv e₁ hb hw₁
  | «while» c b => exact while_case h hc ha he hb hw
  | «loop» b => exact loop_case h hc ha he hb hw
  | «break» =>
    simp only [comp] at hc
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact ⟨q, R, wd, hq, .jump ha.head, he, .refl, hw⟩
  | «continue» =>
    simp only [comp] at hc
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact ⟨q, R, wd, hq, .jump ha.head, he, .refl, hw⟩
  | «return» x =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, rfl⟩ := hc
    refine (h K F l x _ Γ r pc a ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    exact ⟨_, r, R₁, wd₁, .refl _, ha.right.head, fun hm => Nat.lt_irrefl _ (hb.outs r hm), hv, e₁,
      hw₁⟩
  | «try» x => simp only [comp] at hc; exact h K F l x τ Γ r pc code ρ w R wd hc ha he hb hw
  | form f x => simp only [comp] at hc; exact h K F l x τ Γ r pc code ρ w R wd hc ha he hb hw
  | call f as σ => exact call_case h ht hc ha he hb hw
  | _ => simp only [comp, reduceCtorEq] at hc

/-- Whatever the fuel. -/
theorem sim (ht : Table P D) : ∀ n, Sim P D n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | n + 1 => sim_succ (sim ht n) ht

end Translate

end Counts

end Stilt
