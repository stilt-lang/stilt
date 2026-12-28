import Stilt.Counts.Translate.Sim
import Stilt.Windows.View

/-!
# Every expression of the fragment

`sim`: whatever the fuel, the code of an expression does what the calculus's evaluator does. The
proof is by induction on the fuel, with a case for each form that `comp` translates.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {n : Nat} {outs : List Nat} {l : Option (Nat × Nat)} {K : Site}
  {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World}

/-- One instruction that sets the register. -/
theorem set_post {v : Value} {u : Val} (s : Star P (K.at pc R wd) (K.at (pc + 1) (put R r u) wd))
    (hv : Rep v u) (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (InReg r) (K.at pc R wd) (.done v (ρ, w)) :=
  .ends s (by simp only [InReg, Builds.look_put_same]; exact hv) (e.put hb (Nat.le_refl _) _)
    (.put (Nat.le_refl _) _) hw

theorem Post.assoc {α β γ : Type} {fin : Nat} {V : γ → List Val → Prop} {S : State (List Val) Val}
    {m : Outcome Copy.State α} {f : α → Copy.State → Outcome Copy.State β}
    {g : β → Copy.State → Outcome Copy.State γ}
    (h : Post P K outs l Γ r fin R V S (m.bind fun a s => (f a s).bind g)) :
    Post P K outs l Γ r fin R V S ((m.bind f).bind g) := by rw [Outcome.bind_bind]; exact h

theorem var_post {x : Name} (hc : (Γ.lookup x).map (fun p => [Instr.copy r p]) = some code)
    (ha : CodeAt P K.fn pc code) (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + code.length) R (InReg r) (K.at pc R wd)
      (Eval.inspect (fun s => Copy.memory.read s x []) (ρ, w)) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨v, hv, hr⟩ := e.lookup hp
  have : Copy.memory.read (ρ, w) x [] = .ok v := by
    show Copy.read ρ x [] = _
    simp only [Copy.read, hv, Value.get]
  simp only [Eval.inspect, this]
  exact set_post (.copy ha.head) hr e hb hw

theorem list_lit_post (h : Sim P D n) {es : List Expr} {c i : List Instr}
    (h₁ : comps D outs es Γ r l pc = some c) (h₂ : OpCode.instrs r es.length .node = some i)
    (ha : CodeAt P K.fn pc (c ++ i)) (e : Env R ρ Γ) (hb : Below outs Γ r)
    (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + (c ++ i).length) R (InReg r) (K.at pc R wd)
      ((Eval.list (eval D Copy.memory n) es (ρ, w)).bind fun vs s => .done (.list vs) s) := by
  rw [List.length_append, ← Nat.add_assoc]
  refine (list_post h es h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
  intro vs ρ₁ w₁ R₁ wd₁ hvs e₁ _ hw₁
  rw [← hvs.1] at h₂
  -- A list's node is a tuple's, which `op_post` makes.
  have ht := op_post (K := K) (l := l) (o := .tuple) (w := w₁) rfl h₂ ha.right hvs.2 e₁ hb hw₁
  rw [world_done (v := .tuple vs) (w' := w₁) rfl] at ht
  obtain ⟨R₂, wd₂, s, hv, e₂, k, hw₂⟩ := ht
  refine ⟨R₂, wd₂, s, ?_, e₂, k, hw₂⟩
  simp only [InReg, Value.tuple] at hv ⊢
  generalize look R₂ r = u at hv
  generalize hp : positions vs = fs at hv
  cases hv with
  | @tuple vs' ws hl hs =>
    have : vs = vs' := by
      have := congrArg (List.map Prod.snd) hp
      simpa only [positions, map_snd_positionsFrom] using this
    subst this
    exact .list hl hs

theorem if_post (h : Sim P D n) {c a b : Expr} {cc ca cb : List Instr}
    (h₁ : comp D outs c Γ r l pc = some cc)
    (h₂ : comp D outs b Γ r l (pc + cc.length + 1) = some cb)
    (h₃ : comp D outs a Γ r l (pc + cc.length + 1 + cb.length + 1) = some ca)
    (ha : CodeAt P K.fn pc (cc ++ [.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca)) (e : Env R ρ Γ)
    (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + cc.length + 1 + cb.length + 1 + ca.length) R (InReg r)
      (K.at pc R wd)
      ((eval D Copy.memory n c (ρ, w)).bind fun v s => (Eval.asBool v s).bind fun v s =>
        (if v then eval D Copy.memory n a else eval D Copy.memory n b) s) := by
  have hbr := ha.left.left.left.right.head
  have hcb := ha.left.left.right.cast (pc' := pc + cc.length + 1) (by simp; omega)
  have hj := (ha.left.right.cast (pc' := pc + cc.length + 1 + cb.length) (by simp; omega)).head
  have hca := ha.right.cast (pc' := pc + cc.length + 1 + cb.length + 1) (by simp; omega)
  refine (h K outs l c Γ r pc cc ρ w R wd h₁ ha.left.left.left.left e hb hw).bind (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  refine Post.bool hv fun t ht => ?_
  have hs := Star.branch (wd := wd₁) hbr ht
  cases t with
  | true =>
    exact (h K outs l a Γ r _ ca ρ₁ w₁ R₁ wd₁ h₃ hca e₁ hb hw₁).from hs .refl (Nat.le_refl _)
  | false =>
    exact ((h K outs l b Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ hcb e₁ hb hw₁).jump hj).from hs .refl
      (Nat.le_refl _)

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
        rw [world_done hr] at h₃
        cases h₃
        rw [Op.run_of_ne hne] at hr
        obtain ⟨a, _, hq⟩ := map_ok_inv hr
        cases hq; rfl
    | _ => simp [still] at he

/-- A variable's value, with any fuel that is enough. -/
theorem direct_eval {e : Expr} {p : Nat} (hd : direct e Γ = some p) (he : Env R ρ Γ) :
    ∃ x v, Γ.lookup x = some p ∧ ρ.lookup x = some v ∧ Rep v (look R p) ∧
      ∀ n w, eval D Copy.memory (n + 1) e (ρ, w) = .done v (ρ, w) := by
  have key : ∀ x, Γ.lookup x = some p → ∃ v, ρ.lookup x = some v ∧ Rep v (look R p) ∧
      ∀ w, Eval.inspect (fun s => Copy.memory.read s x []) (ρ, w) = .done v (ρ, w) := by
    intro x hx
    obtain ⟨v, hv, hr⟩ := he.lookup hx
    refine ⟨v, hv, hr, fun w => ?_⟩
    have : Copy.memory.read (ρ, w) x [] = .ok v := by
      show Copy.read ρ x [] = _
      simp only [Copy.read, hv, Value.get]
    simp only [Eval.inspect, this]; rfl
  cases e with
  | var x => obtain ⟨v, h₁, h₂, h₃⟩ := key x hd; exact ⟨x, v, hd, h₁, h₂, fun _ => h₃⟩
  | move x => obtain ⟨v, h₁, h₂, h₃⟩ := key x hd; exact ⟨x, v, hd, h₁, h₂, fun _ => h₃⟩
  | _ => cases hd

/-- `xs.len()`, read where `xs` is. -/
theorem len_at_post {o : Op} {es : List Expr} {p : Nat} (hp : lenAt o es Γ = some p)
    (ha : CodeAt P K.fn pc [.len r p]) (e : Env R ρ Γ) (hb : Below outs Γ r)
    (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 1) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.op o es) (ρ, w)) := by
  unfold lenAt at hp
  split at hp
  · rename_i x
    obtain ⟨_, v, _, _, hr, hev⟩ := direct_eval (D := D) hp e
    cases n with
    | zero => trivial
    | succ m =>
      show Post P K outs l Γ r _ R _ _ (((eval D Copy.memory (m + 1) x (ρ, w)).bind fun v s =>
        Outcome.done [v] s).bind fun vs s => Eval.world Copy.memory ((Op.list .len).run vs) s)
      rw [hev]
      exact len_post hr ha.head e hb hw
  · cases hp

/-- `xs[i]`, read where `xs` is. -/
theorem read_at_post (h : Sim P D n) {x i : Expr} {b : List Instr} {p : Nat}
    (hp : readAt x i Γ = some p) (h₁ : comp D outs i Γ r l pc = some b)
    (ha : CodeAt P K.fn pc (b ++ [.part r p r])) (e : Env R ρ Γ) (hb : Below outs Γ r)
    (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + (b ++ [Instr.part r p r]).length) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.index x i) (ρ, w)) := by
  unfold readAt at hp
  split at hp
  · rename_i hi
    obtain ⟨y, v, hy, hv, _, hev⟩ := direct_eval (D := D) hp e
    cases n with
    | zero => trivial
    | succ m =>
      rw [List.length_append, ← Nat.add_assoc]
      show Post P K outs l Γ r _ R _ _ ((eval D Copy.memory (m + 1) x (ρ, w)).bind fun v s =>
        ((eval D Copy.memory (m + 1) i s).bind Eval.asInt).bind
          fun k s => Eval.ofExcept (v.get [.index k]) s)
      rw [hev]
      refine Post.assoc ?_
      refine (h K outs l i Γ r pc b ρ w R wd h₁ ha.left e hb hw).bind_eq ?_
      intro u ρ₁ w₁ R₁ wd₁ hm hu e₁ hw₁
      -- The index has changed no variable, so the register holds what was read before it.
      have hs := still_state (m + 1) hi hm
      cases hs
      obtain ⟨v', hv', hr⟩ := e₁.lookup hy
      rw [hv] at hv'
      cases hv'
      exact Post.int hu fun k hk => index_post hr hk ha.right.head e₁ hb hw₁
  · cases hp

/-- An assignment of a variable, or of an element of one. -/
theorem assign_case (h : Sim P D n) {x : Name} {path : List Projection} {v : Expr}
    (hc : comp D outs (.assign ⟨x, path⟩ v) Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + code.length) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.assign ⟨x, path⟩ v) (ρ, w)) := by
  rcases path with _ | ⟨_ | i, _ | ⟨q, path⟩⟩
  · simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨p, hp, a, h₁, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (h K outs l v Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
    intro u ρ₁ w₁ R₁ wd₁ hu e₁ _ hw₁
    exact assign_post hu hp ha.right.head e₁ hb hw₁
  · simp only [comp, reduceCtorEq] at hc
  · simp only [comp, reduceCtorEq] at hc
  · simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨p, hp, a, h₁, b, h₂, rfl⟩ := hc
    rw [show pc + (a ++ b ++ [Instr.set p r (r + 1), .num r 0, .num (r + 1) 0]).length =
      pc + a.length + b.length + 3 by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega]
    show Post P K outs l Γ r _ R _ _ ((((eval D Copy.memory n i (ρ, w)).bind Eval.asInt).bind
      fun k s => Outcome.done [Step.index k] s).bind fun p s => (eval D Copy.memory n v s).bind
        fun u s => (Eval.update (fun s => Copy.memory.write s x p u) s).bind
          fun _ s => .done Value.unit s)
    refine Post.assoc (Post.assoc ?_)
    refine (h K outs l i Γ r pc a ρ w R wd h₁ ha.left.left e hb hw).bind (Nat.le_refl r) ?_
    intro u ρ₁ w₁ R₁ wd₁ hu e₁ _ hw₁
    refine Post.int hu fun m hm => ?_
    refine (h K outs l v Γ (r + 1) _ b ρ₁ w₁ R₁ wd₁ h₂ ha.left.right e₁ hb.next hw₁).low
      (Nat.le_succ r) ?_
    intro u' ρ₂ w₂ R₂ wd₂ hu' e₂ k₂ hw₂
    have hkept := k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)
    exact assign_elem_post (hkept.trans hm) hu' hp (ha.right.cast (by
      simp only [List.length_append, Nat.add_assoc])) e₂ hb hw₂
  · simp only [comp, reduceCtorEq] at hc

/-- A `while`, whose turns go back to its first instruction. -/
theorem while_case (h : Sim P D n) {c b : Expr}
    (hc : comp D outs (.while c b) Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + code.length) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.while c b) (ρ, w)) := by
  have again := fun ρ w R wd => h K outs l (.while c b) Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨cc, h₁, cb, h₂, rfl⟩ := hc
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
  show Post P K outs l Γ r _ R _ _ (((eval D Copy.memory n c (ρ, w)).bind Eval.asBool).bind
    fun t s => (if t then (do
      if ← Eval.turn (eval D Copy.memory n b) then eval D Copy.memory n (.while c b)
      else pure .unit) else pure .unit : Eval Copy.State Value) s)
  refine Post.assoc ?_
  refine Post.from (r' := r) ?_ (.jump h0.head) .refl (Nat.le_refl _)
  refine (h K outs l c Γ r _ cc ρ w R wd h₁ hcc e hb hw).bind (Nat.le_refl r) ?_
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
    exact turn_post (h K outs (some (pc + 1, pc)) b Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ hcb e₁ hb hw₁) hj
      ((Star.jump h0.tail.head).trans hend) hb
      fun ρ' w' R' wd' e' hw' => again ρ' w' R' wd' e' hb hw'

/-- A `loop`. -/
theorem loop_case (h : Sim P D n) {b : Expr} (hc : comp D outs (.loop b) Γ r l pc = some code)
    (ha : CodeAt P K.fn pc code) (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + code.length) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.loop b) (ρ, w)) := by
  have again := fun ρ w R wd => h K outs l (.loop b) Γ r pc code ρ w R wd hc ha
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨cb, h₂, rfl⟩ := hc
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
  exact turn_post (h K outs (some (pc + 1, pc)) b Γ r _ cb ρ w R wd h₂ hcb e hb hw) hj
    ((Star.jump h0.tail.head).trans (.num hnum)) hb
    fun ρ' w' R' wd' e' hw' => again ρ' w' R' wd' e' hb hw'

/-- A call of a function by its name. -/
theorem call_case (h : Sim P D n) (ht : Table P D) {f : Expr} {as : List Arg} {τ : Ty}
    (hc : comp D outs (.call f as τ) Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env R ρ Γ) (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + code.length) R (InReg r) (K.at pc R wd)
      (eval D Copy.memory (n + 1) (.call f as τ) (ρ, w)) := by
  cases f with
  | fnRef f tys rows =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at hc
    obtain ⟨g, hg, a, xs, ios, h₁, hc⟩ := hc
    split at hc
    case isFalse => cases hc
    rename_i hn
    cases hc
    rw [List.length_append, ← Nat.add_assoc]
    cases n with
    | zero => trivial
    | succ m =>
      show Post P K outs l Γ r _ R _ _ ((Eval.args (eval D Copy.memory (m + 1)) as (ρ, w)).bind
        fun ps s => Eval.callAs D Copy.memory (eval D Copy.memory (m + 1)) false
          (.function f tys rows) ps s)
      refine (args_post h as h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
      intro ps ρ₁ w₁ R₁ wd₁ hp e₁ _ hw₁
      exact call_post h ht hg ha.right.head hp hn e₁ hb hw₁
  | _ => simp only [comp, reduceCtorEq] at hc

/-- **The code of an expression does what the expression does.** -/
theorem sim_succ (h : Sim P D n) (ht : Table P D) : Sim P D (n + 1) := by
  intro K outs l e Γ r pc code ρ w R wd hc ha he hb hw
  cases e with
  | var x => simp only [comp] at hc; exact var_post hc ha he hb hw
  | move x => simp only [comp] at hc; exact var_post hc ha he hb hw
  | int k =>
    simp only [comp] at hc
    split at hc
    · rename_i hk
      cases hc
      have := Rep.int (.ofInt k)
      rw [ofInt_toInt hk] at this
      exact set_post (.num ha.head) this he hb hw
    · cases hc
  | bool b => simp only [comp] at hc; cases hc; exact set_post (.num ha.head) (.bool b) he hb hw
  | unit => simp only [comp] at hc; cases hc; exact set_post (.num ha.head) .unit he hb hw
  | list τ es =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨c, h₁, i, h₂, rfl⟩ := hc
    exact list_lit_post h h₁ h₂ ha he hb hw
  | op o es =>
    simp only [comp] at hc
    split at hc
    · rename_i p hp
      cases hc
      exact len_at_post hp ha he hb hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨c, h₁, i, ⟨oc, h₂, h₃⟩, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (list_post h es h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro vs ρ₁ w₁ R₁ wd₁ hvs e₁ _ hw₁
    rw [← hvs.1] at h₃
    exact op_post h₂ h₃ ha.right hvs.2 e₁ hb hw₁
  | field x f =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨k, hk, a, h₁, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    refine (h K outs l x Γ r pc a ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    exact field_post hk hv ha.right e₁ hb hw₁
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
    refine (h K outs l x Γ r pc a ρ w R wd h₁ ha.left.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    show Post P K outs l Γ r _ R₁ _ _ (((eval D Copy.memory n i (ρ₁, w₁)).bind
      Eval.asInt).bind fun k s => Eval.ofExcept (v.get [.index k]) s)
    refine Post.assoc ?_
    refine (h K outs l i Γ (r + 1) _ b ρ₁ w₁ R₁ wd₁ h₂ ha.left.right e₁ hb.next hw₁).low
      (Nat.le_succ r) ?_
    intro u ρ₂ w₂ R₂ wd₂ hu e₂ k₂ hw₂
    refine Post.int hu fun m hm => ?_
    have hkept := k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)
    exact index_post (by rw [hkept]; exact hv) hm (ha.right.cast (by
      simp only [List.length_append, Nat.add_assoc])).head e₂ hb hw₂
  | letIn x τ i b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, c, h₂, rfl⟩ := hc
    exact bind_post h h₁ h₂ ha he hb hw
  | varIn x τ i b =>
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
    refine (h K outs l a Γ r pc ca ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ _ e₁ _ hw₁
    exact h K outs l b Γ r _ cb ρ₁ w₁ R₁ wd₁ h₂ ha.right e₁ hb hw₁
  | «if» c τ a b =>
    simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨cc, h₁, cb, h₂, ca, h₃, rfl⟩ := hc
    have hp := if_post h h₁ h₂ h₃ ha he hb hw
    rw [show pc + cc.length + 1 + cb.length + 1 + ca.length = pc + (cc ++
      [Instr.branch r (pc + cc.length + 1 + cb.length + 1)] ++ cb ++
      [Instr.jump (pc + cc.length + 1 + cb.length + 1 + ca.length)] ++ ca).length by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega] at hp
    show Post P K outs l Γ r _ R _ _ (((eval D Copy.memory n c (ρ, w)).bind Eval.asBool).bind
      fun v s => (if v then eval D Copy.memory n a else eval D Copy.memory n b) s)
    refine Post.assoc ?_
    exact hp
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
    refine (h K outs l x Γ r pc a ρ w R wd h₁ ha.left he hb hw).bind (Nat.le_refl r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    exact ⟨_, r, R₁, wd₁, .refl _, ha.right.head, fun hm => Nat.lt_irrefl _ (hb.outs r hm), hv, e₁,
      hw₁⟩
  | «try» x => simp only [comp] at hc; exact h K outs l x Γ r pc code ρ w R wd hc ha he hb hw
  | form f x => simp only [comp] at hc; exact h K outs l x Γ r pc code ρ w R wd hc ha he hb hw
  | call f as τ => exact call_case h ht hc ha he hb hw
  | _ => simp only [comp, reduceCtorEq] at hc

/-- Whatever the fuel. -/
theorem sim (ht : Table P D) : ∀ n, Sim P D n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | n + 1 => sim_succ (sim ht n) ht

end Translate

end Counts

end Stilt
