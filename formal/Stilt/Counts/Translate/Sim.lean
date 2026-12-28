import Std.Data.String.ToNat
import Stilt.Windows.View
import Stilt.Counts.Translate.Call

/-!
# What the code of several expressions does

The operands of an operation, the fields of a record, the arguments of a call and the positions on
the way to a part, given what the code of an expression does with less fuel (`Sim`); and a turn of a
loop.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {n : Nat} {F : Fn} {l : Exits} {K : Site}

theorem Post.assoc {α β γ : Type} {Γ : Slots} {r fin : Nat} {R : List Val}
    {V : γ → List Val → Prop} {S : State (List Val) Val}
    {m : Outcome Copy.State α} {f : α → Copy.State → Outcome Copy.State β}
    {g : β → Copy.State → Outcome Copy.State γ}
    (h : Post P D K F l Γ r fin R V S (m.bind fun a s => (f a s).bind g)) :
    Post P D K F l Γ r fin R V S ((m.bind f).bind g) := by rw [Outcome.bind_bind]; exact h

theorem comps_length : ∀ {es : List Expr} {τs : List Ty} {Γ : Slots} {r pc : Nat}
    {code : List Instr}, comps D F es τs Γ r l pc = some code → es.length = τs.length
  | [], [], _, _, _, _, _ => rfl
  | e :: es, τ :: τs, Γ, r, pc, code, h => by
    simp only [comps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, b, h₂, _⟩ := h
    simp only [List.length_cons, comps_length h₂]
  | [], _ :: _, _, _, _, _, h => by simp only [comps, reduceCtorEq] at h
  | _ :: _, [], _, _, _, _, h => by simp only [comps, reduceCtorEq] at h

/-- Lists of expressions, whose values are in the registers from `r` on. -/
theorem list_post (h : Sim P D n) : ∀ (es : List Expr) {τs : List Ty} {Γ : Slots} {r pc : Nat}
    {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World} {R : List Val} {wd : World},
    comps D F es τs Γ r l pc = some code → CodeAt P K.fn pc code → Env D R ρ Γ →
      Below F.outs Γ r → w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R (Holds D r τs) (K.at pc R wd)
          (Eval.list (eval D Copy.memory n) es (ρ, w))
  | [], τs, Γ, r, pc, code, ρ, w, R, wd, hc, _, e, _, hw => by
    cases List.eq_nil_of_length_eq_zero (comps_length hc).symm
    simp only [comps, Option.some.injEq] at hc
    subst hc
    exact Post.here .nil e hw
  | x :: es, [], Γ, r, pc, code, ρ, w, R, wd, hc, _, _, _, _ => by
    simp only [comps, reduceCtorEq] at hc
  | x :: es, τ :: τs, Γ, r, pc, code, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [comps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, b, h₂, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P D K F l Γ r _ R _ _ ((eval D Copy.memory n x (ρ, w)).bind fun v s =>
      (Eval.list (eval D Copy.memory n) es s).bind fun vs s => .done (v :: vs) s)
    refine (h K F l x τ Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_succ r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine (list_post h es h₂ ha.right e₁ hb.next hw₁).bind (Nat.le_refl _) ?_
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
    refine Post.here (.cons ?_ hvs) e₂ hw₂
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
    exact hv

/-- The fields of a record literal, whose values are in the registers from `r` on, at the types that
`fs` gives their names. -/
def Written (D : Decls) (fs : List (Name × Ty)) (names : List Name) (r : Nat)
    (vs : List (Name × Value)) (R : List Val) : Prop :=
  vs.map (·.1) = names ∧ ∀ (i : Nat) f v, vs[i]? = some (f, v) →
    ∃ τ, fs.lookup f = some τ ∧ Rep D τ v (look R (r + i))

theorem fields_post (h : Sim P D n) : ∀ (es : List (Name × Expr)) {fs : List (Name × Ty)}
    {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
    {R : List Val} {wd : World}, compFields D F es fs Γ r l pc = some code →
      CodeAt P K.fn pc code → Env D R ρ Γ → Below F.outs Γ r → w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R (Written D fs (es.map (·.1)) r) (K.at pc R wd)
          (Eval.fields (eval D Copy.memory n) es (ρ, w))
  | [], fs, Γ, r, pc, code, ρ, w, R, wd, hc, _, e, _, hw => by
    simp only [compFields, Option.some.injEq] at hc
    subst hc
    exact Post.here ⟨rfl, fun i f v hv => by simp at hv⟩ e hw
  | (f, x) :: es, fs, Γ, r, pc, code, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨τ, hτ, a, h₁, b, h₂, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P D K F l Γ r _ R _ _ ((eval D Copy.memory n x (ρ, w)).bind fun v s =>
      (Eval.fields (eval D Copy.memory n) es s).bind fun vs s => .done ((f, v) :: vs) s)
    refine (h K F l x τ Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_succ r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine (fields_post h es h₂ ha.right e₁ hb.next hw₁).bind (Nat.le_refl _) ?_
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
    refine Post.here ⟨by simp [hvs.1], fun i g u hu => ?_⟩ e₂ hw₂
    cases i with
    | zero =>
      cases hu
      refine ⟨τ, hτ, ?_⟩
      rw [Nat.add_zero, k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
      exact hv
    | succ i =>
      obtain ⟨τ', h₃, h₄⟩ := hvs.2 i g u (by simpa using hu)
      exact ⟨τ', h₃, by rwa [show r + 1 + i = r + (i + 1) by omega] at h₄⟩

/-- The positions on the way to a part. -/
theorem path_post (h : Sim P D n) : ∀ (path : List Projection) {σ τ : Ty} {Γ : Slots} {r pc : Nat}
    {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World} {R : List Val} {wd : World},
    compPath D F path σ Γ r l pc = some (code, τ) → CodeAt P K.fn pc code → Env D R ρ Γ →
      Below F.outs Γ r → w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R
          (fun p R => p.length = path.length ∧ Way D R σ p r τ) (K.at pc R wd)
          (Eval.path (eval D Copy.memory n) path (ρ, w))
  | [], σ, τ, Γ, r, pc, code, ρ, w, R, wd, hc, _, e, _, hw => by
    simp only [compPath, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact Post.here ⟨rfl, .nil _ _⟩ e hw
  | .field f :: path, σ, τ, Γ, r, pc, code, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compPath, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨k, φ, hf, b, τ', h₂, rfl, rfl⟩ := hc
    rw [List.length_cons, show pc + (b.length + 1) = pc + 1 + b.length by omega]
    show Post P D K F l Γ r _ R _ _ ((Eval.path (eval D Copy.memory n) path (ρ, w)).bind
      fun p s => .done (Step.field f :: p) s)
    refine Post.from (r' := r) (R' := put R r (.num (.ofNat k))) ?_ (.num ha.head)
      (.put (Nat.le_refl _) _) (Nat.le_refl _)
    refine (path_post h path h₂ ha.tail (e.put hb (Nat.le_refl _) _) hb.next hw).low
      (Nat.le_succ r) ?_
    intro p ρ₂ w₂ R₂ wd₂ hp e₂ k₂ hw₂
    refine Post.here ⟨by simp [hp.1], .cons (.field hf) ?_ hp.2⟩ e₂ hw₂
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq), Builds.look_put_same]
  | .index i :: path, σ, τ, Γ, r, pc, code, ρ, w, R, wd, hc, ha, e, hb, hw => by
    cases σ <;> simp only [compPath, reduceCtorEq] at hc
    rename_i σ
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨a, h₁, b, τ', h₂, rfl, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P D K F l Γ r _ R _ _ (((eval D Copy.memory n i (ρ, w)).bind Eval.asInt).bind
      fun k s => (Eval.path (eval D Copy.memory n) path s).bind
        fun p s => .done (Step.index k :: p) s)
    refine Post.assoc ?_
    refine (h K F l i .i64 Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
    intro u ρ₁ w₁ R₁ wd₁ hu e₁ _ hw₁
    refine Post.int hu fun m hm => ?_
    refine (path_post h path h₂ ha.right e₁ hb.next hw₁).low (Nat.le_succ r) ?_
    intro p ρ₂ w₂ R₂ wd₂ hp e₂ k₂ hw₂
    refine Post.here ⟨by simp [hp.1], .cons (.index m) ?_ hp.2⟩ e₂ hw₂
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
    exact hm

theorem direct_inv {e : Expr} {τ : Ty} {Γ : Slots} {p : Nat} (h : direct e τ Γ = some p) :
    ∃ x s, (e = .var x ∨ e = .move x) ∧ Γ.lookup x = some s ∧ s.type = τ ∧ s.reg = p := by
  cases e with
  | var x =>
    simp only [direct, Option.bind_eq_some_iff, ensure_some, Option.some.injEq] at h
    obtain ⟨s, h₁, h₂, h₃⟩ := h
    exact ⟨x, s, .inl rfl, h₁, h₂, h₃⟩
  | move x =>
    simp only [direct, Option.bind_eq_some_iff, ensure_some, Option.some.injEq] at h
    obtain ⟨s, h₁, h₂, h₃⟩ := h
    exact ⟨x, s, .inr rfl, h₁, h₂, h₃⟩
  | _ => simp only [direct, reduceCtorEq] at h

theorem ofArg_value (e : Expr) (v : Value) : (Passed.ofArg e v).value? = some v := by
  cases e <;> rfl

/-- The arguments of a call. -/
theorem args_post (h : Sim P D n) : ∀ (as : List Arg) {ps : List Param} {Γ : Slots} {r pc : Nat}
    {code : List Instr} {xs ios : List Nat} {ρ : List (Name × Value)} {w : Stilt.World}
    {R : List Val} {wd : World}, compArgs D F as ps Γ r l pc = some (code, xs, ios) →
      CodeAt P K.fn pc code → Env D R ρ Γ → Below F.outs Γ r → w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R (fun us R => Passes D Γ R ps r us xs ios)
          (K.at pc R wd) (Eval.args (eval D Copy.memory n) as (ρ, w))
  | [], [], Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, _, e, _, hw => by
    simp only [compArgs, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact Post.here (.nil r) e hw
  | .value x :: as, p :: ps, Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨a, h₁, b, xs, ios, h₂, rfl, rfl, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P D K F l Γ r _ R _ _ ((eval D Copy.memory n x (ρ, w)).bind fun v s =>
      (Eval.args (eval D Copy.memory n) as s).bind fun vs s => .done (Passed.ofArg x v :: vs) s)
    refine (h K F l x p.type Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_succ r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine (args_post h as h₂ ha.right e₁ hb.next hw₁).bind (Nat.le_refl _) ?_
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
    refine Post.here (.value (ofArg_value x v) ?_ hvs) e₂ hw₂
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
    exact hv
  | .inout ⟨x, []⟩ :: as, p :: ps, Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨q, hq, b, xs, ios, h₂, rfl, rfl, rfl⟩ := hc
    obtain ⟨y, s, hy, hs, ht, rfl⟩ := direct_inv hq
    have hyx : x = y := by
      rcases hy with hy | hy
      · exact Expr.var.inj hy
      · cases hy
    subst hyx
    show Post P D K F l Γ r _ R _ _ ((Eval.args (eval D Copy.memory n) as (ρ, w)).bind
      fun vs s => .done (.place x [] :: vs) s)
    refine (args_post h as h₂ ha e hb.next hw).bind (Nat.le_refl _) ?_ |>.from (.refl _) .refl
      (Nat.le_succ r)
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ _ hw₂
    exact Post.here (.place hs ht hvs) e₂ hw₂
  | .inout ⟨_, _ :: _⟩ :: _, _ :: _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _ => by
    simp only [compArgs, reduceCtorEq] at hc
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _ => by
    simp only [compArgs, reduceCtorEq] at hc
  | .value _ :: _, [], _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _ => by
    simp only [compArgs, reduceCtorEq] at hc
  | .inout _ :: _, [], _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _ => by
    simp only [compArgs, reduceCtorEq] at hc

/-! ## Loops -/

/-- A turn of a loop, from what the code of its body does, whose `break` goes to the second
instruction of the loop, if one may stand there, and whose `continue` goes to the first. `next` is
what the calculus goes on with after a turn that doesn't end the loop. The body keeps the registers
under `r₁`. -/
theorem turn_post {Γ : Slots} {r r₁ pc mid fin : Nat} {R : List Val} {V : Value → List Val → Prop}
    {S : State (List Val) Val} {o : Outcome Copy.State Value}
    {next : Copy.State → Outcome Copy.State Value}
    {τ : Ty} {brk : Option Nat} (h : Post P D K F (brk, some pc) Γ r₁ mid R V S o)
    (hbrk : ∀ q, brk = some q → q = pc + 1 ∧ τ = .unit) (hr : r ≤ r₁)
    (hm : instr? P K.fn mid = some (.jump pc))
    (hend : ∀ {R₁ wd₁}, ∃ R₂, Star P (K.at (pc + 1) R₁ wd₁) (K.at fin R₂ wd₁) ∧
      look R₂ r = .num 0 ∧ ∀ y < r, look R₂ y = look R₁ y)
    (hb : Below F.outs Γ r)
    (hnext : ∀ ρ (w : Stilt.World) R₁ wd₁, Env D R₁ ρ Γ → Keeps Γ r₁ R R₁ →
      w.out = text wd₁.out →
        Post P D K F l Γ r fin R₁ (InReg D τ r) (K.at pc R₁ wd₁) (next (ρ, w))) :
    Post P D K F l Γ r fin R (InReg D τ r) S
      (o.turn.bind fun b s => (if b then next else pure .unit : Eval Copy.State Value) s) := by
  have low : ∀ {R₁}, Keeps Γ r₁ R R₁ → Keeps Γ r R R₁ := fun k y hy hn =>
    k y (Nat.lt_of_lt_of_le hy hr) hn
  rcases h with h | h
  · exact .inl h
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, _, e, k, hw⟩ =>
    exact (hnext ρ w R₁ wd₁ e k hw).from (s.trans (.jump hm)) (low k) (Nat.le_refl _)
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hq, s, e, k, hw⟩ =>
    cases hq
    exact (hnext ρ w R₁ wd₁ e k hw).from s (low k) (Nat.le_refl _)
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hq, s, e, k, hw⟩ =>
    obtain ⟨rfl, rfl⟩ := hbrk q hq
    obtain ⟨R₂, s₂, h₀, hR₂⟩ := hend (R₁ := R₁) (wd₁ := wd₁)
    refine .inr ⟨R₂, wd₁, s.trans s₂, ?_, e.same fun q hq _ => hR₂ _ (hb.lt q hq),
      (low k).trans (fun y hy _ => hR₂ y hy) (Nat.le_refl _), hw⟩
    simp only [InReg, h₀]; exact .unit
  | .jumped (.ret v) (ρ, w), h => exact .inr h
  | .panicked k (ρ, w), h => exact .inr h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => exact .inr trivial

end Translate

end Counts

end Stilt
