import Std.Data.String.ToNat
import Stilt.Counts.Translate.Call

/-!
# The code of an expression does what the expression does

`sim`: with any fuel, when the calculus's evaluator has an outcome, the machine's code has done what
`Post` says of it.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Decls} {n : Nat} {outs : List Nat} {l : Option (Nat × Nat)} {K : Site}

/-- Lists of expressions, whose values are in the registers from `r` on. -/
theorem list_post (h : Sim P D n) : ∀ (es : List Expr) {Γ : Slots} {r pc : Nat} {code : List Instr}
    {ρ : List (Name × Value)} {w : Stilt.World} {R : List Val} {wd : World},
    comps D outs es Γ r l pc = some code → CodeAt P K.fn pc code → Env R ρ Γ → Below outs Γ r →
      w.out = text wd.out →
        Post P K outs l Γ r (pc + code.length) R (fun vs R => vs.length = es.length ∧ Holds r vs R)
          (K.at pc R wd) (Eval.list (eval D Copy.memory n) es (ρ, w))
  | [], Γ, r, pc, code, ρ, w, R, wd, hc, _, e, _, hw => by
    simp only [comps, Option.some.injEq] at hc
    subst hc
    exact Post.here ⟨rfl, fun i v hv => by simp at hv⟩ e hw
  | x :: es, Γ, r, pc, code, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [comps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨a, h₁, b, h₂, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P K outs l Γ r _ R _ _ ((eval D Copy.memory n x (ρ, w)).bind fun v s =>
      (Eval.list (eval D Copy.memory n) es s).bind fun vs s => .done (v :: vs) s)
    refine (h K outs l x Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_succ r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine (list_post h es h₂ ha.right e₁ hb.next hw₁).bind (Nat.le_refl _) ?_
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
    refine Post.here ⟨by simp [hvs.1], fun i u hu => ?_⟩ e₂ hw₂
    cases i with
    | zero =>
      cases hu
      rw [Nat.add_zero, k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
      exact hv
    | succ i =>
      rw [show r + (i + 1) = r + 1 + i by omega]
      exact hvs.2 i u (by simpa using hu)

theorem ofArg_value (e : Expr) (v : Value) : (Passed.ofArg e v).value? = some v := by
  cases e <;> rfl

/-- The arguments of a call. -/
theorem args_post (h : Sim P D n) : ∀ (as : List Arg) {Γ : Slots} {r pc : Nat} {code : List Instr}
    {xs ios : List Nat} {ρ : List (Name × Value)} {w : Stilt.World} {R : List Val} {wd : World},
    compArgs D outs as Γ r l pc = some (code, xs, ios) → CodeAt P K.fn pc code → Env R ρ Γ →
      Below outs Γ r → w.out = text wd.out →
        Post P K outs l Γ r (pc + code.length) R (fun ps R => Passes Γ R r ps xs ios)
          (K.at pc R wd) (Eval.args (eval D Copy.memory n) as (ρ, w))
  | [], Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, _, e, _, hw => by
    simp only [compArgs, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact Post.here (.nil r) e hw
  | .value x :: as, Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨a, h₁, b, xs, ios, h₂, rfl, rfl, rfl⟩ := hc
    rw [List.length_append, ← Nat.add_assoc]
    show Post P K outs l Γ r _ R _ _ ((eval D Copy.memory n x (ρ, w)).bind fun v s =>
      (Eval.args (eval D Copy.memory n) as s).bind fun vs s => .done (Passed.ofArg x v :: vs) s)
    refine (h K outs l x Γ r pc a ρ w R wd h₁ ha.left e hb hw).bind (Nat.le_succ r) ?_
    intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
    refine (args_post h as h₂ ha.right e₁ hb.next hw₁).bind (Nat.le_refl _) ?_
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
    refine Post.here (.value (ofArg_value x v) ?_ hvs) e₂ hw₂
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq)]
    exact hv
  | .inout ⟨x, []⟩ :: as, Γ, r, pc, code, xs, ios, ρ, w, R, wd, hc, ha, e, hb, hw => by
    simp only [compArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.exists, Prod.mk.injEq] at hc
    obtain ⟨p, hp, b, xs, ios, h₂, rfl, rfl, rfl⟩ := hc
    show Post P K outs l Γ r _ R _ _ ((Eval.args (eval D Copy.memory n) as (ρ, w)).bind
      fun vs s => .done (.place x [] :: vs) s)
    refine (args_post h as h₂ ha e hb.next hw).bind (Nat.le_refl _) ?_ |>.from (.refl _) .refl
      (Nat.le_succ r)
    intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ _ hw₂
    exact Post.here (.place hp hvs) e₂ hw₂
  | .inout ⟨_, _ :: _⟩ :: _, _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _ => by
    simp only [compArgs, reduceCtorEq] at hc

/-! ## Loops -/

/-- A turn of a loop, from what the code of its body does, whose `break` goes to the second
instruction of the loop and whose `continue` goes to the first. `next` is what the calculus goes on
with after a turn that doesn't end the loop. -/
theorem turn_post {Γ : Slots} {r pc mid fin : Nat} {R : List Val} {S : State (List Val) Val}
    {o : Outcome Copy.State Value} {next : Copy.State → Outcome Copy.State Value}
    (h : Post P K outs (some (pc + 1, pc)) Γ r mid R (InReg r) S o)
    (hm : instr? P K.fn mid = some (.jump pc))
    (hend : ∀ {R₁ wd₁}, Star P (K.at (pc + 1) R₁ wd₁) (K.at fin (put R₁ r (.num 0)) wd₁))
    (hb : Below outs Γ r)
    (hnext : ∀ ρ (w : Stilt.World) R₁ wd₁, Env R₁ ρ Γ → w.out = text wd₁.out →
      Post P K outs l Γ r fin R₁ (InReg r) (K.at pc R₁ wd₁) (next (ρ, w))) :
    Post P K outs l Γ r fin R (InReg r) S
      (o.turn.bind fun b s => (if b then next else pure .unit : Eval Copy.State Value) s) := by
  match o, h with
  | .done v (ρ, w), ⟨R₁, wd₁, s, _, e, k, hw⟩ =>
    exact (hnext ρ w R₁ wd₁ e hw).from (s.trans (.jump hm)) k (Nat.le_refl _)
  | .jumped .cont (ρ, w), ⟨q, R₁, wd₁, hq, s, e, k, hw⟩ =>
    cases hq
    exact (hnext ρ w R₁ wd₁ e hw).from s k (Nat.le_refl _)
  | .jumped .brk (ρ, w), ⟨q, R₁, wd₁, hq, s, e, k, hw⟩ =>
    cases hq
    refine ⟨_, wd₁, s.trans hend, ?_, e.put hb (Nat.le_refl _) _,
      k.trans (.put (Nat.le_refl _) _) (Nat.le_refl _), hw⟩
    simp only [InReg, Builds.look_put_same]; exact .unit
  | .jumped (.ret v) (ρ, w), h => exact h
  | .panicked k (ρ, w), h => exact h
  | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim
  | .outOfFuel, _ | .stuck, _ => trivial

/-- A tuple's field is the element at its position. -/
theorem lookup_tuple : ∀ (vs : List Value) (i k : Nat),
    (positionsFrom i vs).lookup (tupleField (i + k)) = vs[k]?
  | [], _, _ => rfl
  | v :: vs, i, 0 => by simp [positionsFrom]
  | v :: vs, i, k + 1 => by
    have hne : tupleField (i + (k + 1)) ≠ tupleField i := fun h => by
      have := Nat.repr_injective h; omega
    rw [positionsFrom, lookup_cons_ne hne, show i + (k + 1) = i + 1 + k by omega,
      lookup_tuple vs (i + 1) k, List.getElem?_cons_succ]

/-- **Reading a tuple's field** at its position. -/
theorem field_post {Γ : Slots} {r pc k : Nat} {R : List Val} {wd : World} {f : Name}
    {ρ : List (Name × Value)} {w : Stilt.World} {v : Value} (hf : fieldAt f = some k)
    (hv : Rep v (look R r))
    (hc : CodeAt P K.fn pc [.num (r + 1) (.ofNat k), .part r r (r + 1)]) (e : Env R ρ Γ)
    (hb : Below outs Γ r) (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + 2) R (InReg r) (K.at pc R wd)
      (Eval.ofExcept (v.get [.field f]) (ρ, w)) := by
  unfold fieldAt at hf
  have hk : k < 16 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
  have hkf : tupleField k = f := by simpa using List.find?_some hf
  subst hkf
  generalize hu : look R r = u at hv
  cases hv with
  | @tuple vs ws hl hs =>
    have hlk : (positions vs).lookup (tupleField k) = vs[k]? := by
      have := lookup_tuple vs 0 k
      rwa [Nat.zero_add] at this
    simp only [Value.get, hlk]
    cases hv' : vs[k]? with
    | none => trivial
    | some v' =>
      have hlt : k < ws.length := hl ▸ (List.getElem?_eq_some_iff.1 hv').1
      have hn : (Int64.ofNat k).toInt = k := Int64.toInt_ofNat_of_lt (by omega)
      have hslot : slot? (.ofNat k) ws.length = some k := by
        unfold slot?
        rw [hn, ite_eq_left ⟨by omega, by omega⟩]; rfl
      refine Post.ends ((Star.num hc.head).trans (Star.part hc.tail.head
        ((Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self r))).trans hu)
        (Builds.look_put_same ..) hslot)) ?_ ((e.put hb (Nat.le_succ _) _).put hb (Nat.le_refl _) _)
        ((Keeps.put (Nat.le_succ _) _).trans (.put (Nat.le_refl _) _) (Nat.le_refl _)) hw
      simp only [InReg, Builds.look_put_same]
      exact hs _ _ _ hv' (getD_eq hlt)
  | _ => trivial

/-! ## Every expression -/

variable {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World}

/-- A `let` or a `var`. -/
theorem bind_post (h : Sim P D n) {x : Name} {i b : Expr} {a c : List Instr}
    (h₁ : comp D outs i Γ r l pc = some a)
    (h₂ : comp D outs b ((x, r) :: Γ) (r + 1) l (pc + a.length) = some c)
    (ha : CodeAt P K.fn pc (a ++ c ++ [.move r (r + 1)])) (e : Env R ρ Γ) (hb : Below outs Γ r)
    (hw : w.out = text wd.out) :
    Post P K outs l Γ r (pc + (a ++ c ++ [Instr.move r (r + 1)]).length) R (InReg r) (K.at pc R wd)
      ((eval D Copy.memory n i (ρ, w)).bind fun v s =>
        Eval.withInit Copy.memory x i v (eval D Copy.memory n b) s) := by
  have hlen : pc + (a ++ c ++ [Instr.move r (r + 1)]).length = pc + a.length + c.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen]
  refine (h K outs l i Γ r pc a ρ w R wd h₁ ha.left.left e hb hw).bind (Nat.le_refl r) ?_
  intro v ρ₁ w₁ R₁ wd₁ hv e₁ _ hw₁
  show Post P K outs l Γ r _ R₁ _ _
    ((eval D Copy.memory n b (Copy.memory.bindInit (ρ₁, w₁) x i v)).unbind Copy.memory)
  rw [bindInit_copy]
  have hc₂ := h K outs l b ((x, r) :: Γ) (r + 1) (pc + a.length) c ((x, v) :: ρ₁) w₁ R₁ wd₁ h₂
    ha.left.right (.cons (.inr hv) e₁) (hb.bind x) hw₁
  refine Post.unbind hc₂ ?_ hb
  have := ha.right.head
  rwa [List.length_append, ← Nat.add_assoc] at this

end Translate

end Counts

end Stilt
