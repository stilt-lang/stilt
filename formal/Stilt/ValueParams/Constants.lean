import Stilt.WellTyped
import Stilt.Semantics
import Stilt.Free

/-!
# Constants as value arguments

A constant given as a value argument, as `Mod<PRIME>`, is computed while the program is checked
(generics.constant-arguments): `Decls.constArg?` computes it, with the check of a unary `-`, and
gives nothing where the computation would panic. What it gives is the value that the constant's
expression runs to, in every model of memory, and where it gives nothing the run panics with
`overflow` (`Decls.WellFormed.constArg`). So the argument that the types of a program hold is the
value its runs read, and E0347 for a constant whose computation would panic rejects no other.
-/

namespace Stilt

/-- The value of a value argument, which a read of its value parameter gives. -/
def ValueArg.value : ValueArg → Value
  | .int _ n => .int n
  | .bool b => .bool b

/-- The value argument that a constant expression of the type `υ` is, the constants it names read
through `env`; none where its computation would panic, as a unary `-` that overflows does
(generics.constant-arguments). -/
def Expr.argOf (env : Name → Option ValueArg) (υ : Ty) : Expr → Option ValueArg
  | .int n =>
    match υ with
    | .int k => some (.int k n)
    | _ => none
  | .bool b => some (.bool b)
  | .op (.neg k) [e] =>
    match e.argOf env υ with
    | some (.int _ n) => if k.Contains (-n) then some (.int k (-n)) else none
    | _ => none
  | .var x => env x
  | _ => none

/-- The value argument that the constant `C` is, among constants listed the latest first, each
naming only those after it. -/
def constArgIn : List ConstDecl → Name → Option ValueArg
  | [], _ => none
  | c :: cs, C => if c.name = C then c.value.argOf (constArgIn cs) c.type else constArgIn cs C

/-- The value argument that the constant `C` of a program is (generics.constant-arguments). -/
def Decls.constArg? (D : Decls) (C : Name) : Option ValueArg := constArgIn D.consts.reverse C

section

variable {D : Decls} {Γ : Ctx} {fx : Effects} {env : Name → Option ValueArg} {υ : Ty}

/-- The constants in scope: none of the type `Never`, and each value argument of its type. -/
def ConstEnv (Γ : Ctx) (env : Name → Option ValueArg) : Prop :=
  ∀ x τ m, Γ.lookup x = some ⟨τ, m⟩ → τ ≠ .never ∧
    ∀ v, τ.isValueType = true → env x = some v → v.type = τ ∧ v.fits = true

private theorem fits_value {σ : Ty} (hυ : υ.isValueType = true) (h : Fits σ υ) : σ = υ ∨ σ = .never := by
  cases h with
  | refl => exact .inl rfl
  | never => exact .inr rfl
  | fn => simp [Ty.isValueType] at hυ

/-- A constant expression has no value of the type `Never`: it is no panic and no call. -/
theorem Expr.IsConstant.ne_never (henv : ConstEnv Γ env) {e : Expr} (hc : e.IsConstant) {σ : Ty}
    (h : HasType D .closed Γ fx e σ) : σ ≠ .never := by
  cases hc with
  | const => cases h with | var hl => exact (henv _ _ _ hl).1
  | str | float | neg _ | fneg _ | tuple _ =>
    cases h with | op hs _ => cases hs <;> exact fun h => nomatch h
  | _ => cases h; exact fun h => nomatch h

/-- The operand of a unary `-` in a constant expression, and the types it is checked at. -/
private theorem neg_inv {k : IntTy} {e : Expr} {σ : Ty}
    (h : HasType D .closed Γ fx (.op (.neg k) [e]) σ) :
    σ = .int k ∧ ∃ σ', HasType D .closed Γ fx e σ' ∧ Fits σ' (.int k) := by
  cases h with
  | op hs hes =>
    cases hs
    cases hes with
    | cons he hf _ => exact ⟨rfl, _, he, hf⟩

/-- A value argument that a constant expression computes to is one of the expression's type, in
its range. -/
theorem Expr.IsConstant.argOf_fits (hυ : υ.isValueType = true) (henv : ConstEnv Γ env) {e : Expr}
    (hc : e.IsConstant) {σ : Ty} {v : ValueArg} (h : HasType D .closed Γ fx e σ) (hf : Fits σ υ)
    (hv : e.argOf env υ = some v) : v.type = υ ∧ v.fits = true := by
  have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
  subst hσ
  cases hc with
  | int =>
    cases h with
    | int hn =>
      simp only [Expr.argOf, Option.some.injEq] at hv
      subst hv
      exact ⟨rfl, decide_eq_true hn⟩
  | bool =>
    cases h
    simp only [Expr.argOf, Option.some.injEq] at hv
    subst hv
    exact ⟨rfl, rfl⟩
  | neg =>
    obtain ⟨rfl, -⟩ := neg_inv h
    unfold Expr.argOf at hv
    split at hv
    · split at hv
      · rename_i hn
        simp only [Option.some.injEq] at hv
        subst hv
        exact ⟨rfl, decide_eq_true hn⟩
      · cases hv
    · cases hv
  | const =>
    cases h with
    | var hl => exact (henv _ _ _ hl).2 v hυ (by simpa only [Expr.argOf] using hv)
  | _ => simp [Expr.argOf] at hv

variable {α : Type} {F : Frames α} {fr : α} {w : World}

/-- The frames give each constant that a value argument is its value. -/
def Frames.HoldsConsts (F : Frames α) (fr : α) (env : Name → Option ValueArg) : Prop :=
  ∀ x v, env x = some v → F.read fr x [] = .ok v.value

private theorem neg_run (k : IntTy) (m : Int) (w : World) : (Op.neg k).run [.int m] w =
    if k.Contains (-m) then .ok (.int (-m), w) else .error (.panic .overflow) := by
  show (·, w) <$> (Scalar.value <$> (Scalar.int <$> k.check (-m))) = _
  unfold IntTy.check
  split <;> rfl

private theorem eval_neg_done {n : Nat} {k : IntTy} {e : Expr} {m : Int}
    (h : eval D F.withWorld n e (fr, w) = .done (.int m) (fr, w)) :
    eval D F.withWorld (n + 1) (.op (.neg k) [e]) (fr, w) =
      if k.Contains (-m) then .done (.int (-m)) (fr, w) else .panicked .overflow (fr, w) := by
  show ((eval D F.withWorld n e (fr, w)).bind fun v s => Outcome.done [v] s).bind
    (fun vs s => Eval.world F.withWorld ((Op.neg k).run vs) s) = _
  rw [h]
  show Eval.world F.withWorld ((Op.neg k).run [.int m]) (fr, w) = _
  by_cases hn : k.Contains (-m) <;>
    simp [Eval.world, Frames.withWorld, neg_run, hn, Outcome.fault]

private theorem eval_neg_panicked {n : Nat} {k : IntTy} {e : Expr}
    (h : eval D F.withWorld n e (fr, w) = .panicked .overflow (fr, w)) :
    eval D F.withWorld (n + 1) (.op (.neg k) [e]) (fr, w) = .panicked .overflow (fr, w) := by
  show ((eval D F.withWorld n e (fr, w)).bind fun v s => Outcome.done [v] s).bind
    (fun vs s => Eval.world F.withWorld ((Op.neg k).run vs) s) = _
  rw [h]
  rfl

/-- A constant expression of the type of a value parameter, from frames that hold the constants it
names, runs to the value argument it computes to, with enough fuel, and panics with `overflow`
where it computes to none. -/
theorem Expr.argOf_eval (henv : ConstEnv Γ env) (hfr : F.HoldsConsts fr env) :
    ∀ (e : Expr) {υ : Ty}, υ.isValueType = true → e.IsConstant → ∀ {σ : Ty},
      HasType D .closed Γ fx e σ → Fits σ υ →
      (∀ x, e.free x = true → (env x).isSome = true) →
      ∃ N, ∀ n, N ≤ n → eval D F.withWorld n e (fr, w) = match e.argOf env υ with
        | some v => .done v.value (fr, w)
        | none => .panicked .overflow (fr, w)
  | .int m, υ, hυ, hc, σ, h, hf, _ => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases h with
    | int _ => exact ⟨1, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | .bool _, _, _, _, _, _, _, _ =>
    ⟨1, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | .var x, _, _, _, _, _, _, hx => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hx x (by simp [Expr.free]))
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    show Eval.ofExcept (F.read fr x []) (fr, w) = _
    rw [hfr x v hv]
    simp only [Expr.argOf, hv, Eval.ofExcept]
  | .op o es, υ, hυ, hc, σ, h, hf, hx => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases hc with
    | @neg k e hc =>
      obtain ⟨rfl, σ', he, hf'⟩ := neg_inv h
      have hfree : ∀ x, e.free x = true → (env x).isSome = true := fun x hx' =>
        hx x (by simp [Expr.free, exprsFree, hx'])
      obtain ⟨N, hN⟩ := Expr.argOf_eval henv hfr e (υ := .int k) rfl hc he hf' hfree
      refine ⟨N + 1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 N) hn)
      have hr := hN n (Nat.le_of_succ_le_succ hn)
      unfold Expr.argOf
      cases ha : e.argOf env (.int k) with
      | none =>
        rw [ha] at hr
        exact eval_neg_panicked hr
      | some v =>
        rw [ha] at hr
        have ht := (hc.argOf_fits rfl henv he hf' ha).1
        cases v with
        | bool b => simp [ValueArg.type] at ht
        | int k' m =>
          rw [eval_neg_done hr]
          split <;> simp_all [ValueArg.value]
    | str | float => cases h with | op hs _ => cases hs <;> simp [Ty.isValueType] at hυ
    | fneg _ => cases h with | op hs _ => cases hs <;> simp [Ty.isValueType] at hυ
    | tuple _ => cases h with | op hs _ => cases hs <;> simp [Ty.isValueType] at hυ
  | .unit, _, hυ, _, _, h, hf, _ => by
    cases h
    rcases fits_value hυ hf with h | h <;> cases h
    simp [Ty.isValueType] at hυ
  | .list _ _, _, hυ, _, _, h, hf, _ | .record _ _ _, _, hυ, _, _, h, hf, _
  | .variant _ _ _ _, _, hυ, _, _, h, hf, _ => by
    cases h
    rcases fits_value hυ hf with h | h <;> cases h
    simp [Ty.isValueType] at hυ

end

/-! ## The constants of a program -/

private theorem constCtx_eq (cs : List ConstDecl) :
    constCtx cs.reverse = cs.map fun c => (c.name, ⟨c.type, false⟩) := by
  simp [constCtx]

/-- The constants of a program, each typed with only those before it in scope, are none of the type
`Never` and, of those a value parameter may take, each a value argument of its type. -/
theorem constEnv_of_typed {D : Decls} : ∀ {cs : List ConstDecl},
    (∀ pre c post, cs.reverse = pre ++ c :: post → c.value.IsConstant ∧ c.type.WellFormed .closed ∧
      ∃ σ, HasType D .closed (constCtx pre) (Effects.body Row.pure .never) c.value σ ∧
        Fits σ c.type) → ConstEnv (constCtx cs.reverse) (constArgIn cs)
  | [], _ => fun _ _ _ h => by simp [constCtx, Ctx.lookup] at h
  | c :: cs, h => by
    have ih : ConstEnv (constCtx cs.reverse) (constArgIn cs) :=
      constEnv_of_typed fun pre c' post he => h pre c' (post ++ [c]) (by simp [he])
    obtain ⟨hc, -, σ, hty, hf⟩ := h cs.reverse c [] (by simp)
    intro x τ m hl
    rw [constCtx_eq, List.map_cons, Ctx.lookup, List.lookup_cons] at hl
    by_cases hx : x = c.name
    · subst hx
      simp only [beq_self_eq_true, Option.some.injEq, Binding.mk.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      refine ⟨fun hn => ?_, fun v hυ hv => ?_⟩
      · rw [hn] at hf
        cases hf <;> exact hc.ne_never ih hty rfl
      · rw [constArgIn, ite_eq_left rfl] at hv
        exact hc.argOf_fits hυ ih hty hf hv
    · rw [beq_false_of_ne hx] at hl
      have := ih x τ m (by rw [constCtx_eq]; exact hl)
      refine ⟨this.1, fun v hυ hv => this.2 v hυ ?_⟩
      rwa [constArgIn, ite_eq_right (Ne.symm hx)] at hv

theorem constArgIn_append {C : Name} : ∀ {cs ds : List ConstDecl}, (∀ c ∈ cs, c.name ≠ C) →
    constArgIn (cs ++ ds) C = constArgIn ds C
  | [], _, _ => rfl
  | c :: cs, ds, h => by
    rw [List.cons_append, constArgIn, ite_eq_right (h c List.mem_cons_self)]
    exact constArgIn_append fun c' hc => h c' (List.mem_cons_of_mem _ hc)

/-- **A constant as a value argument** (generics.constant-arguments): each constant of a program, of
an integer type or `bool`, declared after `pre`, runs, from frames that hold the constants before
it and with enough fuel, to the value argument that the checker computes for it, which is one of
its type and in its range, and leaves the state as it was; and where the checker computes none,
which makes the constant E0347 as an argument, it panics with `overflow`. -/
theorem Decls.WellFormed.constArg {D : Decls} (hD : D.WellFormed) {pre post : List ConstDecl}
    {c : ConstDecl} (hc : D.consts = pre ++ c :: post) (hυ : c.type.isValueType = true) {α : Type}
    {F : Frames α} {fr : α} (hfr : F.HoldsConsts fr (constArgIn pre.reverse))
    (hx : ∀ x, c.value.free x = true → (constArgIn pre.reverse x).isSome = true) (w : World) :
    (∀ v, D.constArg? c.name = some v → v.type = c.type ∧ v.fits = true) ∧
    ∃ N, ∀ n, N ≤ n → eval D F.withWorld n c.value (fr, w) = match D.constArg? c.name with
      | some v => .done v.value (fr, w)
      | none => .panicked .overflow (fr, w) := by
  obtain ⟨hcst, -, σ, hty, hf⟩ := hD.consts pre c post hc
  have hnd := hD.constNames
  rw [hc, List.map_append, List.map_cons] at hnd
  have hpost : ∀ c' ∈ post.reverse, c'.name ≠ c.name := fun c' hc' he =>
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
      (he ▸ List.mem_map_of_mem (List.mem_reverse.1 hc'))
  have henv : ConstEnv (constCtx pre) (constArgIn pre.reverse) := by
    have := constEnv_of_typed (D := D) (cs := pre.reverse) fun pre' c' post' he =>
      hD.consts pre' c' (post' ++ c :: post) (by rw [hc, ← List.reverse_reverse pre, he]; simp)
    rwa [List.reverse_reverse] at this
  have heq : D.constArg? c.name = c.value.argOf (constArgIn pre.reverse) c.type := by
    rw [Decls.constArg?, hc, List.reverse_append, List.reverse_cons, List.append_assoc,
      constArgIn_append hpost, List.singleton_append, constArgIn, ite_eq_left rfl]
  rw [heq]
  exact ⟨fun v hv => hcst.argOf_fits hυ henv hty hf hv,
    Expr.argOf_eval henv hfr c.value hυ hcst hty hf hx⟩

end Stilt
