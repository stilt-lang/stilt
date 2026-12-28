import Stilt.Declarations.ConstantValues
import Stilt.Soundness.Ops

/-!
# Constants as value arguments

A constant given as a value argument, as `Mod<PRIME>`, is computed while the program is checked
(generics.constant-arguments): `Decls.constArg?` is the argument that its value is, and none where the
computation would panic. What it gives is the value that a read of the constant runs to, in every
model of memory, and where it gives nothing the run panics with `overflow`
(`Decls.WellFormed.constArg`). So the argument that the types of a program hold is the value its runs
read, and E0347 for a constant whose computation would panic rejects no other.
-/

namespace Stilt

/-- The value of a value argument, which a read of its value parameter gives. -/
def ValueArg.value : ValueArg → Value
  | .int _ n => .int n
  | .bool b => .bool b

/-- The value argument of the type `υ` that a value is, for an integer type or `bool`. -/
def Value.toArg? (υ : Ty) : Value → Option ValueArg
  | .int n =>
    match υ with
    | .int k => some (.int k n)
    | _ => none
  | .bool b => if υ = .bool then some (.bool b) else none
  | _ => none

/-- The value argument that the constant `C` of a program is, from what it computes to; none where
that is a panic (generics.constant-arguments). -/
def Decls.constArg? (D : Decls) (C : Name) : Option ValueArg :=
  match D.const? C, D.constRun C with
  | some c, .ok v => v.toArg? c.type
  | _, _ => none

/-- A computation that gives a value argument of the type `υ`, in its range, or panics. -/
def GivesArg (υ : Ty) (x : Except Fault Value) : Prop :=
  (∃ a : ValueArg, x = .ok a.value ∧ a.type = υ ∧ a.fits = true) ∨ ∃ k, x = .error (.panic k)

theorem ValueArg.toArg? {υ : Ty} (a : ValueArg) (h : a.type = υ) : a.value.toArg? υ = some a := by
  subst h
  cases a with
  | int => rfl
  | bool => simp [ValueArg.value, ValueArg.type, Value.toArg?]

section

variable {D : Decls} {Γ : Ctx} {fx : Effects} {env : Name → Except Fault Value} {υ : Ty}

/-- The constants in scope: none of the type `Never`, and each that is an integer or a `bool` gives a
value argument of its type, or panics. -/
def ConstEnv (Γ : Ctx) (env : Name → Except Fault Value) : Prop :=
  ∀ x τ m, Γ.lookup x = some ⟨τ, m⟩ → τ ≠ .never ∧ (τ.isValueType = true → GivesArg τ (env x))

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
  | operator ho _ =>
    cases h with | op hs _ => cases hs <;> first | (cases ho; done) | (intro h; cases h)
  | str | float | neg _ | fneg _ | tuple _ =>
    cases h with | op hs _ => cases hs <;> exact fun h => nomatch h
  | _ => cases h; exact fun h => nomatch h

/-- An operation of an integer constant expression: an integer operator or a unary `-`. -/
private theorem integer_op {o : Op} {es : List Expr} {τs : List Ty} (hc : Expr.IsConstant (.op o es))
    (hs : Op.Sig o τs υ) (hυ : υ.isValueType = true) :
    ExprsConstant es ∧ (∀ τ ∈ τs, ∃ k, τ = .int k) ∧ (∀ κ, κ ∉ o.keyTypes τs υ) ∧
      o.valueArg? = none ∧ (∀ k, o ≠ .world k) ∧ ∃ k, υ = .int k := by
  cases hc with
  | operator ho hes =>
    cases hs <;> first
      | (cases ho; done)
      | exact ⟨hes, by simp, fun _ h => (nomatch h), rfl, fun _ h => (nomatch h), _, rfl⟩
  | neg he =>
    cases hs
    exact ⟨.cons he .nil, by simp, fun _ h => (nomatch h), rfl, fun _ h => (nomatch h), _, rfl⟩
  | str | float | fneg | tuple => cases hs <;> simp [Ty.isValueType] at hυ

private theorem GivesArg.typed {k : IntTy} {v : Value} (h : GivesArg (.int k) (.ok v)) :
    Value.Typed D v ((Ty.int k).close fun _ => []) := by
  rcases h with ⟨a, he, ht, hf⟩ | ⟨_, h⟩
  · cases he
    cases a with
    | bool => cases ht
    | int => cases ht; exact .int (of_decide_eq_true hf)
  · cases h

private theorem Applied.givesArg {k : IntTy} {x : Except Fault Value} (h : Applied D x ((Ty.int k).close fun _ => [])) :
    GivesArg (.int k) x := by
  rcases h with ⟨v, rfl, ht⟩ | h
  · obtain ⟨n, rfl, hn⟩ := ht.int_inv
    exact .inl ⟨.int k n, rfl, rfl, decide_eq_true hn⟩
  · exact .inr h

mutual

/-- A constant expression of an integer type, or of `bool`, computes to a value argument of that
type, in its range, or panics. -/
theorem Expr.IsConstant.givesArg (henv : ConstEnv Γ env) : ∀ {e : Expr} {υ σ : Ty}, υ.isValueType = true →
    e.IsConstant → HasType D .closed Γ fx e σ → Fits σ υ → GivesArg υ (e.constRun D env)
  | .int n, υ, σ, hυ, hc, h, hf => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases h with
    | int hn => exact .inl ⟨.int _ n, rfl, rfl, decide_eq_true hn⟩
  | .bool b, υ, σ, hυ, hc, h, hf => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases h
    exact .inl ⟨.bool b, rfl, rfl, rfl⟩
  | .var x, υ, σ, hυ, hc, h, hf => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases h with
    | var hl => exact (henv _ _ _ hl).2 hυ
  | .op o es, υ, σ, hυ, hc, h, hf => by
    have hσ : σ = υ := (fits_value hυ hf).resolve_right (hc.ne_never henv h)
    subst hσ
    cases h with
    | op hs hes =>
      obtain ⟨hcs, hτs, hkeys, hval, hio, k, rfl⟩ := integer_op hc hs hυ
      unfold Expr.constRun
      rcases hcs.givesArgs henv hτs hes with ⟨vs, hr, hvs⟩ | ⟨p, hr⟩
      · rw [hr]
        exact (hs.apply hio hvs (fun κ _ hκ => absurd hκ (hkeys κ)) (by simp [hval])).givesArg
      · rw [hr]
        exact .inr ⟨p, rfl⟩
  | .unit, _, _, hυ, _, h, hf => by
    cases h
    rcases fits_value hυ hf with h | h <;> cases h
    simp [Ty.isValueType] at hυ
  | .list _ _, _, _, hυ, _, h, hf | .record _ _ _, _, _, hυ, _, h, hf
  | .variant _ _ _ _, _, _, hυ, _, h, hf => by
    cases h
    rcases fits_value hυ hf with h | h <;> cases h
    simp [Ty.isValueType] at hυ

private theorem ExprsConstant.givesArgs (henv : ConstEnv Γ env) : ∀ {es : List Expr} {τs : List Ty},
    ExprsConstant es → (∀ τ ∈ τs, ∃ k, τ = .int k) → ExprsFit D .closed Γ fx es τs →
    (∃ vs, exprsConstRun D env es = .ok vs ∧ ValuesAt D (fun _ => []) vs τs) ∨
      ∃ k, exprsConstRun D env es = .error (.panic k)
  | [], _, _, _, h => by cases h; exact .inl ⟨[], rfl, .nil⟩
  | e :: es, _, hc, hτs, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    cases h with
    | cons ht hf hts =>
      obtain ⟨k, rfl⟩ := hτs _ List.mem_cons_self
      unfold exprsConstRun
      have hv := he.givesArg henv (υ := .int k) rfl ht hf
      rcases hr : e.constRun D env with p | v
      · rw [hr] at hv
        rcases hv with ⟨_, h, _⟩ | ⟨p, h⟩ <;> cases h
        exact .inr ⟨p, rfl⟩
      · rw [hr] at hv
        rcases hes.givesArgs henv (fun τ hτ => hτs τ (List.mem_cons_of_mem _ hτ)) hts with ⟨vs, hrs, hvs⟩ | ⟨p, hrs⟩
        · exact .inl ⟨v :: vs, by rw [hrs]; rfl, .cons hv.typed hvs⟩
        · exact .inr ⟨p, by rw [hrs]; rfl⟩

end

end

/-! ## The constants of a program -/

/-- The constants of a program, each typed with only those before it in scope, are none of the type
`Never`, and those of an integer type or of `bool` each compute to a value argument of that type, or
panic. -/
theorem constEnv_of_typed {D : Decls} : ∀ {cs : List ConstDecl}, ConstsTypedIn D cs →
    constsWithoutValue D cs = [] → ConstEnv (constCtx cs.reverse) (constRunIn D cs)
  | [], _, _ => fun _ _ _ h => by simp [constCtx, Ctx.lookup] at h
  | c :: cs, h, hv => by
    obtain ⟨hw, hv⟩ := constsWithoutValue_cons hv
    have ih : ConstEnv (constCtx cs.reverse) (constRunIn D cs) := constEnv_of_typed h.tail hv
    obtain ⟨hc, σ, hty, hf⟩ := h.head
    intro x τ m hl
    rw [show constCtx (c :: cs).reverse = (c.name, ⟨c.type, false⟩) :: constCtx cs.reverse by
      simp [constCtx], Ctx.lookup, List.lookup_cons] at hl
    by_cases hx : x = c.name
    · subst hx
      simp only [beq_self_eq_true, Option.some.injEq, Binding.mk.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      refine ⟨fun hn => ?_, fun hυ => ?_⟩
      · rw [hn] at hf
        cases hf <;> exact hc.ne_never ih hty rfl
      · rw [constRunIn, ite_eq_left rfl, hw]
        exact hc.givesArg ih hυ hty hf
    · rw [beq_false_of_ne hx] at hl
      rw [constRunIn, ite_eq_right (Ne.symm hx)]
      exact ih x τ m hl

/-- **A constant as a value argument** (generics.constant-arguments): a read of each constant of a
program, of an integer type or `bool`, runs, from every state and with enough fuel, to the value
argument that the checker computes for it, which is one of its type and in its range, and leaves the
state as it was; and where the checker computes none, which makes the constant E0347 as an argument,
it panics with `overflow`. The operators of the constant's value are computed in both
(declarations.constant-arithmetic), so `Mod<ROWS * COLS>` can't be written, and a constant of that
value names the same type. -/
theorem Decls.WellFormed.constArg {D : Decls} (hD : D.WellFormed) {c : ConstDecl}
    (hc : c ∈ D.consts) (hυ : c.type.isValueType = true) :
    (∀ v, D.constArg? c.name = some v → v.type = c.type ∧ v.fits = true) ∧
    ∃ e, D.constExpr? c.name = some e ∧ ∀ {α : Type} (F : Frames α) (s : α × World),
      ∃ N, ∀ n, N ≤ n → eval D F.withWorld n e s = match D.constArg? c.name with
        | some v => .done v.value s
        | none => .panicked .overflow s := by
  have hfind : D.const? c.name = some c := by
    obtain ⟨pre, post, he⟩ := List.append_of_mem hc
    have hnd := hD.constNames
    rw [he, List.map_append, List.map_cons] at hnd
    unfold Decls.const?
    rw [he, List.find?_append, List.find?_eq_none.2 fun c' hc' => by
      simpa using fun h => (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem hc') _ List.mem_cons_self h]
    simp
  have harg := (constEnv_of_typed hD.consts.typedIn hD.constValues c.name c.type false (by
    rw [List.reverse_reverse]
    refine lookup_of_mem_nodup (by
      simpa [constCtx, Function.comp_def] using List.nodup_iff_pairwise_ne.2 (List.pairwise_reverse.2
        ((List.nodup_iff_pairwise_ne.1 hD.constNames).imp Ne.symm))) ?_
    exact List.mem_map.2 ⟨c, List.mem_reverse.2 hc, rfl⟩)).2 hυ
  obtain ⟨e, he, -, hrun, hover⟩ := hD.const_eval hc
  change GivesArg c.type (D.constRun c.name) at harg
  refine ⟨fun v h => ?_, e, he, fun F s => ?_⟩
  · rcases harg with ⟨a, hr, ht, hf⟩ | ⟨k, hr⟩
    · simp only [Decls.constArg?, hfind, hr, a.toArg? ht, Option.some.injEq] at h
      subst h
      exact ⟨ht, hf⟩
    · simp [Decls.constArg?, hfind, hr] at h
  · obtain ⟨N, hN⟩ := hrun F s
    refine ⟨N, fun n hn => ?_⟩
    rw [hN n hn]
    rcases harg with ⟨a, hr, ht, hf⟩ | ⟨k, hr⟩
    · simp only [Decls.constArg?, hfind, hr, a.toArg? ht]; rfl
    · simp only [Decls.constArg?, hfind, hr, hover k hr]; rfl

end Stilt
