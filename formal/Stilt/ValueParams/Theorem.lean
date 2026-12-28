import Stilt.ValueParams.Constants
import Stilt.ValueParams.Equal
import Stilt.ValueParams.Written
import Stilt.Sharing.Names
import Stilt.Soundness.Methods

/-!
# Value parameters: the checks, and what they promise

A program's checks of its value parameters (`Program.ValueParams`): their types, their names, that a
signature determines them, that no binding of a body has the name of one, and that every type that
the program writes is one, with a type for each type parameter and a value of its type for each
value parameter (generics.value-parameters, generics.value-parameters-determined,
generics.value-parameters-in-body, generics.value-arguments and generics.value-argument-names).

What they promise (`Program.ValueParamsKept`): in every run, a value parameter reads as a constant
of its type, the argument that the use gave it; every function that the program reaches is given
arguments that its parameters take, so its instance is made of types; the type of an instance tells
its value arguments; and the checker tells two types of a body apart only where some choice of
values makes them different.
-/

namespace Stilt

/-! ## The checks -/

/-- Every list of generics of a program: its record and variant types' parameters, those of its
impls, and its functions', an impl's before those of each of its functions. -/
def Decls.generics (D : Decls) : List (List TypeParam) :=
  D.records.map RecordDecl.params ++ D.variants.map VariantDecl.params ++
    D.impls.map ImplDecl.typeParams ++ D.traitImpls.map TraitImpl.typeParams ++
    D.fns.map FnDecl.typeParams

/-- The types that a function's generics write: the arguments of bounds, and the fields that record
bounds name. -/
def TypeParam.writes (q : TypeParam) : List Ty := q.args.flatMap Prod.snd ++ q.fields.map Prod.snd

/-- What a function writes: its type, its bounds and its body. -/
def FnDecl.written (d : FnDecl) : List Written :=
  .type d.type :: ((d.typeParams.flatMap TypeParam.writes).map .type ++ d.body.written)

/-- What the declarations of a program write, each with the parameters in scope there. The type of
an inherent impl is its constructor at the impl's parameters, each once
(generics.value-parameters-determined), so it is one only where each parameter has the kind of the
constructor's at its position, and the same for a trait impl's. -/
def Decls.written (D : Decls) : List (List TypeParam × Written) :=
  D.records.flatMap (fun r => r.fields.map fun f => (r.params, .type f.2)) ++
    D.variants.flatMap (fun t => t.ctors.flatMap fun c => c.2.map fun τ => (t.params, .type τ)) ++
    D.impls.flatMap (fun i => (D.blockType? i).toList.map fun τ => (i.typeParams, .type τ)) ++
    D.traits.flatMap (fun t => t.methods.map fun m => (t.scope.types, .type m.2)) ++
    D.traitImpls.flatMap (fun i => (i.selfType :: i.args).map fun τ => (i.typeParams, .type τ)) ++
    D.effects.flatMap (fun e => e.ops.flatMap fun o =>
      (o.2.1 :: o.2.2.1 :: o.2.2.2.raise.toList).map fun τ => ([], .type τ)) ++
    D.consts.flatMap (fun c => (.type c.type :: c.value.written).map ([], ·)) ++
    D.fns.flatMap (fun d => d.written.map (d.typeParams, ·))

/-- The functions of a program as it writes them, each with its own generics alone. -/
def Decls.writtenFns (D : Decls) : List FnDecl :=
  D.functions ++ D.impls.flatMap ImplDecl.fns ++ D.traitImpls.flatMap TraitImpl.fns

/-- Whether a parameter is a value parameter. -/
def TypeParam.isValue (q : TypeParam) : Bool := q.value.isSome

/-- Whether a parameter, if it is a value parameter, has an integer type or `bool`. -/
def TypeParam.valueTyped (q : TypeParam) : Bool := q.value.all Ty.isValueType

/-- The checks of a program's value parameters and of the types it writes. -/
structure Program.ValueParams (p : Program) : Prop where
  /-- A value parameter's type is an integer type or `bool`: any other is E0345
  (generics.value-parameters). -/
  valueTypes : ∀ ps ∈ p.decls.generics, ∀ q ∈ ps, q.valueTyped = true
  /-- The names of one list of generics are distinct, and so are those of an impl's generics and
  its members' generics (E0208, generics.value-parameters). -/
  distinct : ∀ ps ∈ p.decls.generics, (ps.map TypeParam.name).Nodup
  /-- A function's value parameter appears, outside every row, in the type of one of its
  parameters or in its result type: one that appears in neither is E0346
  (generics.value-parameters-determined). -/
  determined : ∀ d ∈ p.decls.writtenFns, ∀ q ∈ d.typeParams, q.isValue = true →
    q.name ∈ d.type.params
  /-- No binding of a function is named as a value parameter in scope: a parameter, a `let`, a
  `var`, a pattern's variable or a closure's parameter named so is E0348
  (generics.value-parameters-in-body). -/
  names : ∀ d ∈ p.decls.fns, ∀ q ∈ d.typeParams, q.isValue = true →
    q.name ∉ d.params.map Param.name ++ d.body.binders
  /-- Every type that the declarations write is one, with as many arguments as its constructor has
  parameters (E0300), a type for each type parameter and, for each value parameter, a value of its
  type (E0311, E0320 and E0347, generics.value-arguments and generics.value-argument-names). -/
  kinded : ∀ w ∈ p.decls.written, w.2.kinded p.decls w.1 = true
  /-- And so is every type that `main` and its row write. -/
  main : (∀ w ∈ p.main.written, w.kinded p.decls [] = true) ∧ Row.kinded p.decls p.row = true

instance (p : Program) : Decidable p.ValueParams :=
  decidable_of_iff
    ((∀ ps ∈ p.decls.generics, ∀ q ∈ ps, q.valueTyped = true) ∧
      (∀ ps ∈ p.decls.generics, (ps.map TypeParam.name).Nodup) ∧
      (∀ d ∈ p.decls.writtenFns, ∀ q ∈ d.typeParams, q.isValue = true → q.name ∈ d.type.params) ∧
      (∀ d ∈ p.decls.fns, ∀ q ∈ d.typeParams, q.isValue = true →
        q.name ∉ d.params.map Param.name ++ d.body.binders) ∧
      (∀ w ∈ p.decls.written, w.2.kinded p.decls w.1 = true) ∧
      (∀ w ∈ p.main.written, w.kinded p.decls [] = true) ∧ Row.kinded p.decls p.row = true)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩

/-! ## The instances of a program -/

/-- The body of a function at arguments and rows, which a call of it runs. -/
def FnDecl.instance (d : FnDecl) (τs : List Ty) (ρs : List Row) : Expr :=
  (d.body.substTys (d.typeArgs τs)).substRows (d.rowParams.zip ρs)

/-- A function that code writing `ws` names, at the arguments it gives: the one that a use names, at
the arguments and the rows written there, and the one that `Trait.m` at a type finds, the member of
the trait's impl for the type's head, at the type's arguments (`Eval.method`). -/
inductive Decls.Names (D : Decls) (ws : List Written) : FnDecl → List Ty → List Row → Prop
  | uses {f : Name} {τs : List Ty} {ρs : List Row} {d : FnDecl} :
      .uses f τs ρs ∈ ws → D.fn? f = some d → D.Names ws d τs ρs
  | method {t m : Name} {τ : Ty} {h : Head} {i : TraitImpl} {d : FnDecl} :
      .method t m τ ∈ ws → τ.head? = some h → D.traitImpl? t h = some i → d ∈ i.members →
      D.fn? (implName t h m) = some d → D.Names ws d τ.args []

/-- The instances that a program reaches: a function that `main` names, or that the body of an
instance it reaches names, at the arguments given there. A run calls no other function, since a
function value comes from no other expression. -/
inductive Program.Reaches (p : Program) : FnDecl → List Ty → List Row → Prop
  | main {d : FnDecl} {τs : List Ty} {ρs : List Row} :
      p.decls.Names p.main.written d τs ρs → p.Reaches d τs ρs
  | body {d e : FnDecl} {τs σs : List Ty} {ρs θs : List Row} :
      p.Reaches d τs ρs → p.decls.Names (d.instance τs ρs).written e σs θs → p.Reaches e σs θs

/-! ## The promises -/

/-- What the checks of value parameters promise. -/
structure Program.ValueParamsKept (p : Program) : Prop where
  /-- generics.value-parameters-in-body: for every function value of a run, a function of the
  program at arguments, each value parameter of the function has one value, a constant of its type
  and in its range, which is the argument the use gave it; and its name, read in the instance,
  gives that value in every model of memory and from every state, which it leaves as it was. So it
  is an immutable value of its type. A run's values are typed (`TypeSoundness`). -/
  reads : ∀ {f : Name} {τs : List Ty} {ρs : List Row} {σ : STy},
    Value.Typed p.decls (.function f τs ρs) σ → ∃ d, p.decls.fn? f = some d ∧
      ∀ q ∈ d.typeParams, ∀ υ, q.value = some υ → ∃ v : ValueArg, v.type = υ ∧ v.fits = true ∧
        (d.typeArgs τs).lookup q.name = some (.value v) ∧
        ∀ {α : Type} (F : Frames α) (n : Nat) (θ : RowSubst) (s : α × World),
          eval p.decls F.withWorld (n + 1) (((Expr.op (.valueOf (.param q.name) υ) []).substTys
            (d.typeArgs τs)).substRows θ) s = .done v.value s
  /-- generics.value-arguments and generics.value-argument-names: each instance that the program
  reaches is given one argument for each parameter, a type for a type parameter and a value of its
  type for a value parameter, and everything its signature and its body write is made of types. So
  a generic function is checked once, and no use of it makes a type with a wrong argument.

  Missing from generics.value-argument-names: where a written name is looked up. The export gives
  each argument with what its name stands for. -/
  instances : ∀ d τs ρs, p.Reaches d τs ρs →
    argsKinded p.decls [] d.typeParams τs = true ∧
      (d.type.substTys (d.typeArgs τs)).kinded p.decls [] = true ∧
      ∀ w ∈ (d.instance τs ρs).written, w.kinded p.decls [] = true
  /-- generics.value-parameters-determined and generics.value-parameter-inference: two uses of a
  function at which its type is the same give each of its own value parameters the same argument,
  so the types of a use determine the value arguments, which no call writes. `Stilt.Inference`
  finds them, and gives E0312 at a use that leaves one undetermined. -/
  determined : ∀ d ∈ p.decls.writtenFns, ∀ s s' : TySubst, d.type.substTys s = d.type.substTys s' →
    ∀ q ∈ d.typeParams, q.isValue = true →
      (Ty.param q.name).substTys s = (Ty.param q.name).substTys s'
  /-- generics.equal-types: two types over the value parameters in scope that are equal at every
  choice of a value for each are the same type. So a value parameter is equal only to itself, and
  two types that the checker tells apart are different at some call. -/
  equal : ∀ ps ∈ p.decls.generics, ∀ τ σ : Ty,
    (∀ f, Chooses ps f → τ.substTys (.choice ps f) = σ.substTys (.choice ps f)) → τ = σ
  /-- generics.constant-arguments: the value argument that the checker computes for a constant of
  an integer type or `bool` is one of its type and in its range, and the value that a read of the
  constant runs to, from every state, which it leaves as it was; and where the checker computes
  none, which makes the constant E0347 as an argument, the run panics with `overflow`
  (`Decls.WellFormed.constArg`). -/
  constants : ∀ c ∈ p.decls.consts, c.type.isValueType = true →
    (∀ v, p.decls.constArg? c.name = some v → v.type = c.type ∧ v.fits = true) ∧
    ∃ e, p.decls.constExpr? c.name = some e ∧ ∀ {α : Type} (F : Frames α) (s : α × World),
      ∃ N, ∀ n, N ≤ n → eval p.decls F.withWorld n e s = match p.decls.constArg? c.name with
        | some v => .done v.value s
        | none => .panicked .overflow s
  /-- declarations.constant-arithmetic and declarations.constant-evaluation: a read of any constant
  runs, from every state, to what the checker computes for it, its value or a panic, and a panic is
  the overflow of a unary `-` that is in no operand of an integer operator
  (`Decls.WellFormed.const_eval`). -/
  constReads : ∀ c ∈ p.decls.consts, ∃ e, p.decls.constExpr? c.name = some e ∧
    (∀ {α : Type} (F : Frames α) (s : α × World), ∃ N, ∀ n, N ≤ n →
      eval p.decls F.withWorld n e s = Eval.ofExcept (p.decls.constRun c.name) s) ∧
    ∀ k, p.decls.constRun c.name = .error (.panic k) → k = .overflow

section

variable {p : Program}

/-- A read of a value parameter, replaced by a constant, gives it from every state. -/
theorem eval_valueOf (D : Decls) {α : Type} (F : Frames α) (n : Nat) (v : ValueArg) (υ : Ty)
    (s : α × World) :
    eval D F.withWorld (n + 1) (.op (.valueOf (.value v) υ) []) s = .done v.value s := by
  cases v <;> rfl

/-- Of parameters with distinct names, two of one name are one. -/
private theorem eq_of_name_nodup : ∀ {ps : List TypeParam}, (ps.map TypeParam.name).Nodup →
    ∀ {a b : TypeParam}, a ∈ ps → b ∈ ps → a.name = b.name → a = b
  | [], _, _, _, h, _, _ => nomatch h
  | p :: ps, hnd, a, b, ha, hb, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (h ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (h ▸ List.mem_map_of_mem ha') hnd.1
    · exact eq_of_name_nodup hnd.2 ha' hb' h

/-- An impl's parameters, at the constructor's, have the constructor's kinds, so the arguments that
the constructor takes the impl's parameters take. -/
theorem argsKinded_of_params {D : Decls} {ps : List TypeParam} (hnd : (ps.map TypeParam.name).Nodup) :
    ∀ {is qs : List TypeParam}, (∀ q ∈ is, q ∈ ps) →
      argsKinded D ps qs (is.map fun q => .param q.name) = true →
      ∀ {as : List Ty}, argsKinded D [] qs as = true → argsKinded D [] is as = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, h, _, _ => by simp [argsKinded] at h
  | _ :: _, [], _, h, _, _ => by simp [argsKinded] at h
  | _ :: _, _ :: _, _, _, [], h => by simp [argsKinded] at h
  | i :: is, q :: qs, hin, h, a :: as, ha => by
    rw [List.map_cons, argsKinded_cons, Bool.and_eq_true] at h
    rw [argsKinded_cons, Bool.and_eq_true] at ha ⊢
    refine ⟨?_, argsKinded_of_params hnd (fun q hq => hin q (List.mem_cons_of_mem _ hq)) h.2 ha.2⟩
    -- The parameters in scope have distinct names, so the one of `i`'s name is `i`.
    have key : ∀ q' ∈ ps, q'.name = i.name → q' = i := fun q' hq' hn =>
      eq_of_name_nodup hnd hq' (hin i List.mem_cons_self) hn
    have hv : i.value = q.value := by
      have h₁ := h.1
      unfold TypeParam.takesKinded at h₁
      cases hqv : q.value with
      | none =>
        simp only [hqv, Ty.kinded, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h₁
        obtain ⟨q', hq', hn, hv⟩ := h₁
        rw [← key q' hq' hn, hv]
      | some υ =>
        simp only [hqv, Ty.valueOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h₁
        obtain ⟨q', hq', hn, hv⟩ := h₁
        rw [← key q' hq' hn, hv]
    simpa only [TypeParam.takesKinded, hv] using ha.1

/-- What a function of a program writes is made of types, with its parameters in scope. -/
theorem Program.ValueParams.fn (h : p.ValueParams) {d : FnDecl} (hd : d ∈ p.decls.fns) {w : Written}
    (hw : w ∈ d.written) : w.kinded p.decls d.typeParams = true :=
  h.kinded (d.typeParams, w)
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, List.mem_map_of_mem hw⟩))

/-- A trait impl's type is one, with the impl's parameters in scope. -/
theorem Program.ValueParams.selfType (h : p.ValueParams) {i : TraitImpl} (hi : i ∈ p.decls.traitImpls) :
    i.selfType.kinded p.decls i.typeParams = true := by
  refine h.kinded (i.typeParams, .type i.selfType) ?_
  simp only [Decls.written, List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨i, hi, by simp⟩))))

/-- An impl of a trait, for a type whose arguments its constructor takes, takes them. -/
theorem Program.ValueParams.implArgs (h : p.ValueParams) (hD : p.decls.WellFormed) {i : TraitImpl}
    (hi : i ∈ p.decls.traitImpls) (hnd : (i.typeParams.map TypeParam.name).Nodup) {τ : Ty}
    (hh : τ.head? = some i.type) (hτ : τ.kinded p.decls [] = true) :
    argsKinded p.decls [] i.typeParams τ.args = true := by
  have hs := h.selfType hi
  obtain ⟨-, -, -, -, hlen, -, -⟩ := hD.traitImpls i hi
  have hnil : ∀ k, i.type = k → p.decls.arity k = 0 → τ.args = [] →
      argsKinded p.decls [] i.typeParams τ.args = true := fun k hk ha hn => by
    rw [hk, ha] at hlen
    rw [List.length_eq_zero_iff.1 hlen, hn, argsKinded]
  cases τ <;> simp only [Ty.head?, reduceCtorEq, Option.some.injEq] at hh
  case record R args =>
    simp only [TraitImpl.selfType, ← hh, Head.at, Ty.kinded] at hs
    simp only [Ty.kinded] at hτ
    cases hr : p.decls.record? R with
    | none => simp [hr] at hs
    | some r =>
      rw [hr] at hs hτ
      exact argsKinded_of_params hnd (fun _ h => h) hs hτ
  case variant T args =>
    simp only [TraitImpl.selfType, ← hh, Head.at, Ty.kinded] at hs
    simp only [Ty.kinded] at hτ
    cases ht : p.decls.variant? T with
    | none => simp [ht] at hs
    | some t =>
      rw [ht] at hs hτ
      exact argsKinded_of_params hnd (fun _ h => h) hs hτ
  all_goals exact hnil _ hh.symm rfl rfl

/-- What code made of types names is a function of the program, at arguments that its parameters
take and at rows whose error types are types. -/
theorem Decls.Names.kinded (h : p.ValueParams) (hD : p.decls.WellFormed) {ws : List Written}
    (hw : ∀ w ∈ ws, w.kinded p.decls [] = true) {d : FnDecl} {τs : List Ty} {ρs : List Row}
    (hn : p.decls.Names ws d τs ρs) :
    d ∈ p.decls.fns ∧ argsKinded p.decls [] d.typeParams τs = true ∧
      ρs.all (Row.kinded p.decls) = true := by
  cases hn with
  | uses hu hf =>
    have := hw _ hu
    simp only [Written.kinded, hf, Bool.and_eq_true] at this
    exact ⟨Decls.mem_of_fn? hf, this⟩
  | @method t m τ k i _ hu hh hi hd _ =>
    have him := List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hmem : d ∈ p.decls.fns :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨i, him, hd⟩)
    -- The member is the function that its trait's method of its name finds.
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    obtain ⟨tr, htr, hm⟩ := hD.implMembers i him d₀ hd₀
    obtain ⟨⟨m', σ⟩, hmσ, hm'⟩ := List.mem_map.1 hm
    simp only at hm'
    subst hm'
    obtain ⟨σ', hl⟩ : ∃ σ', tr.methods.lookup d₀.name = some σ' := by
      cases hl : tr.methods.lookup d₀.name with
      | some σ' => exact ⟨σ', rfl⟩
      | none =>
        have := List.lookup_eq_none_iff.1 hl _ hmσ
        simp at this
    obtain ⟨d', -, hf', htp, -, -⟩ := hD.implFn htr hl hi
    have hf := hD.fn?_of_mem hmem
    rw [show (d₀.within i.typeParams (implQualifier i.trait i.type)).name =
      implName i.trait i.type d₀.name from rfl, hf'] at hf
    cases hf
    refine ⟨hmem, ?_, rfl⟩
    rw [htp]
    exact h.implArgs hD him (htp ▸ hD.typeParams _ hmem) hh (hw _ hu)

/-- An instance of a function of the program, at arguments that its parameters take, is made of
types. -/
theorem Program.ValueParams.instance (h : p.ValueParams) (hD : p.decls.WellFormed) {d : FnDecl}
    (hd : d ∈ p.decls.fns) {τs : List Ty} {ρs : List Row}
    (hτs : argsKinded p.decls [] d.typeParams τs = true)
    (hρs : ρs.all (Row.kinded p.decls) = true) :
    (d.type.substTys (d.typeArgs τs)).kinded p.decls [] = true ∧
      ∀ w ∈ (d.instance τs ρs).written, w.kinded p.decls [] = true := by
  have hs : (d.typeArgs τs).Kinded p.decls d.typeParams [] :=
    TySubst.kinded_zip (hD.typeParams d hd) hτs
  refine ⟨Ty.kinded_substTys hs _ (h.fn hd (w := .type d.type) List.mem_cons_self), fun w hw => ?_⟩
  rw [FnDecl.instance, Expr.written_substRows, Expr.written_substTys] at hw
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw'
  exact Written.kinded_substRows (RowSubst.kinded_zip hρs) _ (Written.kinded_substTys hs _
    (h.fn hd (List.mem_cons_of_mem _ (List.mem_append_right _ hw₀))))

/-- **Value parameters**: the checks keep their promises. -/
theorem Program.ValueParams.kept (h : p.ValueParams) (hD : p.decls.WellFormed) :
    p.ValueParamsKept where
  reads hv := by
    cases hv with
    | @function _ _ _ _ d _ hf hfit _ _ =>
      refine ⟨d, hf, fun q hq υ hυ => ?_⟩
      obtain ⟨a, hl, -⟩ := hfit.covers q hq
      have ha := hfit.args q hq a hl
      simp only [TypeParam.takes, hυ] at ha
      obtain ⟨v, rfl, ht, hfv⟩ := Ty.valueOf_nil ha
      refine ⟨v, ht, hfv, hl, fun F n θ s => ?_⟩
      simp only [Expr.substTys, Op.substTys, Ty.substTys, hl, Option.getD_some, substExprTys,
        Expr.substRows, substExprRows]
      exact eval_valueOf _ F n v υ s
  instances d τs ρs hr := by
    have key : d ∈ p.decls.fns ∧ argsKinded p.decls [] d.typeParams τs = true ∧
        ρs.all (Row.kinded p.decls) = true := by
      induction hr with
      | main hn => exact hn.kinded h hD h.main.1
      | body _ hn ih => exact hn.kinded h hD (h.instance hD ih.1 ih.2.1 ih.2.2).2
    exact ⟨key.2.1, h.instance hD key.1 key.2.1 key.2.2⟩
  determined d hd _ _ he q hq hv := Ty.args_of_substTys_eq d.type he q.name (h.determined d hd q hq hv)
  equal ps hps _ _ he := Ty.eq_of_values (h.distinct ps hps) (fun q hq υ hυ => by
    have := h.valueTypes ps hps q hq
    simpa [TypeParam.valueTyped, hυ] using this) _ _ he
  constants _ hc hυ := hD.constArg hc hυ
  constReads _ hc :=
    have ⟨e, he, _, hr, ho⟩ := hD.const_eval hc
    ⟨e, he, hr, ho⟩

end

end Stilt
