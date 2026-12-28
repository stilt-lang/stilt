import Stilt.Typing

/-!
# Declarations that differ only in the bodies of functions

`Shell D D'` says that two programs declare the same, but for what the bodies of their functions are.
Each side condition of the typing rules is about the types, the traits, the impls and the signatures
that a program declares, never about a body, so it holds of one exactly when it holds of the other.
A folding of staged code changes bodies alone (`Shell.mapBody`), and `Stilt.Staging.ShellTyped` uses
this to type the folded program at its own declarations.
-/

namespace Stilt.Staging

/-- Two declarations of the same types, traits, effects, constants, impls and signatures. -/
structure Shell (D D' : Decls) : Prop where
  records : D'.records = D.records
  variants : D'.variants = D.variants
  traits : D'.traits = D.traits
  effects : D'.effects = D.effects
  consts : D'.consts = D.consts
  impls : ∀ T h, (D'.traitImpl? T h).map (fun i => (i.typeParams, i.args)) =
    (D.traitImpl? T h).map fun i => (i.typeParams, i.args)
  fns : ∀ f, (D'.fn? f).map (fun d => { d with body := .unit }) =
    (D.fn? f).map fun d => { d with body := .unit }

namespace Shell

variable {D D' : Decls}

theorem symm (h : Shell D D') : Shell D' D :=
  ⟨h.records.symm, h.variants.symm, h.traits.symm, h.effects.symm, h.consts.symm,
    fun T g => (h.impls T g).symm, fun f => (h.fns f).symm⟩

theorem record? (h : Shell D D') (R : Name) : D'.record? R = D.record? R := by
  unfold Decls.record?; rw [h.records]

theorem variant? (h : Shell D D') (T : Name) : D'.variant? T = D.variant? T := by
  unfold Decls.variant?; rw [h.variants]

theorem trait? (h : Shell D D') (T : Name) : D'.trait? T = D.trait? T := by
  unfold Decls.trait?; rw [h.traits]

theorem effect? (h : Shell D D') (E : Name) : D'.effect? E = D.effect? E := by
  unfold Decls.effect?; rw [h.effects]

theorem operation? (h : Shell D D') (op : Operation) : D'.operation? op = D.operation? op := by
  unfold Decls.operation?; rw [h.effect?]

theorem const? (h : Shell D D') (C : Name) : D'.const? C = D.const? C := by
  unfold Decls.const?; rw [h.consts]

/-- An impl of one has a counterpart in the other, for the same types with the same arguments. -/
theorem impl? (h : Shell D D') {T : Name} {g : Head} {i : TraitImpl} (hi : D.traitImpl? T g = some i) :
    ∃ i', D'.traitImpl? T g = some i' ∧ i'.typeParams = i.typeParams ∧ i'.args = i.args := by
  have := h.impls T g
  rw [hi, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨i', hi', he⟩ := this
  rw [Prod.mk.injEq] at he
  exact ⟨i', hi', he.1, he.2⟩

theorem impl_isSome (h : Shell D D') (T : Name) (g : Head) : (D'.traitImpl? T g).isSome = (D.traitImpl? T g).isSome := by
  simpa using congrArg Option.isSome (h.impls T g)

theorem impl_isNone (h : Shell D D') (T : Name) (g : Head) : (D'.traitImpl? T g).isNone = (D.traitImpl? T g).isNone := by
  simpa using congrArg Option.isNone (h.impls T g)

/-- A function of one has a counterpart in the other, with the same signature. -/
theorem fn? (h : Shell D D') {f : Name} {d : FnDecl} (hd : D.fn? f = some d) :
    ∃ b, D'.fn? f = some { d with body := b } := by
  have := h.fns f
  rw [hd, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨d', hd', he⟩ := this
  refine ⟨d'.body, hd'.trans (congrArg some ?_)⟩
  cases d; cases d'
  simp_all

/-! ## What the typing rules ask of the declarations -/

theorem inhabited (h : Shell D D') {τ : Ty} (hτ : Ty.Inhabited D τ) : Ty.Inhabited D' τ := by
  induction hτ with
  | int k => exact .int k
  | float k => exact .float k
  | bool => exact .bool
  | str => exact .str
  | unit => exact .unit
  | list τ => exact .list τ
  | map κ τ => exact .map κ τ
  | set τ => exact .set τ
  | view τ => exact .view τ
  | shared τ => exact .shared τ
  | param p => exact .param p
  | fn ps r ρ => exact .fn ps r ρ
  | tuple _ ih => exact .tuple ih
  | record hr hl _ ih => exact .record (h.record? _ ▸ hr) hl ih
  | variant ht hl hc _ ih => exact .variant (h.variant? _ ▸ ht) hl hc ih

theorem exhaustive (h : Shell D D') {P : Rows} {τs : List Ty} (hP : Exhaustive D P τs) : Exhaustive D' P τs := by
  induction hP with
  | done h => exact .done h
  | empty hn => exact .empty fun hi => hn (h.symm.inhabited hi)
  | default _ ih => exact .default ih
  | bool _ _ ih₁ ih₂ => exact .bool ih₁ ih₂
  | unit _ ih => exact .unit ih
  | tuple _ ih => exact .tuple ih
  | record hr hl _ ih => exact .record (h.record? _ ▸ hr) hl ih
  | variant ht hl _ ih => exact .variant (h.variant? _ ▸ ht) hl ih
  | list m _ _ ih₁ ih₂ => exact .list m ih₁ ih₂

theorem key (h : Shell D D') {κ : Ty} (hκ : D.Key κ) : D'.Key κ := by
  obtain ⟨S, hS, hstep⟩ := hκ
  refine ⟨S, hS, fun τ hτ => ?_⟩
  have := hstep τ hτ
  cases τ <;> first | exact this | simpa only [Decls.KeyStep, h.impl_isNone, h.record?, h.variant?] using this

theorem structuralAt (h : Shell D D') (t : PreludeTrait) (g : Head) : D'.structuralAt t g = D.structuralAt t g := by
  simp only [Decls.structuralAt, h.impl_isNone]

theorem implStep (h : Shell D D') {s : RowScope} {t : PreludeTrait} {S : Ty → Prop} {τ : Ty}
    (hτ : D.ImplStep s t S τ) : D'.ImplStep s t S τ := by
  cases τ <;> first | exact hτ | simpa only [Decls.ImplStep, h.structuralAt, h.record?, h.variant?] using hτ | skip
  all_goals cases t <;> first | exact hτ | exact ⟨hτ.1, h.key hτ.2.1, hτ.2.2⟩ | exact ⟨hτ.1, h.key hτ.2⟩

theorem implements (h : Shell D D') {s : RowScope} {t : PreludeTrait} {τ : Ty} (hτ : D.Implements s t τ) :
    D'.Implements s t τ := by
  obtain ⟨S, hS, hstep⟩ := hτ
  exact ⟨S, hS, fun σ hσ => h.implStep (hstep σ hσ)⟩

theorem keysIn (h : Shell D D') {o : Op} {τs : List Ty} {τ : Ty} (hk : o.KeysIn D τs τ) : o.KeysIn D' τs τ :=
  fun κ hκ => h.key (hk κ hκ)

theorem boundsIn (h : Shell D D') {s : RowScope} {o : Op} {τs : List Ty} (hb : o.BoundsIn D s τs) :
    o.BoundsIn D' s τs :=
  ⟨fun p hp => h.implements (hb.1 p hp), hb.2⟩

theorem satisfies (h : Shell D D') {s : RowScope} {τ : Ty} {B : Name} (hτ : Satisfies D s τ B) :
    Satisfies D' s τ B := by
  induction hτ with
  | param hp hB => exact .param hp hB
  | impl hn hh hi hl hv ht _ ih =>
    obtain ⟨i', hi', hp, -⟩ := h.impl? hi
    exact .impl hn hh hi' (hp ▸ hl) hv (hp ▸ ht) (hp ▸ ih)
  | prelude ht hi => exact .prelude ht (h.implements hi)

theorem typeArgs_eq {i i' : TraitImpl} (hp : i'.typeParams = i.typeParams) (τs : List Ty) :
    i'.typeArgs τs = i.typeArgs τs := by
  simp only [TraitImpl.typeArgs, hp]

theorem traitArgs (h : Shell D D') {s : RowScope} {τ : Ty} {B : Name} {args : List Ty}
    (ha : TraitArgs D s τ B args) : TraitArgs D' s τ B args := by
  rcases ha with ha | ⟨g, i, hh, hi, hl, ha⟩
  · exact .inl ha
  · obtain ⟨i', hi', hp, hargs⟩ := h.impl? hi
    exact .inr ⟨g, i', hh, hi', hp ▸ hl, by rw [hargs, typeArgs_eq hp]; exact ha⟩

theorem methodAt (h : Shell D D') {s : RowScope} {τ : Ty} {Tr : Name} {args : List Ty}
    (ha : MethodAt D s τ Tr args) : MethodAt D' s τ Tr args := by
  rcases ha with ha | ⟨g, i, hh, hi, ⟨hl, hv, hb, ht⟩, ha⟩
  · exact .inl (by simpa only [h.trait?] using ha)
  · obtain ⟨i', hi', hp, hargs⟩ := h.impl? hi
    refine .inr ⟨g, i', hh, hi', ⟨hp ▸ hl, hv, ?_, hp ▸ ht⟩, by rw [hargs, typeArgs_eq hp]; exact ha⟩
    rw [hp]
    exact fun pa hpa B hB => h.satisfies (hb pa hpa B hB)

theorem fieldOf (h : Shell D D') {s : RowScope} {τ : Ty} {f : Name} {T : Ty} (hf : FieldOf D s τ f T) :
    FieldOf D' s τ f T := by
  simpa only [FieldOf, h.record?] using hf

theorem typeArgsFit (h : Shell D D') {s : RowScope} {ps : List TypeParam} {τs : List Ty}
    (hf : TypeArgsFit D s ps τs) : TypeArgsFit D' s ps τs :=
  Forall₂.imp (fun ⟨hc, hw, hb, hfs, ht⟩ => ⟨hc, hw, fun B hB => ⟨h.satisfies (hb B hB).1,
    fun args ha => ⟨((hb B hB).2 args ha).1, h.traitArgs ((hb B hB).2 args ha).2⟩⟩,
    fun fT hfT => ⟨(hfs fT hfT).1, h.fieldOf (hfs fT hfT).2⟩, ht⟩) hf

/-! ## Patterns -/

theorem irrefutable (h : Shell D D') {p : Pattern} (hp : p.Irrefutable D) : p.Irrefutable D' := by
  induction hp with
  | wild => exact .wild
  | bind => exact .bind
  | unit => exact .unit
  | tuple _ ih => exact .tuple ih
  | record _ ih => exact .record ih
  | variant ht hl _ ih => exact .variant (h.variant? _ ▸ ht) hl ih
  | rest hr => exact .rest hr
  | orLeft _ ih => exact .orLeft ih
  | orRight _ ih => exact .orRight ih

theorem eqWritten (h : Shell D D') : D'.eqWritten = D.eqWritten := by
  funext σ
  unfold Decls.eqWritten
  cases σ.head? with
  | none => rfl
  | some g => exact h.impl_isSome _ g

mutual

theorem holdsStep (h : Shell D D') (p : Ty → Bool) (reads : List Name → Name → Nat → Bool)
    (step : List Name → Ty → Bool) (seen : List Name) :
    ∀ τ : Ty, D'.holdsStep p reads step seen τ = D.holdsStep p reads step seen τ
  | .list e | .set e | .view e | .shared e => by simp only [Decls.holdsStep, holdsStep h p reads step seen e]
  | .map κ σ => by simp only [Decls.holdsStep, holdsStep h p reads step seen κ, holdsStep h p reads step seen σ]
  | .tuple τs => by simp only [Decls.holdsStep, holdsSteps h p reads step seen _ _ τs]
  | .record R args => by simp only [Decls.holdsStep, holdsSteps h p reads step seen _ _ args, h.record?]
  | .variant T args => by simp only [Decls.holdsStep, holdsSteps h p reads step seen _ _ args, h.variant?]
  | .int _ | .float _ | .bool | .str | .unit | .never | .fn .. | .param _ | .value _ => by
    simp only [Decls.holdsStep]

theorem holdsSteps (h : Shell D D') (p : Ty → Bool) (reads : List Name → Name → Nat → Bool)
    (step : List Name → Ty → Bool) (seen : List Name) (read : Nat → Bool) (i : Nat) :
    ∀ τs : List Ty, D'.holdsSteps p reads step seen read i τs = D.holdsSteps p reads step seen read i τs
  | [] => rfl
  | τ :: τs => by
    simp only [Decls.holdsSteps, holdsStep h p reads step seen τ, holdsSteps h p reads step seen read (i + 1) τs]

end

theorem holdsIn (h : Shell D D') (p : Ty → Bool) (reads : List Name → Name → Nat → Bool) :
    ∀ n, D'.holdsIn p reads n = D.holdsIn p reads n
  | 0 => by funext _ _; rfl
  | n + 1 => by
    funext seen τ
    simp only [Decls.holdsIn, holdsIn h p reads n]
    exact h.holdsStep p reads _ seen τ

theorem holds (h : Shell D D') : D'.holds = D.holds := by
  funext p τ
  unfold Decls.holds
  rw [h.holdsIn, h.records, h.variants]

theorem eqNotWritten (h : Shell D D') {τ : Ty} (hτ : D.EqNotWritten τ) : D'.EqNotWritten τ := by
  unfold Decls.EqNotWritten at *
  rw [h.holds, h.eqWritten]
  exact hτ

theorem constPattern (h : Shell D D') (C : Name) : D'.constPattern C = D.constPattern C := by
  unfold Decls.constPattern
  rw [h.consts]

mutual

theorem patFits (h : Shell D D') : ∀ {p : Pattern} {τ : Ty} {σs : List Ty}, PatFits D p τ σs → PatFits D' p τ σs
  | _, _, _, .wild => .wild
  | _, _, _, .bind => .bind
  | _, _, _, .int hk => .int hk
  | _, _, _, .bool => .bool
  | _, _, _, .str => .str
  | _, _, _, .unit => .unit
  | _, _, _, .tuple hps => .tuple (patsFit h hps)
  | _, _, _, .record hr hl hn hps => .record (h.record? _ ▸ hr) hl hn (fieldPatsFit h hps)
  | _, _, _, .variant ht hl hc hps => .variant (h.variant? _ ▸ ht) hl hc (patsFit h hps)
  | _, _, _, .or hp hq hb => .or (patFits h hp) (patFits h hq) hb
  | _, _, _, .list hps => .list (patsFit h hps)
  | _, _, _, .const hc ht he hp hv =>
    .const (h.const? _ ▸ hc) ht (h.eqNotWritten he) (h.constPattern _ ▸ hp) (patFits h hv)

theorem patsFit (h : Shell D D') : ∀ {ps : List Pattern} {τs σs : List Ty}, PatsFit D ps τs σs → PatsFit D' ps τs σs
  | _, _, _, .nil => .nil
  | _, _, _, .cons hp hps => .cons (patFits h hp) (patsFit h hps)

theorem fieldPatsFit (h : Shell D D') : ∀ {fs : List (Name × Ty)} {ps : List (Name × Pattern)} {σs : List Ty},
    FieldPatsFit D fs ps σs → FieldPatsFit D' fs ps σs
  | _, _, _, .nil => .nil
  | _, _, _, .cons hl hp hps => .cons hl (patFits h hp) (fieldPatsFit h hps)

end

/-! ## Forms -/

theorem isOption (h : Shell D D') {T : Name} (hT : D.IsOption T) : D'.IsOption T := by
  simpa only [Decls.IsOption, h.variant?] using hT

theorem isIter (h : Shell D D') {T : Name} (hT : D.IsIter T) : D'.IsIter T := by
  simpa only [Decls.IsIter, h.record?] using hT

theorem isTask (h : Shell D D') {T : Name} (hT : D.IsTask T) : D'.IsTask T := by
  simpa only [Decls.IsTask, h.record?] using hT

theorem isScope (h : Shell D D') {T : Name} (hT : D.IsScope T) : D'.IsScope T := by
  simpa only [Decls.IsScope, h.record?] using hT

theorem isLazy (h : Shell D D') {T : Name} (hT : D.IsLazy T) : D'.IsLazy T := by
  simpa only [Decls.IsLazy, h.record?] using hT

end Shell

/-- The functions of `std` that the forms of iterators and of `par.fold` call keep their bodies, those
declared for one use's types too. The rules of those forms name these functions as `std` writes
them, and none holds an annotation. -/
structure KeepsStd (D D' : Decls) : Prop where
  iters : ∀ f : IterFn, D.fn? f.name = some f.decl → D'.fn? f.name = some f.decl
  tree : D.fn? foldTreeName = some FnDecl.foldTree → D'.fn? foldTreeName = some FnDecl.foldTree
  treeAt : ∀ F T, D.fn? F = some (FnDecl.foldTreeAt F T) → D'.fn? F = some (FnDecl.foldTreeAt F T)
  foldAt : ∀ F T A ρ, D.fn? F = some (FnDecl.iterFoldAt F T A ρ) →
    D'.fn? F = some (FnDecl.iterFoldAt F T A ρ)

theorem Shell.taskForm {D D' : Decls} (h : Shell D D') (hs : KeepsStd D D') {k : Form} {m : Expr} {τ : Ty}
    (ht : TaskForm D k m τ) : TaskForm D' k m τ := by
  cases ht with
  | spawn hT hρ hr => exact .spawn (h.isTask hT) hρ hr
  | await hT => exact .await (h.isTask hT)
  | scope hS => exact .scope (h.isScope hS)
  | scopeSpawn hS hT hρ => exact .scopeSpawn (h.isScope hS) (h.isTask hT) hρ
  | async => exact .async
  | lazyNew hL => exact .lazyNew (h.isLazy hL)
  | lazyGet hL => exact .lazyGet (h.isLazy hL)
  | parMap => exact .parMap
  | parEach hP => exact .parEach hP
  | parBoth => exact .parBoth
  | parFold hf => exact .parFold (hs.tree hf)
  | parFoldAt hf => exact .parFoldAt (hs.treeAt _ _ hf)
  | iter hi =>
    cases hi with
    | call hI hO hf => exact .iter (.call (h.isIter hI) (h.isOption hO) (hs.iters _ hf))
    | foldAt hI hO hf => exact .iter (.foldAt (h.isIter hI) (h.isOption hO) (hs.foldAt _ _ _ _ hf))
  | traitConst hn hc => exact .traitConst (h.const? _ ▸ hn) hc

end Stilt.Staging
