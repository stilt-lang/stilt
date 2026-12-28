import Stilt.Inference.Fields
import Stilt.Inference.Patterns

/-!
# Inference

`infer` reads a body in evaluation order, each expression checked against its expected type where
its context gives one (types.expected-types), and gives the type of each and the expression of the
calculus that it stands for once every unknown is decided.
-/

namespace Stilt.Inference

/-- An expression of the calculus, for each instantiation of the unknowns, and its type. -/
structure Out where
  expr : TySubst → Expr
  type : Ty

/-- Expressions of the calculus and their types. -/
structure Outs where
  exprs : TySubst → List Expr
  types : List Ty

/-- The expected types of the parts of an expression expected to have a type: none where it has
another shape, whose mismatch is then found at the whole expression. -/
def parts? (h : Option Ty) (of : Ty → Option (List Ty)) : M (List Ty) :=
  match h with
  | none => pure []
  | some τ => do pure ((of (← resolve τ)).getD [])

/-- The element types of a tuple type of `n` elements. -/
def elems (n : Nat) : Ty → Option (List Ty)
  | .tuple τs => if τs.length = n then some τs else none
  | _ => none

/-- The parameter types and result of a function type of `n` parameters. -/
def signature (n : Nat) : Ty → Option (List Ty)
  | .fn ps r _ => if ps.length = n then some (ps.map Prod.snd ++ [r]) else none
  | _ => none

/-- Makes types equal, two by two, as far as both lists go. -/
def sames (t : Term) : List Ty → List Ty → M Unit
  | τ :: τs, σ :: σs => do same t τ σ; sames t τs σs
  | _, _ => pure ()

/-- Makes each parameter's type its annotation, where it has one
(expressions.closure-parameter-types). -/
def annotate (t : Term) : List (Name × Option Ty) → List Ty → M Unit
  | (_, some τ) :: ps, σ :: σs => do same t τ σ; annotate t ps σs
  | (_, none) :: ps, _ :: σs => annotate t ps σs
  | _, _ => pure ()

/-- The parameters of a closure at the types that inference gives them. -/
def closureParams (ps : List (Name × Option Ty)) (τs : List Ty) : List Param :=
  (ps.map Prod.fst).zipWith (fun x τ => ⟨.let, x, τ, none⟩) τs

/-- The parameter types, the result and the row of a function that is called with `n` arguments.
A function whose type isn't known yet is one of that many `let` parameters, of the row `row`, and
the unknowns for their types are the ones that its own became. -/
def callee (t : Term) (n : Nat) (row : Row) (τ : Ty) : M (List (Mode × Ty) × Ty × Row) := do
  let σ ← resolve τ
  match σ, ← kindOf σ with
  | .fn ps r ρ, _ => if ps.length = n ∧ ∀ p ∈ ps, p.1 = .let then pure (ps, r, ρ) else fail (.wrong t)
  | .param x, some .any => do
    let o ← originOf x
    let τs ← freshes o n
    let r ← fresh o .any
    same t σ (.fn (τs.map (.let, ·)) r row)
    pure (τs.map (.let, ·), r, row)
  | _, _ => fail (.wrong t)

/-- The expected type of the branch after one of type `τ`: the expected type of the `if`, or the
first type of a branch that isn't `Never` (expressions.if). -/
def common (h : Option Ty) (τ : Ty) : M (Option Ty) :=
  match h with
  | some σ => pure (some σ)
  | none => do if (← resolve τ) = .never then pure none else pure (some τ)

/-- An expression's type checked against its expected type, where there is one. -/
def finish (t : Term) (h : Option Ty) (o : Out) : M Out :=
  match h with
  | none => pure o
  | some τ => do fits t τ o.type; pure ⟨o.expr, τ⟩

/-- The arms of a match, for each instantiation of the unknowns, and their type, where one isn't
`Never`. -/
structure ArmsOut where
  arms : TySubst → List Arm
  type : Option Ty

/-- The parameter type and the result of the function type `fn(T) -> U` that a key path needs
(expressions.key-paths). -/
def keyParts : Ty → Option (List Ty)
  | .fn [(.let, τ)] r _ => some [τ, r]
  | _ => none

/-- Infers a closure's type, where `body` infers its body at the types of its parameters and its
result. -/
def closureOf (scope : RowScope) (h : Option Ty) (p q : Nat) (ps : List (Name × Option Ty)) (row : Row)
    (b : Term) (body : List Ty → Ty → M Out) : M Out :=
  if (ps.map Prod.fst).Nodup then do
    let τs ← freshes p ps.length
    let r ← fresh q .any
    let hs ← parts? h (signature ps.length)
    sames (.closure p q ps row b) hs (τs ++ [r])
    annotate (.closure p q ps row b) ps τs
    let o ← body τs r
    let σ := Ty.fn ((closureParams ps τs).map Param.sig) r row
    later fun _ ρ => (σ.substTys ρ).WellFormed scope
    finish (.closure p q ps row b) h
      ⟨fun ρ => .closure ((closureParams ps τs).map (Param.substTys ρ)) (r.substTys ρ) row (o.expr ρ), σ⟩
  else fail (.wrong (.closure p q ps row b))

/-- What a closure's body may do. -/
def bodyFx (row : Row) (fx : TySubst → Effects) (r : Ty) : TySubst → Effects :=
  fun ρ => ⟨row, (fx ρ).marked, false, r.substTys ρ, false, false⟩

/-- A place, for each instantiation of the unknowns, and its type. -/
structure PlaceOut where
  place : TySubst → Place
  type : Ty

/-- The place `P` followed by one more projection. -/
def follow (P : Place) (q : Projection) : Place := ⟨P.root, P.path ++ [q]⟩

/-- An operation that takes operands of the types `τs` and gives a `τ`. -/
def OpFits (D : Decls) (scope : RowScope) (o : Op) (τs : List Ty) (τ : Ty) : Prop :=
  o.Sig τs τ ∧ o.KeysIn D τs τ ∧ o.BoundsIn D scope τs ∧ o.io = false

variable (Sg : Sigs) (scope : RowScope) (strict : Bool)

mutual

/-- Infers the type of an expression where the context `Γ` and the effects `fx` hold, checked
against its expected type `h` where there is one. -/
def infer (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty) : Term → M Out
  | .var x => match Γ.lookup x with
    | some b => finish (.var x) h ⟨fun _ => .var x, b.type⟩
    | none => fail (.wrong (.var x))
  | .lit p l => do
    let τ ← fresh p l.kind
    later fun _ ρ => l.Fits (τ.substTys ρ)
    finish (.lit p l) h ⟨fun ρ => l.expr (τ.substTys ρ), τ⟩
  | .const c => finish (.const c) h ⟨fun _ => c.expr, c.type⟩
  | .list p .nil => do
    let τ ← fresh p .any
    later fun _ ρ => (τ.substTys ρ).WellFormed scope
    finish (.list p .nil) h ⟨fun ρ => .list (τ.substTys ρ) [], .list τ⟩
  | .list p (.cons e es) => do
    let hs ← parts? h fun | .list τ => some [τ] | _ => none
    let o ← infer Γ fx hs.head? e
    later fun _ ρ => (o.type.substTys ρ).WellFormed scope
    let os ← inferAll Γ fx (List.replicate es.length o.type) es
    finish (.list p (.cons e es)) h
      ⟨fun ρ => .list (o.type.substTys ρ) (o.expr ρ :: os.exprs ρ), .list o.type⟩
  | .tuple es => do
    let hs ← parts? h (elems es.length)
    let os ← inferAll Γ fx hs es
    later fun _ _ => os.types ≠ []
    finish (.tuple es) h ⟨fun ρ => .op .tuple (os.exprs ρ), .tuple os.types⟩
  | .use p f => match Sg.fn f with
    | some ⟨ps, [], τ⟩ => do
      let τs ← freshes p ps.length
      let σ := τ.substTys ((ps.map TypeParam.name).zip τs)
      later fun D ρ => TypeArgsFit D scope ps (τs.map (Ty.substTys ρ)) ∧ (σ.substTys ρ).WellFormed scope
      finish (.use p f) h ⟨fun ρ => .fnRef f (τs.map (Ty.substTys ρ)) [], σ⟩
    | _ => fail (.wrong (.use p f))
  | .variant p T C es => match Sg.variant T with
    | some t => do
      let τs ← freshes p t.typeParams.length
      later fun _ ρ => ∀ τ ∈ τs, (τ.substTys ρ).WellFormed scope
      match (t.ctorsAt τs).lookup C with
      | some σs =>
        if σs.length = es.length then do
          let os ← inferAll Γ fx σs es
          finish (.variant p T C es) h
            ⟨fun ρ => .variant T (τs.map (Ty.substTys ρ)) C (os.exprs ρ), .variant T τs⟩
        else fail (.wrong (.variant p T C es))
      | none => fail (.wrong (.variant p T C es))
    | none => fail (.wrong (.variant p T C es))
  | .record p R fs es => match Sg.record R with
    | some r =>
      if fs.Perm (r.fields.map Prod.fst) ∧ fs.length = es.length then do
        let τs ← freshes p r.typeParams.length
        later fun _ ρ => ∀ τ ∈ τs, (τ.substTys ρ).WellFormed scope
        match fieldTypes (r.fieldsAt τs) fs with
        | some σs => do
          let os ← inferAll Γ fx σs es
          finish (.record p R fs es) h
            ⟨fun ρ => .record R (τs.map (Ty.substTys ρ)) (fs.zip (os.exprs ρ)), .record R τs⟩
        | none => fail (.wrong (.record p R fs es))
      else fail (.wrong (.record p R fs es))
    | none => fail (.wrong (.record p R fs es))
  | .closure p q ps row b =>
    closureOf scope h p q ps row b fun τs r =>
      infer (Γ.freeze.params (closureParams ps τs)) (bodyFx row fx r) (some r) b
  | .keyPath p q row x b => do
    if (← parts? h keyParts) = [] then fail (.noFunction (.keyPath p q row x b)) else
      closureOf scope h p q [(x, none)] row b fun τs r =>
        infer (Γ.freeze.params (closureParams [(x, none)] τs)) (bodyFx row fx r) (some r) b
  | .call row f es => do
    let o ← infer Γ fx none f
    let (ps, r, σ) ← callee f es.length row o.type
    let os ← inferAll Γ fx (ps.map Prod.snd) es
    later fun _ ρ => CallAllowed scope (fx ρ) σ
    finish (.call row f es) h ⟨fun ρ => .call (o.expr ρ) ((os.exprs ρ).map .value) (r.substTys ρ), r⟩
  | .bind m x ann e b => do
    let o ← infer Γ fx ann e
    later fun _ ρ => (o.type.substTys ρ).WellFormed scope
    let ob ← infer (Γ.bind x ⟨o.type, m⟩) fx h b
    pure ⟨fun ρ => (if m then Expr.varIn else Expr.letIn) x (o.type.substTys ρ) (o.expr ρ) (ob.expr ρ),
      ob.type⟩
  | .seq a b => do
    let oa ← infer Γ fx (some .unit) a
    let ob ← infer Γ fx h b
    pure ⟨fun ρ => .seq (oa.expr ρ) (ob.expr ρ), ob.type⟩
  | .ite c a b => do
    let oc ← infer Γ fx (some .bool) c
    let oa ← infer Γ fx h a
    let h' ← common h oa.type
    let ob ← infer Γ fx h' b
    later fun _ ρ => (ob.type.substTys ρ).WellFormed scope
    pure ⟨fun ρ => .if (oc.expr ρ) (ob.type.substTys ρ) (oa.expr ρ) (ob.expr ρ), ob.type⟩
  | .«match» p e as => do
    let o ← infer Γ fx none e
    let os ← inferArms Γ fx (.match p e as) p o.type h as
    let τ := os.type.getD .never
    later fun D ρ => (τ.substTys ρ).WellFormed scope ∧ Exhaustive D as.rows [o.type.substTys ρ]
    pure ⟨fun ρ => .match (o.expr ρ) (τ.substTys ρ) (os.arms ρ), τ⟩
  | .binary o a b => do
    let oa ← infer Γ fx none a
    if o.undefinedAt (← resolve oa.type) then fail (.wrong (.binary o a b)) else
    let ob ← infer Γ fx (some oa.type) b
    let op := fun ρ => (o.at? (oa.type.substTys ρ)).getD .not
    later fun D ρ => OpFits D scope (op ρ) [oa.type.substTys ρ, oa.type.substTys ρ]
      ((o.result oa.type).substTys ρ)
    finish (.binary o a b) h ⟨fun ρ => .op (op ρ) [oa.expr ρ, ob.expr ρ], o.result oa.type⟩
  | .field e f => do
    let o ← infer Γ fx none e
    let r ← reads Sg scope strict e f (← resolve o.type)
    finish (.field e f) h ⟨fun ρ => r.expr f ρ (o.expr ρ), r.type⟩
  | .index e i => do
    let o ← infer Γ fx none e
    match ← known strict e o.type with
    | .list τ => do
      let oi ← infer Γ fx (some .i64) i
      finish (.index e i) h ⟨fun ρ => .index (o.expr ρ) (oi.expr ρ), τ⟩
    | _ => fail (.wrong (.index e i))
  | .len e => do
    let o ← infer Γ fx none e
    match ← known strict e o.type with
    | .list _ => finish (.len e) h ⟨fun ρ => .op (.list .len) [o.expr ρ], .i64⟩
    | _ => fail (.wrong (.len e))
  | .push x e => match Γ.lookup x with
    | some ⟨σ, true⟩ => do
      match ← known strict (.var x) σ with
      | .list τ => do
        let o ← infer Γ fx (some τ) e
        finish (.push x e) h
          ⟨fun ρ => .assign ⟨x, []⟩ (.op (.list .push) [.var x, o.expr ρ]), .unit⟩
      | _ => fail (.wrong (.push x e))
    | _ => fail (.wrong (.push x e))
  | .forIn x e b => do
    let o ← infer Γ fx none e
    match ← known strict e o.type with
    | .list τ => do
      let ob ← infer (Γ.bind x ⟨τ, false⟩) (fun ρ => (fx ρ).inLoop) (some .unit) b
      later fun _ ρ => (τ.substTys ρ).WellFormed scope
      finish (.forIn x e b) h ⟨fun ρ => .for x (τ.substTys ρ) (o.expr ρ) (ob.expr ρ), .unit⟩
    | _ => fail (.wrong (.forIn x e b))
  | .range x i a b body => do
    let oa ← infer Γ fx none a
    let ob ← infer Γ fx (some oa.type) b
    let o ← infer (Γ.bind x ⟨oa.type, false⟩) (fun ρ => (fx ρ).inLoop) (some .unit) body
    later fun _ ρ => ∃ k, oa.type.substTys ρ = .int k
    finish (.range x i a b body) h
      ⟨fun ρ => .for x (oa.type.substTys ρ) (.op (.list (.range i)) [oa.expr ρ, ob.expr ρ]) (o.expr ρ), .unit⟩
  | .assign p e => do
    let P ← inferPlace Γ fx p
    let o ← infer Γ fx (some P.type) e
    finish (.assign p e) h ⟨fun ρ => .assign (P.place ρ) (o.expr ρ), .unit⟩
  | .stop => finish .stop h ⟨fun _ => .op (.panic .unreachable) [], .never⟩
  | .hole p => do
    let τ ← fresh p .any
    finish (.hole p) h ⟨fun _ => .op (.panic .hole) [], τ⟩

/-- Infers expressions in order, each checked against the type at its place in `hs`, as far as
`hs` goes. -/
def inferAll (Γ : Ctx) (fx : TySubst → Effects) : List Ty → Terms → M Outs
  | _, .nil => pure ⟨fun _ => [], []⟩
  | hs, .cons e es => do
    let o ← infer Γ fx hs.head? e
    let os ← inferAll Γ fx hs.tail es
    pure ⟨fun ρ => o.expr ρ :: os.exprs ρ, o.type :: os.types⟩

/-- Infers the arms of the match `t`, whose scrutinee has the type `σ`. Each body is checked against
the expected type of the match or, where there is none, against the type of the first body that
isn't `Never` (patterns.arm-types), and each guard against `bool` (patterns.guards). -/
def inferArms (Γ : Ctx) (fx : TySubst → Effects) (t : Term) (p₀ : Nat) (σ : Ty) : Option Ty → Arms → M ArmsOut
  | h, .nil => pure ⟨fun _ => [], h⟩
  | h, .cons p b as => if p.binders.Nodup then do
      let σs ← binds Sg t p₀ σ p
      let o ← infer (Γ.bindAll p.binders σs) fx h b
      let h' ← common h o.type
      let os ← inferArms Γ fx t p₀ σ h' as
      pure ⟨fun ρ => ⟨p, p.binders, none, o.expr ρ⟩ :: os.arms ρ, os.type⟩
    else fail (.wrong t)
  | h, .guarded p g b as => if p.binders.Nodup then do
      let σs ← binds Sg t p₀ σ p
      let og ← infer (Γ.bindAll p.binders σs) fx (some .bool) g
      let o ← infer (Γ.bindAll p.binders σs) fx h b
      let h' ← common h o.type
      let os ← inferArms Γ fx t p₀ σ h' as
      pure ⟨fun ρ => ⟨p, p.binders, some (og.expr ρ), o.expr ρ⟩ :: os.arms ρ, os.type⟩
    else fail (.wrong t)

/-- Infers an expression that must be a place that can be modified: a `var`, a field of a record or
a tuple that is a place, or an element of a list that is one (modes.places). A field read through an
`Option` is a copy of a value inside it, so it is no place, and neither is a field or an element of
one: each is E0401, where the field exists (types.option-field-not-place). An index is an expression of its own, whose
fields read through an `Option` as any does. -/
def inferPlace (Γ : Ctx) (fx : TySubst → Effects) : Term → M PlaceOut
  | .var x => match Γ.lookup x with
    | some ⟨τ, true⟩ => pure ⟨fun _ => ⟨x, []⟩, τ⟩
    | _ => fail (.wrong (.var x))
  | .field e f => do
    let P ← inferPlace Γ fx e
    let σ ← known strict e P.type
    match Ty.option? σ, Sg.fieldOf f σ with
    | some _, _ => do
      let _ ← reads Sg scope strict e f σ
      fail (.notPlace (.field e f))
    | none, some τ => pure ⟨fun ρ => follow (P.place ρ) (.field f), τ⟩
    | none, none => fail (.wrong (.field e f))
  | .index e i => do
    let P ← inferPlace Γ fx e
    match ← known strict e P.type with
    | .list τ => do
      let oi ← infer Γ fx (some .i64) i
      pure ⟨fun ρ => follow (P.place ρ) (.index (oi.expr ρ)), τ⟩
    | _ => fail (.wrong (.index e i))
  | t => fail (.notPlace t)

end

end Stilt.Inference
