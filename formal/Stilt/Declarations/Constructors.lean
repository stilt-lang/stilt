import Stilt.Inference.Cases
import Stilt.Soundness.Frames

/-!
# Constructors as functions

A variant with a payload is a function from its payload to its type (declarations.constructors).
The calculus builds a variant with its payload given, `Expr.variant`, so a constructor passed as a
value is the closure that builds it, `constructor`. `constructor_typed` gives it the type of the
paragraph, wherever its variant's type is declared, and `constructor_call` proves that a call of
it gives the variant of the values it is passed, and changes nothing.

`callError` reads a written call `C(e₁, …)`: E0315 at a call with another number of arguments than
the payload has fields, and E0311 at one of a variant without a payload, which is a value.
`callError_untyped` proves that such a call has no type, and `call_typed` that any other has the
variant's, when its arguments fit the payload.
-/

namespace Stilt.Declarations

variable {D : Decls} {scope : RowScope}

/-- The parameters `x₁: τ₁, …` of a constructor. -/
def payloadParams (xs : List Name) (τs : List Ty) : List Param :=
  xs.zipWith (fun x τ => ⟨.let, x, τ, none⟩) τs

/-- The variant `C` of `T` as a function value: `|x₁, …| C(x₁, …)`. -/
def constructor (T : Name) (args : List Ty) (C : Name) (xs : List Name) (τs : List Ty) : Expr :=
  .closure (payloadParams xs τs) (.variant T args) .pure (.variant T args C (xs.map .var))

theorem payloadParams_names : ∀ {xs : List Name} {τs : List Ty}, xs.length = τs.length →
    (payloadParams xs τs).map Param.name = xs
  | [], [], _ => rfl
  | x :: xs, τ :: τs, h => by
    have := payloadParams_names (xs := xs) (τs := τs) (by simpa using h)
    simp only [payloadParams, List.zipWith_cons_cons, List.map_cons] at this ⊢
    rw [this]

theorem payloadParams_sigs : ∀ {xs : List Name} {τs : List Ty}, xs.length = τs.length →
    (payloadParams xs τs).map Param.sig = τs.map (Mode.let, ·)
  | [], [], _ => rfl
  | x :: xs, τ :: τs, h => by
    have := payloadParams_sigs (xs := xs) (τs := τs) (by simpa using h)
    simp only [payloadParams, List.zipWith_cons_cons, List.map_cons] at this ⊢
    rw [this]; rfl

theorem vars_fit {fx : Effects} {Δ : Ctx} : ∀ {xs : List Name} {τs : List Ty}, xs.length = τs.length →
    (∀ p ∈ payloadParams xs τs, Δ.lookup p.name = some ⟨p.type, p.mode = .inout⟩) →
      ExprsFit D scope Δ fx (xs.map .var) τs
  | [], [], _, _ => .nil
  | x :: xs, τ :: τs, hl, h =>
    .cons (.var (h ⟨.let, x, τ, none⟩ (.head _))) (.refl _)
      (vars_fit (by simpa using hl) fun p hp => h p (.tail _ hp))

/-- **A constructor is a function from its payload to its type** (declarations.constructors), with an
empty row, so `Circle` is an `fn(f64) -> Shape`. -/
theorem constructor_typed {Γ : Ctx} {fx : Effects} {T C : Name} {t : VariantDecl} {args τs : List Ty} {xs : List Name}
    (hT : D.variant? T = some t) (ha : args.length = t.typeParams.length) (hargs : ∀ τ ∈ args, τ.WellFormed scope)
    (hC : (t.ctorsAt args).lookup C = some τs) (hxs : xs.Nodup) (hl : xs.length = τs.length)
    (hw : (Ty.fn (τs.map (Mode.let, ·)) (.variant T args) .pure).WellFormed scope) :
    HasType D scope Γ fx (constructor T args C xs τs) (.fn (τs.map (Mode.let, ·)) (.variant T args) .pure) := by
  have hn : ((payloadParams xs τs).map Param.name).Nodup := by rw [payloadParams_names hl]; exact hxs
  rw [← payloadParams_sigs hl] at hw ⊢
  refine .closure hn ?_ hw (.variant hT ha hargs hC (vars_fit hl fun p hp => ?_)) (.refl _)
  · simp only [List.all_eq_true]
    intro p hp
    simp only [payloadParams, ← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl
  · exact Ctx.lookup_params hn hp

/-! ## A call of it -/

theorem bind_values : ∀ {xs : List Name} {τs : List Ty} {vs : List Value}, xs.length = τs.length → vs.length = τs.length →
    bindArgs (payloadParams xs τs) (vs.map .value) = some ((xs.zip vs).map fun p => (p.1, .value p.2))
  | [], [], [], _, _ => rfl
  | x :: xs, τ :: τs, v :: vs, h, h' => by
    have := bind_values (xs := xs) (τs := τs) (vs := vs) (by simpa using h) (by simpa using h')
    simp only [payloadParams, List.zipWith_cons_cons, List.map_cons, bindArgs] at this ⊢
    rw [this]; rfl

theorem enter_values {caller : Copy.Frame} : ∀ {ps : List (Name × Value)} {fr : Copy.Frame},
    Copy.enter caller fr (ps.map fun p => (p.1, .value p.2)) = .ok (ps.reverse ++ fr)
  | [], _ => rfl
  | (x, v) :: ps, fr => by
    have := enter_values (caller := caller) (ps := ps) (fr := (x, v) :: fr)
    simp only [Copy.enter, List.map_cons, List.foldlM_cons] at this ⊢
    rw [List.reverse_cons, List.append_assoc]
    exact this

theorem leave_values {caller callee : Copy.Frame} : ∀ {ps : List (Name × Value)},
    Copy.leave caller callee (ps.map fun p => (p.1, .value p.2)) = .ok caller
  | [] => rfl
  | _ :: ps => leave_values (ps := ps)

theorem list_vars {n : Nat} {fr : Copy.Frame} {w : World} : ∀ {xs : List Name} {vs : List Value}, xs.length = vs.length →
    (∀ p ∈ xs.zip vs, fr.lookup p.1 = some p.2) →
      Eval.list (eval D Copy.frames.withWorld (n + 1)) (xs.map .var) (fr, w) = .done vs (fr, w)
  | [], [], _, _ => rfl
  | x :: xs, v :: vs, hl, h => by
    have hx : fr.lookup x = some v := h (x, v) (.head _)
    have hv : eval D Copy.frames.withWorld (n + 1) (.var x) (fr, w) = .done v (fr, w) := by
      show Eval.ofExcept (Copy.read fr x []) (fr, w) = _
      simp only [Copy.read, hx]; rfl
    have hs := list_vars (n := n) (w := w) (xs := xs) (vs := vs) (by simpa using hl) fun p hp => h p (.tail _ hp)
    simp only [List.map_cons, Eval.list]
    show Eval.bind _ _ _ = _
    simp only [Eval.bind, hv]
    show Outcome.bind (Eval.list _ _ (fr, w)) _ = _
    rw [hs]
    rfl

theorem lookup_zip : ∀ {xs : List Name} {vs : List Value} {fr : Copy.Frame}, xs.Nodup →
    ∀ p ∈ xs.zip vs, ((xs.zip vs).reverse ++ fr).lookup p.1 = some p.2
  | x :: xs, v :: vs, fr, hn, p, hp => by
    rw [List.nodup_cons] at hn
    rw [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [List.lookup_append, List.lookup_eq_none_iff.2]
      · simp
      · intro q hq
        rw [List.mem_reverse] at hq
        simp only [bne_iff_ne]
        rintro rfl
        exact hn.1 (List.of_mem_zip hq).1
    · exact lookup_zip hn.2 p hp

/-- **A call of a constructor gives its variant** (declarations.constructors), holding the values passed,
and leaves its caller's frame and the world as they are. -/
theorem constructor_call {T C : Name} {args τs : List Ty} {xs : List Name} {vs : List Value} {captured fr : Copy.Frame}
    {w : World} {n : Nat} (hxs : xs.Nodup) (hl : xs.length = τs.length) (hv : vs.length = τs.length) :
    Eval.call D Copy.frames.withWorld (eval D Copy.frames.withWorld (n + 2))
      (.closure captured (payloadParams xs τs) (.variant T args) .pure (.variant T args C (xs.map .var)))
      (vs.map .value) (fr, w) = .done (.variant T C vs) (fr, w) := by
  have hs := list_vars (D := D) (n := n) (w := w) (hl.trans hv.symm) (lookup_zip (vs := vs) (fr := captured) hxs)
  simp only [Eval.call, Eval.invoke, bind_values hl hv]
  have he : Copy.frames.withWorld.enter (fr, w) captured ((xs.zip vs).map fun p => (p.1, .value p.2)) =
      .ok ((xs.zip vs).reverse ++ captured, w) := by
    show (·, w) <$> Copy.enter fr captured _ = _
    rw [enter_values]; rfl
  have hb : eval D Copy.frames.withWorld (n + 2) (.variant T args C (xs.map .var))
      ((xs.zip vs).reverse ++ captured, w) = .done (.variant T C vs) ((xs.zip vs).reverse ++ captured, w) := by
    show Eval.bind (Eval.list _ _) _ _ = _
    simp only [Eval.bind, hs]
    rfl
  simp only [he, hb]
  have hle : Copy.frames.withWorld.leave (fr, w) ((xs.zip vs).reverse ++ captured, w)
      ((xs.zip vs).map fun p => (p.1, .value p.2)) = .ok (fr, w) := by
    show (·, w) <$> Copy.leave fr _ _ = _
    rw [leave_values]; rfl
  simp only [Outcome.leaveCall, hle]

/-! ## Written calls -/

inductive CallError where
  /-- E0315, *wrong number of arguments*. -/
  | argumentCount
  /-- E0311: what is called is no function. -/
  | notFunction
  deriving DecidableEq, Repr

/-- The error of a call `C(e₁, …)` that gives `count` arguments to a variant whose payload is `τs`
(declarations.constructors). -/
def callError (τs : List Ty) (count : Nat) : Option CallError :=
  if τs = [] then some .notFunction else if count = τs.length then none else some .argumentCount

/-- What a written call `C(e₁, …)` is: the variant with its payload or, for a variant without one,
a call of its value. -/
def written (T : Name) (args : List Ty) (C : Name) (τs : List Ty) (es : List Expr) (result : Ty) : Expr :=
  if τs = [] then .call (.variant T args C []) (es.map .value) result else .variant T args C es

/-- **A call that is an error has no type**: neither `None()` nor `Some(1, 2)`. -/
theorem callError_untyped {Γ : Ctx} {fx : Effects} {T C : Name} {t : VariantDecl} {args τs : List Ty} {es : List Expr}
    {result σ : Ty} (hT : D.variant? T = some t) (hC : (t.ctorsAt args).lookup C = some τs)
    (he : (callError τs es.length).isSome = true) : ¬ HasType D scope Γ fx (written T args C τs es result) σ := by
  intro h
  unfold callError at he
  unfold written at h
  split at h
  · cases h with
    | call hf _ _ => cases hf
  · rename_i hne
    cases h with
    | variant hT' _ _ hC' hf =>
      rw [hT] at hT'; cases hT'
      rw [hC] at hC'; cases hC'
      simp [hne, Inference.exprsFit_length hf] at he

/-- **Any other call has the variant's type** when its arguments fit the payload. -/
theorem call_typed {Γ : Ctx} {fx : Effects} {T C : Name} {t : VariantDecl} {args τs : List Ty} {es : List Expr}
    {result : Ty} (hT : D.variant? T = some t) (ha : args.length = t.typeParams.length)
    (hargs : ∀ τ ∈ args, τ.WellFormed scope) (hC : (t.ctorsAt args).lookup C = some τs)
    (he : callError τs es.length = none) (hf : ExprsFit D scope Γ fx es τs) :
    HasType D scope Γ fx (written T args C τs es result) (.variant T args) := by
  unfold callError at he
  split at he
  · cases he
  · rename_i hne
    rw [written, ite_eq_right hne]
    exact .variant hT ha hargs hC hf

/-- `None()` and `Dot()` are E0311, `Some(1, 2)` is E0315, and `Some(1)` is a value. -/
example : callError [] 0 = some .notFunction := by decide
example : callError [.i64] 2 = some .argumentCount := by decide
example : callError [.i64] 1 = none := by decide

end Stilt.Declarations
