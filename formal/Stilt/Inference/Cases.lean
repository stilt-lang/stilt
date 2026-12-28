import Stilt.Inference.Sound
import Stilt.Positions

/-!
# What inference gives is typed: the cases

What it means that inference gives a typed expression, or typed ones, or a place, and the steps
that every case of the induction is made of. A closure's case is here too, since a key path is the
closure it means (expressions.key-paths).
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {strict : Bool}

/-- What `infer` gives of an expression is typed: at its type, or, where an expected type is
given, at one that fits it. -/
def Out.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty)
    (ρ : TySubst) (o : Out) : Prop :=
  match h with
  | none => HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ)
  | some τ => o.type = τ ∧
      ∃ σ, HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) σ ∧ Fits σ (τ.substTys ρ)

/-- What `inferAll` gives of expressions fits their types, which are the expected ones as far as
those go. -/
def Outs.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (hs : List Ty)
    (n : Nat) (ρ : TySubst) (os : Outs) : Prop :=
  ExprsFit D scope (Γ.substTys ρ) (fx ρ) (os.exprs ρ) (os.types.map (Ty.substTys ρ)) ∧
    os.types.length = n ∧ (hs.length ≤ n → os.types.take hs.length = hs)

theorem Outs.Typed.full {Γ : Ctx} {fx : TySubst → Effects} {hs : List Ty} {n : Nat} {ρ : TySubst}
    {os : Outs} (h : os.Typed D scope Γ fx hs n ρ) (hn : hs.length = n) :
    ExprsFit D scope (Γ.substTys ρ) (fx ρ) (os.exprs ρ) (hs.map (Ty.substTys ρ)) := by
  have := h.2.2 (Nat.le_of_eq hn)
  rw [List.take_of_length_le (by rw [h.2.1, hn]; exact Nat.le_refl _)] at this
  exact this ▸ h.1

theorem Out.Typed.fits {Γ : Ctx} {fx : TySubst → Effects} {h : Option Ty} {ρ : TySubst} {o : Out}
    (ho : o.Typed D scope Γ fx h ρ) :
    ∃ σ, HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) σ ∧ Fits σ (o.type.substTys ρ) := by
  cases h with
  | none => exact ⟨_, ho, .refl _⟩
  | some τ => obtain ⟨rfl, h⟩ := ho; exact h

theorem Sound.finish (t : Term) (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty) (o : Out) :
    Sound D (finish t h o) fun ρ o' =>
      HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ) →
        o'.Typed D scope Γ fx h ρ := by
  cases h with
  | none => exact pure fun _ h => h
  | some τ =>
    refine bind (Sound.fits t τ o.type) (fun _ => pure (P := fun _ o' => o' = ⟨o.expr, τ⟩) fun _ => rfl) ?_
    intro ρ _ o' hf e ht
    subst e
    exact ⟨rfl, _, ht, hf⟩

/-- `finish` ends a case whose expression is typed under what the steps before it gave. -/
theorem Sound.ends {t : Term} {Γ : Ctx} {fx : TySubst → Effects} {h : Option Ty} {o : Out}
    {P : TySubst → Prop}
    (hP : ∀ ρ, P ρ → HasType D scope (Γ.substTys ρ) (fx ρ) (o.expr ρ) (o.type.substTys ρ)) :
    Sound D (Inference.finish t h o) fun ρ o' => P ρ → o'.Typed D scope Γ fx h ρ :=
  (Sound.finish t Γ fx h o).imp fun ρ _ h' hp => h' (hP ρ hp)

/-- One step of a case, whose fact the rest of the case may use. -/
theorem Sound.step {α β : Type} {m : M α} {f : α → M β} {P : TySubst → α → Prop}
    {Q : TySubst → Prop} {R : TySubst → β → Prop} (hm : Sound D m P)
    (hf : ∀ a, Sound D (f a) fun ρ b => (Q ρ ∧ P ρ a) → R ρ b) :
    Sound D (m >>= f) fun ρ b => Q ρ → R ρ b :=
  Sound.bind hm hf fun _ _ _ h h' q => h' ⟨q, h⟩

theorem Sound.fails {α : Type} {r : Reason} {P : TySubst → α → Prop} :
    Sound D (Inference.fail r) P := Sound.fail

theorem Sound.given {α : Type} {m : M α} {P : TySubst → α → Prop}
    (h : Sound D m fun ρ a => True → P ρ a) : Sound D m P := h.imp fun _ _ h => h trivial

@[simp] theorem substTys_map (ρ : TySubst) (Γ : Ctx) (x : Name) (τ : Ty) (m : Bool) :
    Ctx.substTys ρ (Γ.bind x ⟨τ, m⟩) = (Γ.substTys ρ).bind x ⟨τ.substTys ρ, m⟩ := rfl

theorem exprsFit_length {Γ : Ctx} {fx : Effects} : ∀ {es : List Expr} {τs : List Ty},
    ExprsFit D scope Γ fx es τs → es.length = τs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ _ h => congrArg Nat.succ (exprsFit_length h)

/-- Arguments for `let` parameters fit when their expressions do. -/
theorem argsFit {Γ : Ctx} {fx : Effects} : ∀ {es : List Expr} {ps : List (Mode × Ty)},
    (∀ p ∈ ps, p.1 = .let) → ExprsFit D scope Γ fx es (ps.map Prod.snd) →
      ArgsFit D scope Γ fx (es.map .value) ps
  | [], [], _, _ => .nil
  | e :: es, (m, τ) :: ps, h, .cons he hf hs => by
    have hm : m = .let := h (m, τ) (.head _)
    exact .value (by simp [hm]) he hf (argsFit (fun p hp => h p (.tail _ hp)) hs)

theorem closureParams_names (ps : List (Name × Option Ty)) (τs : List Ty) (h : τs.length = ps.length) :
    (closureParams ps τs).map Param.name = ps.map Prod.fst := by
  induction ps generalizing τs with
  | nil => rfl
  | cons p ps ih =>
    obtain _ | ⟨τ, τs⟩ := τs
    · cases h
    · simpa [closureParams] using ih τs (by simpa using h)

theorem closureParams_implicit (ps : List (Name × Option Ty)) (τs : List Ty) (ρ : TySubst) :
    ((closureParams ps τs).map (Param.substTys ρ)).all (·.implicit.isNone) = true := by
  induction ps generalizing τs with
  | nil => rfl
  | cons p ps ih =>
    obtain _ | ⟨τ, τs⟩ := τs
    · rfl
    · simpa [closureParams, Param.substTys] using ih τs

theorem closureParams_sig (ps : List Param) (ρ : TySubst) :
    (ps.map (Param.substTys ρ)).map Param.sig = substParamTys ρ (ps.map Param.sig) := by
  rw [substParamTys_eq_map]
  simp [Param.sig, Param.substTys, Function.comp_def]

/-- **A closure is typed** when its body is, at the types that inference gives its parameters and
its result. -/
theorem Sound.closureOf {Γ : Ctx} {fx : TySubst → Effects} {h : Option Ty} {p q : Nat}
    {ps : List (Name × Option Ty)} {row : Row} {b : Term} {body : List Ty → Ty → M Out}
    (hb : ∀ τs r, Sound D (body τs r) fun ρ o =>
      o.Typed D scope (Γ.freeze.params (closureParams ps τs)) (bodyFx row fx r) (some r) ρ) :
    Sound D (Inference.closureOf scope h p q ps row b body) fun ρ o => o.Typed D scope Γ fx h ρ := by
  unfold Inference.closureOf
  split
  · rename_i hn
    refine .given (.step (.freshes _ _) fun τs => .step (.fresh _ _) fun r => .step (.parts? _ _) fun hs =>
      .step (.sames _ _ _) fun _ => .step (.annotate _ _ _) fun _ =>
      .step (hb τs r) fun o => .step (.later _) fun _ => .ends ?_)
    rintro ρ ⟨⟨⟨⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, -⟩, -⟩, ho⟩, hw⟩
    obtain ⟨-, σ, hb, hf⟩ := ho
    simp only [Ty.substTys, ← closureParams_sig] at hw ⊢
    refine .closure ?_ (closureParams_implicit ps τs ρ) hw ?_ hf
    · simpa [Param.substTys, Function.comp_def] using (closureParams_names ps τs hlen).symm ▸ hn
    · rwa [Ctx.params_substTys, Ctx.freeze_substTys] at hb
  · exact .fail

/-- What `inferPlace` gives is a place that can be modified (modes.places). -/
def PlaceOut.Typed (D : Decls) (scope : RowScope) (Γ : Ctx) (fx : TySubst → Effects) (ρ : TySubst)
    (P : PlaceOut) : Prop :=
  PlaceFits D scope (Γ.substTys ρ) (fx ρ) (P.place ρ) (P.type.substTys ρ)

theorem pathFits_follow {Γ : Ctx} {fx : Effects} {q : Projection} {τ τ' : Ty} :
    ∀ {path : List Projection} {σ : Ty}, PathFits D scope Γ fx σ path τ →
      PathFits D scope Γ fx τ [q] τ' → PathFits D scope Γ fx σ (path ++ [q]) τ'
  | [], _, .nil, h => h
  | _ :: _, _, .field hr hl hf hp, h => .field hr hl hf (pathFits_follow hp h)
  | _ :: _, _, .index hi hf hp, h => .index hi hf (pathFits_follow hp h)
  | _ :: _, _, .elem hl hp, h => .elem hl (pathFits_follow hp h)
  | _ :: _, _, .boundField hm hf hp, h => .boundField hm hf (pathFits_follow hp h)

theorem placeFits_follow {Γ : Ctx} {fx : Effects} {P : Place} {q : Projection} {τ τ' : Ty}
    (h : PlaceFits D scope Γ fx P τ) (hq : PathFits D scope Γ fx τ [q] τ') :
    PlaceFits D scope Γ fx (follow P q) τ' := by
  cases h with
  | mk hx hp => exact .mk hx (pathFits_follow hp hq)

end Stilt.Inference
