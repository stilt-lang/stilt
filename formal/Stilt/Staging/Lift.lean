import Stilt.Staging.FoldTyped
import Stilt.Staging.Static

/-!
# The values that cross from the build to the run

A value that the build found is written into the program as a literal: a number, a Boolean, a
string, `()`, a list or a tuple of them (`Lifts`). A closure and a function value have none, nor
has a value of a type that a build has no literal for, so these don't cross (meta.not-static).
`Lifts.total` says which values of a type have a literal, `Lifts.static` that the literal has
the value wherever it stands, and `Lifts.fits` that it has the type. These are the premises that
`Fold` and `TFold` ask of the literals they write.
-/

namespace Stilt.Staging

/-- The types whose values the build can write as literals. -/
inductive Written : Ty → Prop
  | int {k : IntTy} : Written (.int k)
  | bool : Written .bool
  | unit : Written .unit
  | str : Written .str
  | list {τ : Ty} : Written τ → Written (.list τ)
  | tuple {τs : List Ty} : τs ≠ [] → (∀ τ ∈ τs, Written τ) → Written (.tuple τs)

mutual

/-- `e` is the literal of the value `v` at the type `τ`. -/
inductive Lifts : Value → Ty → Expr → Prop
  | int {n : Int} {k : IntTy} : k.Contains n → Lifts (.int n) (.int k) (.int n)
  | bool {b : Bool} : Lifts (.bool b) .bool (.bool b)
  | unit : Lifts .unit .unit .unit
  | str {s : String} : Lifts (.str s) .str (.op (.str s) [])
  | list {vs : List Value} {τ : Ty} {es : List Expr} :
      LiftsAll vs (List.replicate vs.length τ) es → Lifts (.list vs) (.list τ) (.list τ es)
  | tuple {vs : List Value} {τs : List Ty} {es : List Expr} : τs ≠ [] →
      LiftsAll vs τs es → Lifts (.tuple vs) (.tuple τs) (.op .tuple es)

inductive LiftsAll : List Value → List Ty → List Expr → Prop
  | nil : LiftsAll [] [] []
  | cons {v : Value} {τ : Ty} {e : Expr} {vs : List Value} {τs : List Ty} {es : List Expr} :
      Lifts v τ e → LiftsAll vs τs es → LiftsAll (v :: vs) (τ :: τs) (e :: es)

end

section

variable {D : Decls} {F : List Name} {wb : WriteBack} {s : RowScope}

mutual

/-- **A literal has its value wherever it stands**, whatever is known there. -/
theorem Lifts.static {σ : Known} : ∀ {v : Value} {τ : Ty} {e : Expr}, Lifts v τ e →
    Static D F wb σ e v
  | _, _, _, .int _ => .int
  | _, _, _, .bool => .bool
  | _, _, _, .unit => .unit
  | _, _, _, .str => .op rfl .nil rfl
  | _, _, _, .list h => .list (LiftsAll.static h)
  | _, _, _, .tuple _ h => .op rfl (LiftsAll.static h) rfl

theorem LiftsAll.static {σ : Known} : ∀ {vs : List Value} {τs : List Ty} {es : List Expr},
    LiftsAll vs τs es → StaticAll D F wb σ es vs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons (Lifts.static h) (LiftsAll.static hs)

end

theorem LiftsAll.length : ∀ {vs : List Value} {τs : List Ty} {es : List Expr}, LiftsAll vs τs es →
    es.length = vs.length ∧ τs.length = vs.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ h => by simp [LiftsAll.length h]

theorem _root_.Stilt.Ty.WellFormed.elem {τ : Ty} (h : (Ty.list τ).WellFormed s) : τ.WellFormed s := h

theorem _root_.Stilt.Ty.WellFormed.elems : ∀ {τs : List Ty}, (Ty.tuple τs).WellFormed s →
    ∀ τ ∈ τs, τ.WellFormed s
  | τ :: τs, h, σ, hσ => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    simp only [Ty.rows, tysRows, Ty.params, tysParams, Ty.ViewsViewable, Ty.views, tysViews,
      List.mem_append] at h₁ h₂ h₃ h₄
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact ⟨fun ρ hρ => h₁ ρ (.inl hρ), fun T hT => h₂ T (.inl hT), fun ρ hρ => h₃ ρ (.inl hρ),
        fun υ hυ => h₄ υ (.inl hυ)⟩
    · exact elems (τs := τs) ⟨fun ρ hρ => h₁ ρ (.inr hρ), fun T hT => h₂ T (.inr hT),
        fun ρ hρ => h₃ ρ (.inr hρ), fun υ hυ => h₄ υ (.inr hυ)⟩ σ hσ

mutual

/-- **A literal has the type of its value**, in any context and any row. -/
theorem Lifts.typed : ∀ {v : Value} {τ : Ty} {e : Expr}, Lifts v τ e → τ.WellFormed s →
    ∀ Γ fx, HasType D s Γ fx e τ
  | _, _, _, .int h, _ => fun _ _ => .int h
  | _, _, _, .bool, _ => fun _ _ => .bool
  | _, _, _, .unit, _ => fun _ _ => .unit
  | _, _, _, .str, _ => fun _ _ =>
    .op .str .nil (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl) (fun h => by cases h)
  | _, _, _, .list (vs := vs) h, hwf => fun Γ fx => by
    have hτ := Ty.WellFormed.elem hwf
    refine .list hτ ?_
    rw [(LiftsAll.length h).1]
    exact LiftsAll.fit h (fun _ hm => (List.eq_of_mem_replicate hm) ▸ hτ) Γ fx
  | _, _, _, .tuple hne h, hwf => fun Γ fx =>
    .op (.tuple hne) (LiftsAll.fit h hwf.elems Γ fx) (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl)
      fun h => by cases h

theorem LiftsAll.fit : ∀ {vs : List Value} {τs : List Ty} {es : List Expr}, LiftsAll vs τs es →
    (∀ τ ∈ τs, τ.WellFormed s) → ∀ Γ fx, ExprsFit D s Γ fx es τs
  | _, _, _, .nil, _ => fun _ _ => .nil
  | _, _, _, .cons h hs, hwf => fun Γ fx =>
    .cons (Lifts.typed h (hwf _ (by simp)) Γ fx) (.refl _)
      (LiftsAll.fit hs (fun τ hτ => hwf τ (List.mem_cons_of_mem _ hτ)) Γ fx)

end

theorem LiftsAll.total : ∀ {vs : List Value} {τs : List Ty},
    (∀ τ ∈ τs, ∀ v, ValueHasType D v τ → ∃ e, Lifts v τ e) → ValuesHaveTypes D vs τs →
    ∃ es, LiftsAll vs τs es
  | _, _, _, .nil => ⟨_, .nil⟩
  | _, _, hw, .cons h hs =>
    let ⟨_, h⟩ := hw _ (by simp) _ h
    let ⟨_, hs⟩ := LiftsAll.total (fun τ hτ => hw τ (List.mem_cons_of_mem _ hτ)) hs
    ⟨_, .cons h hs⟩

/-- **Every value of a written type has a literal at that type.** -/
theorem Lifts.total {τ : Ty} (hw : Written τ) : ∀ v, ValueHasType D v τ → ∃ e, Lifts v τ e := by
  induction hw with
  | int => intro v h; cases h with | int h => exact ⟨_, .int h⟩ | _ => rename_i h; cases h
  | bool => intro v h; cases h with | bool => exact ⟨_, .bool⟩ | _ => rename_i h; cases h
  | unit => intro v h; cases h with | unit => exact ⟨_, .unit⟩ | _ => rename_i h; cases h
  | str => intro v h; cases h with | str => exact ⟨_, .str⟩ | _ => rename_i h; cases h
  | list _ ih =>
    intro v h
    cases h with
    | list h =>
      obtain ⟨_, h⟩ := LiftsAll.total (fun σ hσ => List.eq_of_mem_replicate hσ ▸ ih) h
      exact ⟨_, .list h⟩
    | _ => rename_i h; cases h
  | tuple hne _ ih =>
    intro v h
    cases h with
    | tuple h => obtain ⟨_, h⟩ := LiftsAll.total ih h; exact ⟨_, .tuple hne h⟩
    | _ => rename_i h; cases h

/-! ## The premises of a folding -/

mutual

theorem Lifts.fixed : ∀ {v : Value} {τ : Ty} {e : Expr}, Lifts v τ e → τ.Ground → Fixed e ∧ e.writes = []
  | _, _, _, .int _, _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | _, _, _, .bool, _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | _, _, _, .unit, _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | _, _, _, .str, _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | _, _, _, .list (τ := τ) h, hg => by
    have hτ : τ.Ground := hg
    obtain ⟨h₁, h₂, h₃⟩ := LiftsAll.fixed h fun σ hσ => List.eq_of_mem_replicate hσ ▸ hτ
    exact ⟨⟨fun s => by rw [Expr.substTys, h₁, Ty.substTys_of_params hτ.2.1],
      fun s => by rw [Expr.substRows, h₂, Ty.substRows_of_closed s τ hτ.1]⟩, h₃⟩
  | _, _, _, .tuple (τs := τs) _ h, hg => by
    obtain ⟨h₁, h₂, h₃⟩ := LiftsAll.fixed h (Ty.Ground.args (τ := .record tupleName τs) hg)
    exact ⟨⟨fun s => by rw [Expr.substTys, h₁]; rfl, fun s => by rw [Expr.substRows, h₂]⟩, h₃⟩

theorem LiftsAll.fixed : ∀ {vs : List Value} {τs : List Ty} {es : List Expr}, LiftsAll vs τs es →
    (∀ τ ∈ τs, τ.Ground) →
    (∀ s, substExprTys s es = es) ∧ (∀ s, substExprRows s es = es) ∧ exprsWrites es = []
  | _, _, _, .nil, _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  | _, _, _, .cons h hs, hg => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := Lifts.fixed h (hg _ (by simp))
    obtain ⟨h₄, h₅, h₆⟩ := LiftsAll.fixed hs fun τ hτ => hg τ (List.mem_cons_of_mem _ hτ)
    exact ⟨fun s => by rw [substExprTys, h₁, h₄], fun s => by rw [substExprRows, h₂, h₅],
      by rw [exprsWrites, h₃, h₆]; rfl⟩

end

theorem Literals.mono {C C' : Nat} {es : List Expr} {vs : List Value} (h : Literals D wb C es vs)
    (hC : C ≤ C') : Literals D wb C' es vs := by
  induction h with
  | nil => exact .nil
  | cons h hf hw _ ih => exact .cons (h.mono hC) hf hw ih

/-- **The literals of values are what a folding asks for**, for the elements of a loop and for
the parts of a matched value. -/
theorem LiftsAll.literals : ∀ {vs : List Value} {τs : List Ty} {es : List Expr}, LiftsAll vs τs es →
    (∀ τ ∈ τs, τ.Ground) → ∃ C, Literals D wb C es vs
  | _, _, _, .nil, _ => ⟨0, .nil⟩
  | _, _, _, .cons h hs, hg => by
    obtain ⟨C, hs'⟩ := LiftsAll.literals hs fun τ hτ => hg τ (List.mem_cons_of_mem _ hτ)
    obtain ⟨k, hk⟩ := Static.settles (F := []) (fun _ _ h => by cases h)
      (Lifts.static (D := D) (F := []) (wb := wb) (σ := []) h)
    obtain ⟨hf, hw⟩ := Lifts.fixed h (hg _ (by simp))
    exact ⟨C + k, .cons (hk.mono (by omega)) hf hw (hs'.mono (by omega))⟩

/-- A literal fits its type anywhere. -/
theorem Lifts.fitsAnywhere {v : Value} {τ : Ty} {e : Expr} (h : Lifts v τ e) (hτ : τ.WellFormed s) :
    FitsAnywhere D s e τ := fun Γ fx => ⟨τ, Lifts.typed h hτ Γ fx, .refl τ⟩

end

end Stilt.Staging
