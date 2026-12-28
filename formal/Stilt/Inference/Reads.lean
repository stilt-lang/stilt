import Stilt.Inference.Cases

/-!
# What a field access gives is typed

`Sound.reads`: a field access has the type that inference gives it, whether it reads the field of
its operand or of the value inside an `Option`.
-/

namespace Stilt.Inference

variable {D : Decls} {scope : RowScope} {strict : Bool}

theorem Sigs.isOption (h : (sigs D).hasOption = true) : D.IsOption optionName := by
  unfold Sigs.hasOption at h
  split at h
  · rename_i t ht
    split at h
    · rename_i p hp
      exact ⟨rfl, t, p, ht, hp, of_decide_eq_true h⟩
    · cases h
  · cases h

theorem Ty.option?_eq {τ U : Ty} (h : Ty.option? τ = some U) : τ = U.option := by
  unfold Ty.option? at h
  split at h
  · split at h
    · rename_i hV; cases h; rw [hV]
    · cases h
  · cases h

theorem ctorsAt_option {t : VariantDecl} {p : Name} (hp : t.typeParams = [p])
    (hc : t.ctors = [("None", []), ("Some", [.param p])]) (U : Ty) :
    t.ctorsAt [U] = [("None", []), ("Some", [U])] := by
  simp [VariantDecl.ctorsAt, VariantDecl.typeArgs, hp, hc, Ty.substTys]

theorem wellFormed_option {U : Ty} (h : U.WellFormed scope) : U.option.WellFormed scope := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  refine ⟨?_, ?_, ?_, by simp [Ty.ViewsViewable, Ty.views]⟩
  · simpa [Ty.rows, tysRows] using h₁
  · simpa [Ty.params, tysParams] using h₂
  · simpa [Ty.rows, tysRows] using h₃

/-- The `match` that a read through an `Option` means is typed when its `Some` arm is: its two
variants cover every `Option` (types.fields-through-option). -/
theorem throughOption_typed (hO : D.IsOption optionName) {Γ : Ctx} {fx : Effects} {e r : Expr}
    {σ U : Ty} {x : Name} (hw : U.WellFormed scope) (he : HasType D scope Γ fx e σ.option)
    (hr : HasType D scope (Γ.bind x ⟨σ, false⟩) fx r U.option) :
    HasType D scope Γ fx (e.throughOption U x r) U.option := by
  obtain ⟨-, t, p, ht, hp, hc⟩ := hO
  have hs := ctorsAt_option hp hc σ
  have hu := ctorsAt_option hp hc U
  have hl : ∀ τ : Ty, [τ].length = t.typeParams.length := fun _ => by rw [hp]; rfl
  refine .match (wellFormed_option hw) he (.variant ht (hl _) ?_) ?_
  · rw [hs]
    intro c hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact .done (.head _)
    · exact .default (.done (.head _))
  · refine .cons (.variant ht (hl _) (by rw [hs]; rfl) (.cons .bind .nil)) rfl (by simp) .none
      (by simpa [Ctx.bindAll, Ctx.bind] using hr) (.refl _) ?_
    refine .cons (.variant ht (hl _) (by rw [hs]; rfl) .nil) rfl (by simp) .none ?_ (.refl _) .nil
    exact .variant ht (hl _) (by simpa using hw) (by rw [hu]; rfl) .nil

/-- What a field access is: on a value of its operand's type, it has its own type, and a read
through an `Option` is the `match` that the Reference gives. -/
structure Read.Typed (D : Decls) (scope : RowScope) (f : Name) (σ : Ty) (ρ : TySubst) (r : Read) : Prop where
  typed : ∀ Γ fx b, HasType D scope Γ fx b (σ.substTys ρ) →
    HasType D scope Γ fx (r.expr f ρ b) (r.type.substTys ρ)
  shape : ∀ U m, r = .through U m → ∀ b, Expr.ThroughOption f b (m ρ b)

theorem lookup_bound {Γ : Ctx} {x : Name} {b : Binding} : (Γ.bind x b).lookup x = some b := by
  simp [Ctx.bind, Ctx.lookup]

/-- A read of the value inside an `Option` makes one through the `Option` (types.option-field-types). -/
theorem Sound.lift (hO : D.IsOption optionName) (t : Term) (f : Name) (σ : Ty) (r : Read) :
    Sound D (r.lift scope strict t f) fun ρ r' => r.Typed D scope f σ ρ → r'.Typed D scope f σ.option ρ := by
  have key : ∀ {ρ : TySubst} {U : Ty} {i : Expr}, (U.substTys ρ).WellFormed scope →
      (∀ (Γ : Ctx) fx, HasType D scope (Γ.bind "x" ⟨σ.substTys ρ, false⟩) fx i (U.option.substTys ρ)) →
      ∀ Γ fx b, HasType D scope Γ fx b (σ.option.substTys ρ) →
        HasType D scope Γ fx (b.throughOption (U.substTys ρ) "x" i) (U.option.substTys ρ) :=
    fun hw hi Γ fx b hb => throughOption_typed hO hw hb (hi Γ fx)
  cases r with
  | through U m =>
    refine .given (.step (.pure (P := fun _ a => a = (U, fun ρ => Expr.form .optionField (m ρ (.var "x"))))
      fun _ => rfl) fun ⟨U', i⟩ => .step (.later _) fun _ => .pure ?_)
    rintro ρ ⟨⟨-, he⟩, hw⟩ hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hs := hr.shape U' m rfl
    refine ⟨fun Γ fx b hb => ?_, fun _ _ e b => by cases e; exact .through (hs _)⟩
    exact .shaped ⟨f, b, .through (hs _)⟩ (key hw (fun Γ fx => hr.typed _ _ _ (.var lookup_bound)) Γ fx b hb)
  | direct τ =>
    refine .given (.step (.known strict t τ) fun τ' => .step (.pure (P := fun _ a => a = Read.inner f "x" τ')
      fun _ => rfl) fun ⟨U, i⟩ => .step (.later _) fun _ => .pure ?_)
    rintro ρ ⟨⟨⟨-, hτ⟩, he⟩, hw⟩ hr
    replace he := Eq.symm he
    have hf : ∀ (Γ : Ctx) fx, HasType D scope (Γ.bind "x" ⟨σ.substTys ρ, false⟩) fx (.field (.var "x") f) (τ'.substTys ρ) :=
      fun Γ fx => hτ ▸ hr.typed _ _ _ (.var lookup_bound)
    unfold Read.inner at he
    split at he
    · rename_i U' hU
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [Ty.option?_eq hU] at hf
      refine ⟨fun Γ fx b hb => ?_, fun _ _ e b => by cases e; exact .field⟩
      exact .shaped ⟨f, b, .field⟩ (key hw hf Γ fx b hb)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨fun Γ fx b hb => ?_, fun _ _ e b => by cases e; exact .some⟩
      refine .shaped ⟨f, b, .some⟩ (key hw (fun Γ fx => ?_) Γ fx b hb)
      obtain ⟨-, t', p, ht, hp, hc⟩ := hO
      exact .variant ht (by rw [hp]; rfl) (by simpa using hw)
        (by rw [ctorsAt_option hp hc]; rfl) (.cons (hf Γ fx) (.refl _) .nil)

/-- **A field access is typed**: on a record or a tuple by its field (types.field-access), and on an
`Option` by the `match` that reads the field of the value inside, by this rule again when that
value is an `Option` (types.fields-through-option). -/
theorem Sound.reads (hD : D.WellFormed) (e : Term) (f : Name) (σ : Ty) :
    Sound D (reads (sigs D) scope strict e f σ) fun ρ r => r.Typed D scope f σ ρ := by
  induction σ using reads.induct (G := sigs D) with
  | case1 V σ h ih =>
    obtain ⟨rfl, hO⟩ := h
    unfold Inference.reads
    rw [ite_eq_left ⟨rfl, hO⟩]
    exact .bind ih (fun r => .lift (Sigs.isOption hO) _ f σ r) fun _ _ _ h h' => h' h
  | case2 V σ h => unfold Inference.reads; rw [ite_eq_right h]; exact .fail
  | case3 σ hσ =>
    rw [Inference.reads.eq_2 _ _ _ _ _ _ hσ]
    refine .bind (T := fun σ' ρ r => σ'.substTys ρ = σ.substTys ρ → r.Typed D scope f σ ρ) (.known strict e σ)
      (fun σ' => ?_) fun _ _ _ h h' => h' h
    split
    · rename_i τ hτ
      refine .pure fun ρ hρ => ⟨fun Γ fx b hb => ?_, fun _ _ e => by cases e⟩
      rw [← hρ] at hb
      unfold Sigs.fieldOf at hτ
      split at hτ
      · obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 hτ
        obtain ⟨hr, hlen⟩ := Option.filter_eq_some_iff.1 hr
        have hlen := of_decide_eq_true hlen
        simp only [Ty.substTys, substTyList_eq_map] at hb
        exact .field hb hr (by simpa using hlen) (hD.lookup_fieldsAt_substTys ρ hr hlen hl)
      · simp only [Ty.substTys, substTyList_eq_map] at hb
        refine .elem hb ?_
        rw [positions, lookup_positionsFrom_map]
        exact congrArg (Option.map _) hτ
      · cases hτ
    · exact .fail

end Stilt.Inference
