import Stilt.Inference.Infer

/-!
# Literals that take their default early

`infer` with `strict` stops where a literal's open type must be known. Without it the literal
takes its default type there (numbers.literal-defaults), and inference goes on. Up to such a
literal the two are one (`infer_strict`), so what `strict` inference is proved to give, inference
gives too.
-/

namespace Stilt.Inference

/-- `m` stops at a literal whose type must be known, or does what `m'` does. -/
def Early {α : Type} (m m' : M α) : Prop :=
  ∀ S, (∃ t, m S = .error (.defaulted t)) ∨ m S = m' S

namespace Early

variable {α β : Type}

theorem refl {m : M α} : Early m m := fun _ => .inr rfl

theorem bind {m m' : M α} {f f' : α → M β} (h : Early m m') (hf : ∀ a, Early (f a) (f' a)) :
    Early (m >>= f) (m' >>= f') := by
  intro S
  simp only [Bind.bind]
  rcases h S with ⟨t, h⟩ | h
  · rw [h]; exact .inl ⟨t, rfl⟩
  · rw [h]
    cases m' S with
    | error r => exact .inr rfl
    | ok p => exact hf p.1 p.2

theorem known (t : Term) (τ : Ty) : Early (known true t τ) (known false t τ) := by
  refine bind refl fun σ => bind refl fun k => ?_
  split
  · exact refl
  · exact refl
  · exact fun S => .inl ⟨t, rfl⟩
  · exact fun S => .inl ⟨t, rfl⟩

end Early

variable {G : Sigs} {scope : RowScope}

mutual

/-- Where it doesn't stop at a literal whose type must be known, `strict` inference gives what
inference gives. -/
theorem infer_strict (Γ : Ctx) (fx : TySubst → Effects) (h : Option Ty) : ∀ t : Term,
    Early (infer G scope true Γ fx h t) (infer G scope false Γ fx h t)
  | .var _ | .lit .. | .const _ | .list _ .nil | .use .. | .stop => by unfold infer; exact .refl
  | .list _ (.cons e es) => by
    unfold infer
    exact .bind .refl fun _ => .bind (infer_strict Γ fx _ e) fun _ => .bind .refl fun _ =>
      .bind (inferAll_strict Γ fx _ es) fun _ => .refl
  | .tuple es => by
    unfold infer
    exact .bind .refl fun _ => .bind (inferAll_strict Γ fx _ es) fun _ => .refl
  | .variant _ T C es => by
    unfold infer
    split
    · refine .bind .refl fun _ => .bind .refl fun _ => ?_
      split
      · split
        · exact .bind (inferAll_strict Γ fx _ es) fun _ => .refl
        · exact .refl
      · exact .refl
    · exact .refl
  | .closure _ _ ps row b => by
    unfold infer
    split
    · exact .bind .refl fun _ => .bind .refl fun _ => .bind .refl fun _ => .bind .refl fun _ =>
        .bind .refl fun _ => .bind (infer_strict _ _ _ b) fun _ => .refl
    · exact .refl
  | .call _ f es => by
    unfold infer
    exact .bind (infer_strict Γ fx none f) fun _ => .bind .refl fun ⟨_, _, _⟩ =>
      .bind (inferAll_strict Γ fx _ es) fun _ => .refl
  | .bind _ _ ann e b => by
    unfold infer
    exact .bind (infer_strict Γ fx ann e) fun _ => .bind .refl fun _ =>
      .bind (infer_strict _ fx h b) fun _ => .refl
  | .seq a b => by
    unfold infer
    exact .bind (infer_strict Γ fx _ a) fun _ => .bind (infer_strict Γ fx h b) fun _ => .refl
  | .ite c a b => by
    unfold infer
    exact .bind (infer_strict Γ fx _ c) fun _ => .bind (infer_strict Γ fx h a) fun _ =>
      .bind .refl fun _ => .bind (infer_strict Γ fx _ b) fun _ => .refl
  | .binary _ a b => by
    unfold infer
    exact .bind (infer_strict Γ fx none a) fun _ => .bind (infer_strict Γ fx _ b) fun _ => .refl
  | .field e _ => by
    unfold infer
    exact .bind (infer_strict Γ fx none e) fun _ => .bind (.known _ _) fun _ => .refl
  | .index e i => by
    unfold infer
    refine .bind (infer_strict Γ fx none e) fun _ => .bind (.known _ _) fun σ => ?_
    split
    · exact .bind (infer_strict Γ fx _ i) fun _ => .refl
    · exact .refl
  | .len e => by
    unfold infer
    exact .bind (infer_strict Γ fx none e) fun _ => .bind (.known _ _) fun _ => .refl
  | .push _ e => by
    unfold infer
    split
    · refine .bind (.known _ _) fun σ => ?_
      split
      · exact .bind (infer_strict Γ fx _ e) fun _ => .refl
      · exact .refl
    · exact .refl
  | .forIn _ e b => by
    unfold infer
    refine .bind (infer_strict Γ fx none e) fun _ => .bind (.known _ _) fun σ => ?_
    split
    · exact .bind (infer_strict _ _ _ b) fun _ => .refl
    · exact .refl
  | .range _ _ a b body => by
    unfold infer
    exact .bind (infer_strict Γ fx none a) fun _ => .bind (infer_strict Γ fx _ b) fun _ =>
      .bind (infer_strict _ _ _ body) fun _ => .refl

theorem inferAll_strict (Γ : Ctx) (fx : TySubst → Effects) : ∀ (hs : List Ty) (es : Terms),
    Early (inferAll G scope true Γ fx hs es) (inferAll G scope false Γ fx hs es)
  | _, .nil => by unfold inferAll; exact .refl
  | hs, .cons e es => by
    unfold inferAll
    exact .bind (infer_strict Γ fx _ e) fun _ => .bind (inferAll_strict Γ fx _ es) fun _ => .refl

end

end Stilt.Inference
