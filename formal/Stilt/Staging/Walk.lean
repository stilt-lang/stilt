import Stilt.Staging.Shapes

/-!
# The types that a reflected type holds

A function that reflects on the parts of `T` reaches each type that `T` holds, at any depth, and
each must have a shape (meta.types-without-shape). `walk` is the check of that paragraph: depth
first in the order of meta.shapes, each type once, skipping a type that has an impl of a guard
and what it holds, up to the first type that fails. It is written over any kind of type, from
what gives a type's parts, or nothing for a type that fails.

`walk_accepts` and `walk_rejects`: the check answers right. It accepts `T` only when every type
that `T` holds has parts or a guard's impl, and the type it rejects is one that `T` holds and
that has neither. `walk_ends`: it answers when `T` holds finitely many types.

A type that grows holds infinitely many. `nested_never_ends`: on `Nested<i64>`, with
`type Nested<T> = | Flat(T) | Nest(Nested<List<T>>)`, "each type once" alone never ends, since each
`Nested<List<…>>` holds one more. So the paragraph has a rule for such a type, and
`Stilt.Staging.WalkEnds` proves that the walk then ends on every type.
-/

namespace Stilt.Staging

/-! ## The walk -/

section

variable {α : Type} {parts : α → Option (List α)} {guarded : α → Bool}

/-- `τ` holds `σ`, itself or through the parts of types that have no impl of a guard. -/
inductive Reaches (parts : α → Option (List α)) (guarded : α → Bool) : α → α → Prop
  | refl {τ} : Reaches parts guarded τ τ
  | step {τ ρ σ ps} : guarded τ = false → parts τ = some ps → ρ ∈ ps → Reaches parts guarded ρ σ →
      Reaches parts guarded τ σ

theorem Reaches.trans {τ ρ σ : α} (h : Reaches parts guarded τ ρ) (h' : Reaches parts guarded ρ σ) :
    Reaches parts guarded τ σ := by
  induction h with
  | refl => exact h'
  | step hg hS hp _ ih => exact .step hg hS hp (ih h')

/-- The walk, from the types still to visit and those visited: `none` when it has no fuel left,
and otherwise the first type that fails, if there is one. -/
def walk [DecidableEq α] (parts : α → Option (List α)) (guarded : α → Bool) :
    Nat → List α → List α → Option (Option α)
  | 0, _, _ => none
  | _ + 1, [], _ => some none
  | fuel + 1, τ :: todo, seen =>
    if guarded τ = true ∨ τ ∈ seen then walk parts guarded fuel todo seen
    else match parts τ with
      | none => some (some τ)
      | some ps => walk parts guarded fuel (ps ++ todo) (τ :: seen)

variable [DecidableEq α]

/-- **The type that the check rejects** is held, fails, and has no impl of a guard. -/
theorem walk_rejects : ∀ {fuel : Nat} {todo seen : List α} {σ : α},
    walk parts guarded fuel todo seen = some (some σ) →
    (∃ τ ∈ todo, Reaches parts guarded τ σ) ∧ guarded σ = false ∧ parts σ = none
  | 0, _, _, _, h => by cases h
  | _ + 1, [], _, _, h => by cases h
  | fuel + 1, τ :: todo, seen, σ, h => by
    unfold walk at h
    split at h
    · obtain ⟨⟨ρ, hρ, hr⟩, h'⟩ := walk_rejects h
      exact ⟨⟨ρ, List.mem_cons_of_mem _ hρ, hr⟩, h'⟩
    · rename_i hn
      rw [not_or, Bool.not_eq_true] at hn
      split at h
      · rename_i hS
        cases h
        exact ⟨⟨τ, by simp, .refl⟩, hn.1, hS⟩
      · rename_i S hS
        obtain ⟨⟨ρ, hρ, hr⟩, h'⟩ := walk_rejects h
        refine ⟨?_, h'⟩
        rcases List.mem_append.1 hρ with hρ | hρ
        · exact ⟨τ, by simp, .step hn.1 hS hρ hr⟩
        · exact ⟨ρ, List.mem_cons_of_mem _ hρ, hr⟩

/-- A walk that rejects nothing has gone over a finite set that holds what its types hold. -/
theorem walk_closed : ∀ {fuel : Nat} {todo seen : List α}, walk parts guarded fuel todo seen = some none →
    (∀ σ ∈ seen, guarded σ = false → ∃ S, parts σ = some S ∧
      ∀ ρ ∈ S, guarded ρ = true ∨ ρ ∈ seen ∨ ρ ∈ todo) →
    ∃ U : List α, (∀ τ ∈ todo, guarded τ = true ∨ τ ∈ U) ∧ (∀ τ ∈ seen, τ ∈ U) ∧
      ∀ σ ∈ U, guarded σ = false → ∃ S, parts σ = some S ∧ ∀ ρ ∈ S, guarded ρ = true ∨ ρ ∈ U
  | 0, _, _, h, _ => by cases h
  | _ + 1, [], seen, _, hs => ⟨seen, by simp, fun _ h => h, fun σ hσ hg => by
      obtain ⟨S, hS, hp⟩ := hs σ hσ hg
      exact ⟨S, hS, fun ρ hρ => (hp ρ hρ).imp_right fun h => h.resolve_right (by simp)⟩⟩
  | fuel + 1, τ :: todo, seen, h, hs => by
    unfold walk at h
    split at h
    · rename_i hτ
      obtain ⟨U, h₁, h₂, h₃⟩ := walk_closed h fun σ hσ hg => by
        obtain ⟨S, hS, hp⟩ := hs σ hσ hg
        refine ⟨S, hS, fun ρ hρ => ?_⟩
        rcases hp ρ hρ with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact hτ.imp_right .inl
          · exact .inr (.inr h)
      refine ⟨U, fun ρ hρ => ?_, h₂, h₃⟩
      rcases List.mem_cons.1 hρ with rfl | hρ
      · exact hτ.imp_right (h₂ _)
      · exact h₁ ρ hρ
    · split at h
      · cases h
      · rename_i S hS
        obtain ⟨U, h₁, h₂, h₃⟩ := walk_closed h fun σ hσ hg => by
          rcases List.mem_cons.1 hσ with rfl | hσ
          · exact ⟨S, hS, fun ρ hρ => .inr (.inr (List.mem_append_left _ hρ))⟩
          · obtain ⟨S', hS', hp⟩ := hs σ hσ hg
            refine ⟨S', hS', fun ρ hρ => ?_⟩
            rcases hp ρ hρ with h | h | h
            · exact .inl h
            · exact .inr (.inl (List.mem_cons_of_mem _ h))
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inr (.inl (by simp))
              · exact .inr (.inr (List.mem_append_right _ h))
        refine ⟨U, fun ρ hρ => ?_, fun ρ hρ => h₂ ρ (List.mem_cons_of_mem _ hρ), h₃⟩
        rcases List.mem_cons.1 hρ with rfl | hρ
        · exact .inr (h₂ _ (by simp))
        · exact h₁ ρ (List.mem_append_right _ hρ)

/-- A finite set of types that holds each type which one of its types without a guard's impl has
as a part, or whose part has such an impl. -/
def FinitelyMany (parts : α → Option (List α)) (guarded : α → Bool) (τ : α) : Prop :=
  ∃ U : List α, ∀ σ, Reaches parts guarded τ σ → guarded σ = true ∨ σ ∈ U

/-- **The check accepts a type only when each type that it holds can be reflected on**, and then
it holds finitely many. -/
theorem walk_accepts {fuel : Nat} {τ : α} (h : walk parts guarded fuel [τ] [] = some none) :
    (∀ σ, Reaches parts guarded τ σ → guarded σ = true ∨ (parts σ).isSome = true) ∧ FinitelyMany parts guarded τ := by
  obtain ⟨U, h₁, -, h₃⟩ := walk_closed h (by simp)
  have hin : ∀ {ρ σ}, Reaches parts guarded ρ σ → guarded ρ = true ∨ ρ ∈ U → guarded σ = true ∨ σ ∈ U := by
    intro ρ σ hr
    induction hr with
    | refl => exact id
    | step hg hS hp _ ih =>
      intro hρ
      obtain ⟨S, hS', hps⟩ := h₃ _ (hρ.resolve_left (by simp [hg])) hg
      rw [hS] at hS'
      cases hS'
      exact ih (hps _ hp)
  refine ⟨fun σ hσ => ?_, U, fun σ hσ => hin hσ (h₁ τ (by simp))⟩
  rcases hin hσ (h₁ τ (by simp)) with h | h
  · exact .inl h
  · cases hg : guarded σ with
    | true => exact .inl rfl
    | false => obtain ⟨S, hS, -⟩ := h₃ σ h hg; exact .inr (by rw [hS]; rfl)

theorem fewer {U seen : List α} {ρ : α} (hρ : ρ ∈ U) (hs : ρ ∉ seen) :
    (U.filter (· ∉ ρ :: seen)).length < (U.filter (· ∉ seen)).length := by
  induction U with
  | nil => cases hρ
  | cons σ U ih =>
    have hle : (U.filter (· ∉ ρ :: seen)).length ≤ (U.filter (· ∉ seen)).length :=
      Nat.le_trans (Nat.le_of_eq (by simp [List.filter_filter]))
        (List.length_filter_le (· ≠ ρ) (U.filter (· ∉ seen)))
    by_cases hσ : σ = ρ
    · subst hσ; simp [hs]; exact Nat.lt_succ_of_le (by simpa using hle)
    · have := ih ((List.mem_cons.1 hρ).resolve_left (Ne.symm hσ))
      by_cases hm : σ ∈ seen <;> simp [hσ, hm] <;> simpa using this

/-- **The check answers when a type holds finitely many types** (meta.types-without-shape). -/
theorem walk_ends {τ : α} (h : FinitelyMany parts guarded τ) :
    ∃ fuel, (walk parts guarded fuel [τ] []).isSome = true := by
  obtain ⟨U, hU⟩ := h
  suffices hs : ∀ (n : Nat) (todo seen : List α), (U.filter (· ∉ seen)).length ≤ n →
      (∀ ρ ∈ todo, Reaches parts guarded τ ρ) → ∃ fuel, (walk parts guarded fuel todo seen).isSome = true from
    hs _ [τ] [] (Nat.le_refl _) (by simpa using .refl)
  intro n
  induction n with
  | zero =>
    intro todo
    induction todo with
    | nil => intro seen _ _; exact ⟨1, rfl⟩
    | cons ρ todo ih =>
      intro seen hn hr
      obtain ⟨fuel, h⟩ := ih seen hn fun σ hσ => hr σ (List.mem_cons_of_mem _ hσ)
      refine ⟨fuel + 1, ?_⟩
      have hin : guarded ρ = true ∨ ρ ∈ seen := (hU ρ (hr ρ (by simp))).imp_right fun hρ => by
        have hnil := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
        exact Decidable.not_not.1 fun hs => by simpa [hs] using List.filter_eq_nil_iff.1 hnil ρ hρ
      rw [walk, ite_eq_left hin]
      exact h
  | succ n ihn =>
    intro todo
    induction todo with
    | nil => intro seen _ _; exact ⟨1, rfl⟩
    | cons ρ todo ih =>
      intro seen hn hr
      by_cases hin : guarded ρ = true ∨ ρ ∈ seen
      · obtain ⟨fuel, h⟩ := ih seen hn fun σ hσ => hr σ (List.mem_cons_of_mem _ hσ)
        exact ⟨fuel + 1, by rw [walk, ite_eq_left hin]; exact h⟩
      · have hin' := hin
        rw [not_or, Bool.not_eq_true] at hin'
        cases hS : parts ρ with
        | none => exact ⟨1, by rw [walk, ite_eq_right hin]; simp [hS]⟩
        | some S =>
          have hρ : ρ ∈ U := (hU ρ (hr ρ (by simp))).resolve_left (by simp [hin'.1])
          obtain ⟨fuel, h⟩ := ihn (S ++ todo) (ρ :: seen) (by
              have := fewer hρ hin'.2
              omega) fun σ hσ => by
            rcases List.mem_append.1 hσ with hσ | hσ
            · exact (hr ρ (by simp)).trans (.step hin'.1 hS hσ .refl)
            · exact hr σ (List.mem_cons_of_mem _ hσ)
          exact ⟨fuel + 1, by rw [walk, ite_eq_right hin]; simp only [hS]; exact h⟩

end

/-! ## The types of the calculus -/

/-- The parts of a type's shape, or nothing for a type without one. -/
def _root_.Stilt.Decls.shapeParts (D : Decls) (τ : Ty) : Option (List Ty) := (τ.shape D).map Shape.parts

variable {D : Decls} {guarded : Ty → Bool}

theorem shapeParts_of {τ : Ty} {S : Shape} (h : τ.shape D = some S) : D.shapeParts τ = some S.parts := by
  rw [Decls.shapeParts, h]; rfl

/-- Every type that `τ` holds can be reflected on: it has an impl of a guard, or a shape. -/
def Reflectable (D : Decls) (guarded : Ty → Bool) (τ : Ty) : Prop :=
  ∀ σ, Reaches D.shapeParts guarded τ σ → guarded σ = true ∨ (σ.shape D).isSome = true

/-- **The check accepts a type of the calculus only when each type that it holds can be reflected
on** (meta.types-without-shape). -/
theorem walk_reflectable {fuel : Nat} {τ : Ty} (h : walk D.shapeParts guarded fuel [τ] [] = some none) :
    Reflectable D guarded τ := fun σ hσ =>
  ((walk_accepts h).1 σ hσ).imp_right fun h => by simpa [Decls.shapeParts] using h

/-! ## A type on which the walk never ends without the rule on types that grow -/

/-- `type Nested<T> = | Flat(T) | Nest(Nested<List<T>>)`. -/
def nestedDecl : VariantDecl where
  name := "Nested"
  ctors := [("Flat", [.param "T"]), ("Nest", [.variant "Nested" [.list (.param "T")]])]
  typeParams := ["T"]

/-- `List<List<…<i64>…>>`, `n` lists deep. -/
def lists : Nat → Ty
  | 0 => .i64
  | n + 1 => .list (lists n)

theorem nested_shape (h : D.variant? "Nested" = some nestedDecl) (τ : Ty) :
    (Ty.variant "Nested" [τ]).shape D =
      some (.variants "Nested" [("Flat", [τ]), ("Nest", [.variant "Nested" [.list τ]])]) := by
  simp only [Ty.shape, h, Option.map_some, variantShape]
  rw [ite_eq_right (by decide)]
  rfl

theorem nested_reaches (h : D.variant? "Nested" = some nestedDecl) :
    ∀ n, Reaches D.shapeParts (fun _ => false) (.variant "Nested" [.i64]) (.variant "Nested" [lists n])
  | 0 => .refl
  | n + 1 => (nested_reaches h n).trans
      (.step rfl (shapeParts_of (nested_shape h _)) (by simp [Shape.parts, lists]) .refl)

theorem lists_inj : ∀ {m n : Nat}, lists m = lists n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by rw [lists_inj (Ty.list.inj h)]

theorem length_le_of_nodup : ∀ {l U : List Ty}, l.Nodup → (∀ τ ∈ l, τ ∈ U) → l.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | τ :: l, U, hnd, h => by
    have hτ := h τ (by simp)
    have hnd := List.nodup_cons.1 hnd
    have := length_le_of_nodup (U := U.erase τ) hnd.2 fun σ hσ =>
      (List.mem_erase_of_ne (by rintro rfl; exact hnd.1 hσ)).2 (h σ (List.mem_cons_of_mem _ hσ))
    have hp := List.length_pos_of_mem hτ
    rw [List.length_erase_of_mem hτ] at this
    rw [List.length_cons]
    omega

/-- Every type that `Nested<i64>` holds has a shape. -/
theorem nested_reflectable (h : D.variant? "Nested" = some nestedDecl) {σ : Ty}
    (hr : Reaches D.shapeParts (fun _ => false) (.variant "Nested" [.i64]) σ) :
    (∃ n, σ = lists n) ∨ ∃ n, σ = .variant "Nested" [lists n] := by
  suffices hs : ∀ {τ σ : Ty}, Reaches D.shapeParts (fun _ => false) τ σ →
      ((∃ n, τ = lists n) ∨ ∃ n, τ = .variant "Nested" [lists n]) →
      (∃ n, σ = lists n) ∨ ∃ n, σ = .variant "Nested" [lists n] from hs hr (.inr ⟨0, rfl⟩)
  intro τ σ hr
  induction hr with
  | refl => exact id
  | step _ hS hp _ ih =>
    rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · cases n with
      | zero => cases hS; cases hp
      | succ n => cases hS; exact ih (.inl ⟨n, by simpa [Shape.parts] using hp⟩)
    · rw [shapeParts_of (nested_shape h _)] at hS
      cases hS
      simp only [Shape.parts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ih (.inl ⟨n, rfl⟩)
      · exact ih (.inr ⟨n + 1, rfl⟩)

/-- **Without the rule on types that grow, the walk of meta.types-without-shape never ends on
`Nested<i64>`**: each type that it holds has a case in meta.shapes, and it holds infinitely many. -/
theorem nested_never_ends (h : D.variant? "Nested" = some nestedDecl) (fuel : Nat) :
    walk D.shapeParts (fun _ => false) fuel [.variant "Nested" [.i64]] [] = none := by
  cases hw : walk D.shapeParts (fun _ => false) fuel [.variant "Nested" [.i64]] [] with
  | none => rfl
  | some r =>
    exfalso
    cases r with
    | some σ =>
      obtain ⟨⟨τ, hτ, hr⟩, -, hS⟩ := walk_rejects hw
      rw [List.mem_singleton] at hτ
      subst hτ
      rcases nested_reflectable h hr with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · cases n <;> cases hS
      · rw [shapeParts_of (nested_shape h _)] at hS; cases hS
    | none =>
      obtain ⟨-, U, hU⟩ := walk_accepts hw
      have hin : ∀ n, Ty.variant "Nested" [lists n] ∈ U := fun n =>
        (hU _ (nested_reaches h n)).resolve_left (by simp)
      have hnd : ((List.range (U.length + 1)).map fun n => Ty.variant "Nested" [lists n]).Nodup :=
        List.pairwise_map.2 (List.nodup_range.imp fun hab he => hab (lists_inj (by
          injection he with _ he; injection he)))
      have := length_le_of_nodup hnd fun τ hτ => by
        obtain ⟨n, -, rfl⟩ := List.mem_map.1 hτ
        exact hin n
      simp at this
      omega

end Stilt.Staging
