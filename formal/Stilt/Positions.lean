import Stilt.Values

/-!
# Positions

A tuple is a record whose fields are named by their positions (types.field-access): the names of
positions, looked up and written, and lists paired position by position by a relation.
-/

namespace Stilt

/-- Two lists of the same length whose elements a relation pairs, position by
position. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      R x y → Forall₂ R xs ys → Forall₂ R (x :: xs) (y :: ys)

section

variable {α β : Type}

theorem positionsFrom_names (i : Nat) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (positionsFrom i xs).map Prod.fst = (positionsFrom i ys).map Prod.fst
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [positionsFrom, List.map_cons, List.cons.injEq, true_and]
    exact positionsFrom_names (i + 1) xs ys (by simpa using h)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem positionsFrom_map (f : α → β) (i : Nat) :
    ∀ xs : List α, positionsFrom i (xs.map f) = (positionsFrom i xs).map fun (n, x) => (n, f x)
  | [] => rfl
  | x :: xs => by simp [positionsFrom, positionsFrom_map f (i + 1) xs]

/-- The element a position names, looked up through `f`. -/
theorem lookup_positionsFrom_map (f : α → β) (i : Nat) (n : Name) :
    ∀ xs : List α, (positionsFrom i (xs.map f)).lookup n = ((positionsFrom i xs).lookup n).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, positionsFrom, List.lookup_cons]
    split <;> simp [lookup_positionsFrom_map f (i + 1) n xs]

/-- A position names, in two lists that a relation pairs, elements that it
pairs. -/
theorem lookup_positionsFrom_forall₂ {R : α → β → Prop} (i : Nat) (n : Name) :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → ∀ {y : β},
      (positionsFrom i ys).lookup n = some y →
        ∃ x, (positionsFrom i xs).lookup n = some x ∧ R x y
  | [], [], .nil, _, h => nomatch h
  | x :: _, _ :: _, .cons hxy hrest, y, h => by
    simp only [positionsFrom] at h ⊢
    by_cases hn : n = tupleField i
    · subst hn
      simp only [List.lookup_cons_self, Option.some.injEq] at h ⊢
      exact ⟨x, rfl, h ▸ hxy⟩
    · rw [lookup_cons_ne hn] at h ⊢
      exact lookup_positionsFrom_forall₂ (i + 1) n hrest h

/-- Writing the element a position names keeps a list of positions, with that
element replaced, and the relation with the other list when the new element is
paired with the old one's partner. -/
theorem assocSet_positionsFrom_forall₂ {R : α → β → Prop} (i : Nat) (n : Name) {x' : α} :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → ∀ {y : β},
      (positionsFrom i ys).lookup n = some y → R x' y →
        ∃ xs', assocSet (positionsFrom i xs) n x' = positionsFrom i xs' ∧ Forall₂ R xs' ys
  | [], [], .nil, _, h, _ => nomatch h
  | x :: xs, _ :: _, .cons hxy hrest, y, h, hx' => by
    simp only [positionsFrom] at h ⊢
    by_cases hn : n = tupleField i
    · subst hn
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ⟨x' :: xs, by simp [positionsFrom, assocSet], .cons hx' hrest⟩
    · rw [lookup_cons_ne hn] at h
      obtain ⟨xs', h', hr⟩ := assocSet_positionsFrom_forall₂ (i + 1) n hrest h hx'
      exact ⟨x :: xs', by simp [positionsFrom, assocSet, hn, h'], .cons hxy hr⟩

end

end Stilt
