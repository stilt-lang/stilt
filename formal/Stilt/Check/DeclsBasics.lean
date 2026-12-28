import Stilt.Check.Interface

/-!
# Checks of lists

A check of every element of a list, whose reason names the first element that fails.
-/

namespace Stilt.Check

/-- Checks `P` of every element of a list. -/
def Checked.all {α : Type} {P : α → Prop} (check : (x : α) → Checked (P x)) :
    (xs : List α) → Checked (∀ x ∈ xs, P x)
  | [] => .ok ⟨nofun⟩
  | x :: xs => do
    let ⟨h⟩ ← check x
    let ⟨hs⟩ ← Checked.all check xs
    return ⟨List.forall_mem_cons.2 ⟨h, hs⟩⟩

/-- Decides `P` of every element of a list, and names the first that fails. -/
def Checked.each {α : Type} (P : α → Prop) [DecidablePred P] (why : α → Reason) (xs : List α) :
    Checked (∀ x ∈ xs, P x) :=
  Checked.all (fun x => Checked.of (P x) fun _ => why x) xs

/-- A check whose reason is given in a context. -/
def Checked.within {P : Prop} (context : Reason) (c : Checked P) : Checked P :=
  c.mapError fun why => s!"{context}: {why}"

/-- Decides that a list of names has no duplicate, and says what they name. -/
def Checked.nodup (what : String) (names : List Name) : Checked names.Nodup :=
  Checked.of names.Nodup fun _ => s!"two {what} have one name, among {", ".intercalate names}"

/-- What a list of pairs gives a key is one of its pairs. -/
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => nomatch h
  | (k', v') :: xs, h => by
    rw [List.lookup_cons] at h
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.2 hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

end Stilt.Check
