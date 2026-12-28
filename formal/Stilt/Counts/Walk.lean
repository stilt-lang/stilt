import Stilt.Counts.Reach

/-!
# Walking the heap

The walks of the collection of cycles, which follow references with a list of what is left to
visit and never the stack: each object is visited once. `reach h ws` is what a walk from the words
`ws` visits, which is what a path leads to from one of them (`mem_reach`).
-/

namespace Stilt

namespace Counts

open Builds (Word Cell Heap sizeOf?)

/-- What a walk visits, `seen` first: a word left to visit whose object wasn't seen is seen, and
the words that it holds are to visit. The number bounds the words that it goes through. -/
def walk (h : Heap) : Nat → List Word → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, .num _ :: ws, seen => walk h n ws seen
  | n + 1, .ref a :: ws, seen =>
    if a ∈ seen then walk h n ws seen
    else walk h n (((h.cell? a).map (·.items)).getD [] ++ ws) (a :: seen)

/-- How many words the objects not seen yet hold. -/
def left (h : Heap) (seen : List Nat) : Nat :=
  ((List.range h.length).map fun i => if i ∈ seen then 0 else sizeOf? (h.cell? i)).sum

/-- What a walk from the words `ws` visits. -/
def reach (h : Heap) (ws : List Word) : List Nat := walk h (ws.length + left h []) ws []

variable {h : Heap} {ws : List Word} {a b : Nat}

/-- What a sum over distinct positions gives once one term is 0. -/
theorem sum_drop {xs : List Nat} (hd : xs.Nodup) (f g : Nat → Nat) {a : Nat} (ha : a ∈ xs)
    (h0 : g a = 0) (hf : ∀ i, i ≠ a → g i = f i) :
    (xs.map g).sum + f a = (xs.map f).sum := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.1 hd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · have : xs.map g = xs.map f := List.map_congr_left fun i hi => hf i fun he => hx (he ▸ hi)
      rw [this, h0]; omega
    · have := ih hd ha
      have := hf x fun he => hx (he ▸ ha)
      omega

theorem left_cons {seen : List Nat} (ha : a ∉ seen) :
    left h (a :: seen) + sizeOf? (h.cell? a) = left h seen := by
  by_cases hl : a < h.length
  · have := sum_drop (List.nodup_range (n := h.length))
      (fun i => if i ∈ seen then 0 else sizeOf? (h.cell? i))
      (fun i => if i ∈ a :: seen then 0 else sizeOf? (h.cell? i)) (List.mem_range.2 hl)
      (by simp) fun i hi => by simp [hi]
    simpa [left, ha] using this
  · have hc : h.cell? a = none := by
      simp [Heap.cell?, List.getElem?_eq_none (Nat.le_of_not_lt hl)]
    have : left h (a :: seen) = left h seen := by
      unfold left
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have : i ≠ a := fun he => hl (he ▸ List.mem_range.1 hi)
      simp [this]
    rw [this, hc]; rfl

theorem edge_iff {c : Cell} (hc : h.cell? a = some c) : Edge h a b ↔ .ref b ∈ c.items :=
  ⟨fun ⟨d, hd, hm⟩ => by rw [hc] at hd; cases hd; exact hm, fun hm => ⟨c, hc, hm⟩⟩

theorem mem_children : .ref b ∈ ((h.cell? a).map (·.items)).getD [] ↔ Edge h a b := by
  cases hc : h.cell? a with
  | none => simp [Edge, hc]
  | some c => simp [edge_iff hc]

/-- What a walk gives: what was seen, what its words name, what those lead to, and nothing else. -/
theorem walk_spec : ∀ (n : Nat) (ws : List Word) (seen : List Nat),
    ws.length + left h seen ≤ n →
      (∀ a ∈ seen, a ∈ walk h n ws seen) ∧ (∀ a, .ref a ∈ ws → a ∈ walk h n ws seen) ∧
      (∀ a ∈ walk h n ws seen, a ∉ seen → ∀ b, Edge h a b → b ∈ walk h n ws seen) ∧
      ∀ a ∈ walk h n ws seen, a ∈ seen ∨ ∃ b, .ref b ∈ ws ∧ Path h b a := by
  intro n
  induction n with
  | zero =>
    intro ws seen hn
    obtain rfl := List.length_eq_zero_iff.1 (show ws.length = 0 by omega)
    simp only [walk]
    exact ⟨fun _ => id, by simp, fun a ha hn => absurd ha hn, fun a ha => .inl ha⟩
  | succ n ih =>
    intro ws seen hn
    match ws with
    | [] =>
      simp only [walk]
      exact ⟨fun _ => id, by simp, fun a ha hn => absurd ha hn, fun a ha => .inl ha⟩
    | .num k :: ws =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ws seen (by simp at hn; omega)
      simp only [walk]
      exact ⟨h₁, fun a hm => h₂ a (by simpa using hm), h₃,
        fun a ha => (h₄ a ha).imp id fun ⟨b, hb, p⟩ => ⟨b, List.mem_cons_of_mem _ hb, p⟩⟩
    | .ref x :: ws =>
      simp only [walk]
      by_cases hx : x ∈ seen
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ws seen (by simp at hn; omega)
        rw [ite_eq_left hx]
        refine ⟨h₁, fun a hm => ?_, h₃,
          fun a ha => (h₄ a ha).imp id fun ⟨b, hb, p⟩ => ⟨b, List.mem_cons_of_mem _ hb, p⟩⟩
        rcases List.mem_cons.1 hm with he | hm
        · cases he; exact h₁ _ hx
        · exact h₂ a hm
      · rw [ite_eq_right hx]
        have hs := left_cons (h := h) hx
        have hsize : (((h.cell? x).map (·.items)).getD []).length = sizeOf? (h.cell? x) := by
          cases h.cell? x <;> rfl
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (((h.cell? x).map (·.items)).getD [] ++ ws) (x :: seen)
          (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        refine ⟨fun a ha => h₁ a (List.mem_cons_of_mem _ ha), fun a hm => ?_,
          fun a ha hns b e => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.1 hm with he | hm
          · cases he; exact h₁ _ List.mem_cons_self
          · exact h₂ a (List.mem_append_right _ hm)
        · by_cases he : a = x
          · subst he; exact h₂ b (List.mem_append_left _ (mem_children.2 e))
          · exact h₃ a ha (by simp [he, hns]) b e
        · rcases h₄ a ha with hm | ⟨b, hb, p⟩
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact .inr ⟨_, List.mem_cons_self, .refl⟩
            · exact .inl hm
          · rcases List.mem_append.1 hb with hb | hb
            · exact .inr ⟨x, List.mem_cons_self, (mem_children.1 hb).path.trans p⟩
            · exact .inr ⟨b, List.mem_cons_of_mem _ hb, p⟩

/-- **A walk visits what a path leads to from its words**, and nothing else. -/
theorem mem_reach : a ∈ reach h ws ↔ ∃ b, .ref b ∈ ws ∧ Path h b a := by
  obtain ⟨_, h₂, h₃, h₄⟩ := walk_spec (h := h) _ ws [] (Nat.le_refl _)
  refine ⟨fun ha => (h₄ a ha).resolve_left (by simp), ?_⟩
  rintro ⟨b, hb, p⟩
  induction p with
  | refl => exact h₂ b hb
  | tail _ e ih => exact h₃ _ ih (by simp) _ e

end Counts

end Stilt
