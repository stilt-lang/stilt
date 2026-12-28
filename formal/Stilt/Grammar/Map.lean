import Stilt.Grammar.Total

/-!
# Trees whose tokens are renamed

The parser looks at the classes of tokens only. So renaming tokens without changing
their classes renames the tokens of the tree, and changes nothing else.
-/

namespace Stilt.Grammar

variable {T N A B : Type}

/-- A row of trees with each token renamed. -/
def Forest.map (h : A → B) : Forest T N A → Forest T N B
  | .nil => .nil
  | .leaf t a r => .leaf t (h a) (r.map h)
  | .node n k r => .node n (k.map h) (r.map h)

theorem Forest.yield_map (h : A → B) (f : Forest T N A) : (f.map h).yield = f.yield.map h := by
  induction f with
  | nil => rfl
  | leaf t a r ih => simp [map, yield, ih]
  | node n k r ihk ihr => simp [map, yield, ihk, ihr]

variable [DecidableEq T] [DecidableEq N]

def Result.map (h : A → B) : Result T N A → Result T N B
  | .done f rest => .done (f.map h) (rest.map h)
  | .stuck rest => .stuck (rest.map h)
  | .shallow => .shallow

theorem Grammar.run_map (g : Grammar T N) (cls : B → Nat) (h : A → B) {fuel : Nat}
    {p : Point T N} {ts : List A} :
    g.run cls fuel p (ts.map h) = (g.run (cls ∘ h) fuel p ts).map h := by
  induction fuel generalizing p ts with
  | zero => rfl
  | succ fuel ih =>
    have stop : ∀ ts : List A, (if p.nullable then Result.done (T := T) (N := N) .nil (ts.map h)
        else .stuck (ts.map h)) = (if p.nullable then Result.done .nil ts else .stuck ts).map h := by
      intro ts
      split <;> rfl
    cases ts with
    | nil => exact stop []
    | cons a ts =>
      simp only [run, List.map_cons, Function.comp_apply]
      cases hc : g.choose p (cls (h a)) with
      | none => exact stop (a :: ts)
      | some s =>
        cases s with
        | term t =>
          simp only [ih]
          cases g.run (cls ∘ h) fuel (p.next (.term t)) ts <;> rfl
        | node n =>
          have := ih (p := [g.rhs n]) (ts := a :: ts)
          simp only [List.map_cons] at this
          simp only [this]
          cases g.run (cls ∘ h) fuel [g.rhs n] (a :: ts) with
          | done kids us =>
            simp only [Result.map, ih]
            cases g.run (cls ∘ h) fuel (p.next (.node n)) us <;> rfl
          | stuck us => rfl
          | shallow => rfl

theorem Grammar.Canon.map {g : Grammar T N} {cls : B → Nat} {h : A → B} {p : Point T N}
    {f : Forest T N A} {rest : List A} (hc : g.Canon (cls ∘ h) p f rest) :
    g.Canon cls p (f.map h) (rest.map h) := by
  induction hc with
  | nil hn he =>
    refine .nil hn fun a ha => ?_
    rw [List.head?_map, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact he b hb
  | leaf ht _ ih => exact .leaf ht ih
  | node ht _ _ ihk ihf =>
    refine .node (fun a ha => ?_) ?_ ihf
    · rw [Forest.yield_map, List.head?_map, Option.map_eq_some_iff] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact ht b hb
    · rwa [Forest.yield_map, ← List.map_append]

end Stilt.Grammar
