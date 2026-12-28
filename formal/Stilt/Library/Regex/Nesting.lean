import Stilt.Library.Regex.Code
import Stilt.Library.Regex.Machine

/-!
# The repetitions of a program, one inside another

`nesting` counts the marked repetitions around each instruction of a program, and
`nest_le` says that it reaches those that the pattern nests, which is what `add` needs a mark
for.
-/

namespace Stilt.Library.Regex

mutual

/-- The most marked repetitions of a pattern, one inside another. -/
def nest : Node → Nat
  | .empty | .chars _ | .test _ => 0
  | .seq items => nests items
  | .either options => nests options
  | .group _ inner => nest inner
  | .rep inner min max _ =>
    if min = 0 ∧ max = some 0 then 0 else nest inner + (marks inner min max).toNat

def nests : List Node → Nat
  | [] => 0
  | n :: ns => Nat.max (nest n) (nests ns)

end

/-- The code leaves the count of the repetitions around it as it was, and its own reach `h`. -/
def Level (c : List Op) (h : Nat) : Prop := ∀ o m, o ≤ m →
  ∃ m', c.foldl deeper (o, m) = (o, m') ∧ m ≤ m' ∧ o + h ≤ m'

theorem Level.nil : Level [] 0 := fun _ m h => ⟨m, rfl, Nat.le_refl _, h⟩

theorem Level.append {c c' : List Op} {h h' : Nat} (hc : Level c h) (hc' : Level c' h') :
    Level (c ++ c') (Nat.max h h') := by
  intro o m ho
  obtain ⟨m1, h1, h2, h3⟩ := hc o m ho
  obtain ⟨m2, h4, h5, h6⟩ := hc' o m1 (by omega)
  refine ⟨m2, by rw [List.foldl_append, h1, h4], by omega, ?_⟩
  rcases Nat.le_total h h' with h | h
  · rw [show Nat.max _ _ = _ from Nat.max_eq_right h]; exact h6
  · rw [show Nat.max _ _ = _ from Nat.max_eq_left h]; omega

theorem Level.weak {c : List Op} {h h' : Nat} (hc : Level c h) (hh : h' ≤ h) : Level c h' :=
  fun o m ho => by
    obtain ⟨m', h1, h2, h3⟩ := hc o m ho
    exact ⟨m', h1, h2, by omega⟩

theorem Level.one {op : Op} (h : ∀ st, deeper st op = st) : Level [op] 0 :=
  fun o m ho => ⟨m, by rw [List.foldl_cons, h]; rfl, Nat.le_refl _, ho⟩

theorem Level.cons {op : Op} {c : List Op} {h : Nat} (ho : ∀ st, deeper st op = st) (hc : Level c h) :
    Level (op :: c) h := by
  have := (Level.one ho).append hc
  exact this.weak (Nat.le_max_right _ _)

theorem deeper_choice (take skip : Nat) (greedy : Bool) (st : Nat × Nat) :
    deeper st (choice take skip greedy) = st := by
  cases greedy <;> rfl

section
variable {ends : Bool} {c : Nat → List Op} {len stop h : Nat}

theorem level_once (hc : ∀ b, Level (c b) h) (b : Nat) :
    Level (once ends c stop b) (h + ends.toNat) := by
  cases ends with
  | false => exact hc b
  | true =>
    intro o m ho
    obtain ⟨m', h1, h2, h3⟩ := hc (b + 1) (o + 1) (Nat.max m (o + 1)) (Nat.le_max_right _ _)
    refine ⟨m', ?_, Nat.le_trans (Nat.le_max_left _ _) h2, by
      simp only [Bool.toNat_true]; omega⟩
    show (Op.enter :: (c (b + 1) ++ [.leave stop])).foldl deeper (o, m) = _
    rw [List.foldl_cons, List.foldl_append]
    show List.foldl deeper (List.foldl deeper (o + 1, Nat.max m (o + 1)) (c (b + 1))) _ = _
    rw [h1]; rfl

theorem level_copies (hc : ∀ b, Level (c b) h) : ∀ (n b : Nat),
    Level (copies ends c len stop b n) (if n = 0 then 0 else h + ends.toNat)
  | 0, _ => .nil
  | 1, b => level_once hc b
  | n + 2, b => by
    have := (hc b).append (level_copies hc (n + 1) (b + len))
    rw [ite_eq_right (by omega)] at this ⊢
    exact this.weak (Nat.le_max_right _ _)

theorem level_forks (hc : ∀ b, Level (c b) h) (greedy : Bool) : ∀ (n b : Nat),
    Level (forks ends c len stop greedy b n) (if n = 0 then 0 else h + ends.toNat)
  | 0, _ => .nil
  | n + 1, b => by
    have := (level_once (ends := ends) (stop := stop) hc (b + 1)).append
      (level_forks hc greedy n (b + 1 + width ends len))
    rw [ite_eq_right (by omega)]
    exact .cons (deeper_choice _ _ _) (this.weak (Nat.le_max_left _ _))

theorem level_codeRep (hc : ∀ b, Level (c b) h) (min : Nat) (max : Option Nat) (greedy : Bool)
    (b : Nat) : Level (codeRep ends c len min max greedy b)
      (if min = 0 ∧ max = some 0 then 0 else h + ends.toNat) := by
  unfold codeRep
  dsimp only
  have h1 := level_copies (ends := ends) (len := len) (stop := b + countRep ends len min max) hc min b
  cases max with
  | none =>
    have h2 := (level_once (ends := ends) (stop := b + countRep ends len min none) hc
      (b + required len (width ends len) min + 1)).append
        (Level.one (op := .jump (b + required len (width ends len) min)) fun _ => rfl)
    have h3 := h1.append (.cons (deeper_choice (b + required len (width ends len) min + 1)
      (b + countRep ends len min none) greedy) (h2.weak (Nat.le_max_left _ _)))
    rw [ite_eq_right (by simp)]
    exact h3.weak (Nat.le_max_right _ _)
  | some max =>
    have h2 := h1.append (level_forks (ends := ends) (len := len)
      (stop := b + countRep ends len min (some max)) hc greedy (max - min)
        (b + required len (width ends len) min))
    refine h2.weak ?_
    by_cases hm : min = 0
    · subst hm
      by_cases h0 : max = 0
      · subst h0; simp
      · rw [ite_eq_right (by simp [h0]), ite_eq_right (by omega : ¬ max - 0 = 0)]
        exact Nat.le_max_right _ _
    · rw [ite_eq_right (by simp [hm]), ite_eq_right hm]
      exact Nat.le_max_left _ _

end

mutual

theorem level_code : ∀ (n : Node) (b : Nat), Level (code n b) (nest n)
  | .empty, _ => .nil
  | .chars _, _ => .one fun _ => rfl
  | .test _, _ => .one fun _ => rfl
  | .seq items, b => by rw [code, nest]; exact level_codeSeq items b
  | .either options, b => by rw [code, nest]; exact level_codeEither options _ b
  | .group index inner, b => by
    rw [code, nest]
    exact .cons (fun _ => rfl)
      (((level_code inner (b + 1)).append (.one fun _ => rfl)).weak (Nat.le_max_left _ _))
  | .rep inner min max greedy, b => by
    rw [code, nest]; exact level_codeRep (level_code inner) min max greedy b

theorem level_codeSeq : ∀ (ns : List Node) (b : Nat), Level (codeSeq ns b) (nests ns)
  | [], _ => .nil
  | n :: ns, b => by
    rw [codeSeq, nests]; exact (level_code n b).append (level_codeSeq ns _)

theorem level_codeEither : ∀ (ns : List Node) (e b : Nat), Level (codeEither ns e b) (nests ns)
  | [], _, _ => .nil
  | [n], _, b => by
    rw [codeEither, nests, nests]
    exact (level_code n b).weak (Nat.max_le.2 ⟨Nat.le_refl _, Nat.zero_le _⟩)
  | n :: o :: ns, e, b => by
    rw [codeEither, nests]
    exact .cons (fun _ => rfl)
      ((level_code n _).append (.cons (fun _ => rfl) (level_codeEither (o :: ns) e _)))

end

/-- `nesting` reaches the repetitions that a pattern nests, whatever comes before its code and
after it without any. -/
theorem nest_le {n : Node} {b : Nat} {op : Op} {rest : List Op} (h : ∀ st, deeper st op = st)
    (hr : Level rest 0) : nest n ≤ nesting (op :: (code n b ++ rest)) := by
  obtain ⟨m, h1, -, h2⟩ := (Level.cons h ((level_code n b).append hr)) 0 0 (Nat.le_refl _)
  unfold nesting
  rw [h1]
  have : nest n ≤ Nat.max (nest n) 0 := Nat.le_max_left _ _
  dsimp only; omega

end Stilt.Library.Regex
