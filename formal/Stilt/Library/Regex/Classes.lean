import Stilt.Library.Regex.Machine
import Stilt.Library.Lists.Sort

/-!
# The classes of regular expressions

`merged` and `negated` of `std.regex`, which make the ranges of a class (std.regex-syntax). A
class matches the scalar values that one of its items matches, or after `^` those that none
does.
-/

namespace Stilt.Library.Regex

/-- The last scalar value. -/
def last : Nat := 0x10ffff

/-- The largest `u32`, where `saturating_add` stops. -/
def largest : Nat := 0xffffffff

abbrev Ranges := List (Nat × Nat)

/-- The loop of `merged` over the sorted ranges. -/
def mergeLoop : Ranges → Ranges → Ranges
  | out, [] => out
  | out, r :: rs =>
    let prev := out.getLast?.getD (last, last)
    if out = [] ∨ r.1 > Nat.min (prev.2 + 1) largest then mergeLoop (out ++ [r]) rs
    else mergeLoop (out.dropLast ++ [(prev.1, Nat.max prev.2 r.2)]) rs

/-- The order of pairs. -/
def byPair : Nat × Nat → Nat × Nat → Ordering := compareLex (compareOn Prod.fst) (compareOn Prod.snd)

instance : Std.TransCmp byPair := by unfold byPair; infer_instance

/-- `merged(ranges)`. -/
def merged (ranges : Ranges) : Ranges := mergeLoop [] (Lists.sorted byPair ranges)

/-- The loop of `negated`, from the first scalar value that it has yet to place. -/
def negateLoop : Nat → Ranges → Ranges
  | next, [] => if next ≤ last then [(next, last)] else []
  | next, r :: rs =>
    (if r.1 > next then [(next, r.1 - 1)] else []) ++ negateLoop (Nat.min (r.2 + 1) largest) rs

/-- `negated(ranges)`. -/
def negated (ranges : Ranges) : Ranges := negateLoop 0 ranges

/-- Each range of the parser goes up and holds scalar values, its bounds. -/
def Bounded (rs : Ranges) : Prop := ∀ r ∈ rs, r.1 ≤ r.2 ∧ r.2 ≤ last

/-- Ranges in order that neither overlap nor touch. -/
def Apart (rs : Ranges) : Prop := rs.Pairwise fun a b => a.2 + 1 < b.1

theorem within_iff {rs : Ranges} {x : Nat} :
    within rs x = true ↔ ∃ r ∈ rs, r.1 ≤ x ∧ x ≤ r.2 := by
  simp [within]

theorem within_append {rs rs' : Ranges} {x : Nat} :
    within (rs ++ rs') x = (within rs x || within rs' x) := by simp [within]

theorem mergeLoop_spec (rs out : Ranges) (hb : Bounded out) (hb' : Bounded rs) (ha : Apart out)
    (hs : rs.Pairwise fun a b => a.1 ≤ b.1) (ho : ∀ a ∈ out, ∀ b ∈ rs, a.1 ≤ b.1) :
    Bounded (mergeLoop out rs) ∧ Apart (mergeLoop out rs) ∧
      ∀ x, within (mergeLoop out rs) x = (within out x || within rs x) := by
  induction rs generalizing out with
  | nil => exact ⟨hb, ha, fun x => by simp [mergeLoop, within]⟩
  | cons r rs ih =>
    have hr := hb' r (by simp)
    have hb'' : Bounded rs := fun s hs => hb' s (by simp [hs])
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.1 hs
    unfold mergeLoop
    dsimp only
    rcases List.eq_nil_or_concat out with rfl | ⟨pre, p, rfl⟩
    · rw [ite_eq_left (.inl rfl)]
      obtain ⟨h1, h2, h3⟩ := ih [r] (by intro s hs; cases List.mem_singleton.1 hs; exact hr) hb''
        (List.pairwise_singleton _ _) hs2 (by intro a ha; cases List.mem_singleton.1 ha; exact hs1)
      exact ⟨h1, h2, fun x => by rw [List.nil_append, h3]; simp [within]⟩
    · rw [List.concat_eq_append] at hb ha ho ⊢
      have hp := hb p (by simp)
      have hlast : ((pre ++ [p]).getLast?.getD (last, last)) = p := by simp
      obtain ⟨ha1, -, ha2⟩ := List.pairwise_append.1 ha
      have hpr := ho p (by simp) r (by simp)
      have hmin : Nat.min (p.2 + 1) largest = p.2 + 1 := Nat.min_eq_left (by
        have := hp.2; unfold last at this; unfold largest; omega)
      rw [hlast, hmin]
      by_cases hc : r.1 > p.2 + 1
      · rw [ite_eq_left (.inr hc)]
        obtain ⟨h1, h2, h3⟩ := ih (pre ++ [p] ++ [r])
          (fun s hs => by
            rcases List.mem_append.1 hs with hs | hs
            · exact hb s hs
            · cases List.mem_singleton.1 hs; exact hr) hb''
          (List.pairwise_append.2 ⟨ha, List.pairwise_singleton _ _, fun a hm b hb => by
            cases List.mem_singleton.1 hb
            rcases List.mem_append.1 hm with hm | hm
            · have h1 := ha2 a hm p (by simp)
              have := hp.1
              show a.2 + 1 < r.1
              omega
            · cases List.mem_singleton.1 hm; exact hc⟩) hs2
          (fun a ha b hb => by
            rcases List.mem_append.1 ha with ha | ha
            · exact ho a ha b (by simp [hb])
            · cases List.mem_singleton.1 ha; exact hs1 b hb)
        exact ⟨h1, h2, fun x => by rw [h3, within_append]; simp [within, Bool.or_assoc]⟩
      · rw [ite_eq_right (by rintro (h | h); · simp at h
                             · exact hc h), List.dropLast_concat]
        have hmax : p.2 ≤ Nat.max p.2 r.2 ∧ r.2 ≤ Nat.max p.2 r.2 ∧ Nat.max p.2 r.2 ≤ last :=
          ⟨Nat.le_max_left .., Nat.le_max_right .., Nat.max_le.2 ⟨hp.2, hr.2⟩⟩
        have hor : Nat.max p.2 r.2 = p.2 ∨ Nat.max p.2 r.2 = r.2 := by
          rcases Nat.le_total p.2 r.2 with h | h
          · exact .inr (Nat.max_eq_right h)
          · exact .inl (Nat.max_eq_left h)
        generalize Nat.max p.2 r.2 = m at hmax hor
        obtain ⟨h1, h2, h3⟩ := ih (pre ++ [(p.1, m)])
          (fun s hs => by
            rcases List.mem_append.1 hs with hs | hs
            · exact hb s (by simp [hs])
            · cases List.mem_singleton.1 hs; exact ⟨by have := hp.1; dsimp only; omega, hmax.2.2⟩) hb''
          (List.pairwise_append.2 ⟨ha1, List.pairwise_singleton _ _, fun a hm b hb => by
            cases List.mem_singleton.1 hb; exact ha2 a hm p (by simp)⟩) hs2
          (fun a ha b hb => by
            rcases List.mem_append.1 ha with ha | ha
            · exact ho a (by simp [ha]) b (by simp [hb])
            · cases List.mem_singleton.1 ha; exact ho p (by simp) b (by simp [hb]))
        refine ⟨h1, h2, fun x => ?_⟩
        rw [h3, within_append, within_append, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, within_iff, List.mem_cons, exists_eq_or_imp]
        have h4 := hp.1; have h5 := hr.1; have h6 := hmax.1; have h7 := hmax.2.1
        have key : p.1 ≤ x ∧ x ≤ m ↔ p.1 ≤ x ∧ x ≤ p.2 ∨ r.1 ≤ x ∧ x ≤ r.2 := by omega
        rw [key]
        simp only [List.not_mem_nil, false_and, exists_false, false_or, or_assoc]

theorem negateLoop_spec (rs : Ranges) (next : Nat) (hb : Bounded rs) (ha : Apart rs)
    (hn : ∀ r ∈ rs, next ≤ r.1) (x : Nat) : within (negateLoop next rs) x = true ↔
      next ≤ x ∧ x ≤ last ∧ within rs x = false := by
  induction rs generalizing next with
  | nil =>
    unfold negateLoop
    split <;> simp [within] <;> omega
  | cons r rs ih =>
    have hr := hb r (by simp)
    have hmin : Nat.min (r.2 + 1) largest = r.2 + 1 := Nat.min_eq_left (by
      have := hr.2; unfold last at this; unfold largest; omega)
    obtain ⟨ha1, ha2⟩ := List.pairwise_cons.1 ha
    have hnr := hn r (by simp)
    have := ih (r.2 + 1) (fun s hs => hb s (by simp [hs])) ha2 fun s hs => by
      have := ha1 s hs; omega
    unfold negateLoop
    rw [hmin, within_append, Bool.or_eq_true, this]
    have hc : within (r :: rs) x = false ↔ ¬ (r.1 ≤ x ∧ x ≤ r.2) ∧ within rs x = false := by
      simp [within]
    have h0 : x < r.1 → within rs x = false := fun hx => by
      cases h : within rs x with
      | false => rfl
      | true =>
        obtain ⟨s, hs, h1, -⟩ := within_iff.1 h
        have := ha1 s hs; have := hr.1; omega
    rw [hc]
    have h1 := hr.1; have h2 := hr.2
    split
    · simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ⟨by omega, by omega, by omega, h0 (by omega)⟩
        · exact ⟨by omega, h.2.1, by omega, h.2.2⟩
      · rintro ⟨h3, h4, h5, h6⟩
        rcases Nat.lt_or_ge x r.1 with h | h
        · exact .inl (by omega)
        · exact .inr ⟨by omega, h4, h6⟩
    · simp only [within, List.any_nil, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨h3, h4, h5⟩; exact ⟨by omega, h4, by omega, h5⟩
      · rintro ⟨h3, h4, h5, h6⟩; exact ⟨by omega, h4, h6⟩

/-- A class matches the scalar values that one of its items matches, and after `^`, those that
none does (std.regex-syntax).

Missing from std.regex-syntax: a theorem on which patterns the parser takes and on the place of
each error, which examples check. -/
theorem class_spec {rs : Ranges} (h : Bounded rs) (x : Nat) :
    within (merged rs) x = within rs x ∧
      (x ≤ last → within (negated (merged rs)) x = !within rs x) := by
  have hp := Lists.sortedWith_perm byPair rs
  have hs : (Lists.sorted byPair rs).Pairwise fun a b => a.1 ≤ b.1 := by
    refine (Lists.sortedWith_sorted byPair rs).imp fun {a b} h => ?_
    rcases Nat.lt_or_ge b.1 a.1 with hl | hl
    · have : compare a.1 b.1 = .gt := Nat.compare_eq_gt.2 hl
      simp [byPair, compareLex, compareOn, this] at h
    · exact hl
  have hm : ∀ x, within (Lists.sorted byPair rs) x = within rs x := fun x => by
    rw [Bool.eq_iff_iff, within_iff, within_iff]
    constructor <;> rintro ⟨r, hr, h⟩
    · exact ⟨r, hp.mem_iff.1 hr, h⟩
    · exact ⟨r, hp.mem_iff.2 hr, h⟩
  obtain ⟨h1, h2, h3⟩ := mergeLoop_spec (Lists.sorted byPair rs) [] (fun _ h => by cases h)
    (fun r hr => h r (hp.mem_iff.1 hr)) List.Pairwise.nil hs (fun _ h => by cases h)
  have h4 : within (merged rs) x = within rs x := by
    unfold merged; rw [h3, hm]; rfl
  refine ⟨h4, fun hx => ?_⟩
  have := negateLoop_spec (merged rs) 0 h1 h2 (fun _ _ => Nat.zero_le _) x
  rw [← h4, Bool.eq_iff_iff]
  unfold negated
  rw [this]
  simp [hx]

end Stilt.Library.Regex
