import Stilt.Library.Regex.Adding

/-!
# The search finds the first way

`search_eq`: where trying every way through a program ends, `search` gives the first way from
the leftmost position that has one, in the order in which the program's forks prefer them.
-/

namespace Stilt.Library.Regex

variable {P : List Op} {L : Nat} {points : List Nat}

/-- What holds of a list and its marks between two additions at the position `i`. -/
structure Ok (P : List Op) (L : Nat) (points : List Nat) (i : Nat) (ts : List Thread)
    (M : Marks) : Prop where
  pos : 0 < L
  length : M.length = P.length * L
  marked : ∀ v e, e < L → M[markAt P L v e]? = some (some i) → ways P L points v e i [] ≠ [] →
    values P L points i ts ≠ []
  old : ∀ v j : Nat, M[v]? = some (some j) → j ≤ i
  threads : ∀ u ∈ ts, Halts P L points u.pc 0 i ∧ Waits P u.pc

theorem Ok.add {i : Nat} {t : Thread} {ts : List Thread} {M : Marks} (h : Ok P L points i ts M)
    (ht : Halts P L points t.pc 0 i) :
    let r := Regex.add P L points i (P.length * L + 1) t 0 (ts, M)
    Ok P L points i r.1 r.2 ∧ (values P L points i r.1).head? =
      (values P L points i ts ++ ways P L points t.pc 0 i t.slots).head? := by
  obtain ⟨n, x, hx⟩ := ht.run t.slots
  have hu : unmarked i M < P.length * L + 1 := by
    have : unmarked i M ≤ M.length := List.countP_le_length
    have := h.length; omega
  have := add_spec i n _ t 0 ts M x hx hu h.length fun v e _ he hv _ => h.marked v e he hv
  refine ⟨⟨h.pos, by rw [this.length, h.length], fun v e he hv hne => ?_, fun v j hv => ?_,
    fun u hu => ?_⟩, this.first⟩
  · rcases this.marked v e he hv with hv | hv
    · exact this.nonempty (h.marked v e he hv hne)
    · exact hv.2 hne
  · rcases this.old v j hv with hv | hv
    · omega
    · exact h.old v j hv
  · rcases this.threads u hu with hu | hu
    · exact h.threads u hu
    · exact hu

theorem turn_spec {i : Nat} (us : List Thread) (ts : List Thread) (M : Marks)
    (h : Ok P L points (i + 1) ts M) (ht : ∀ u ∈ us, Halts P L points u.pc 0 i ∧ Waits P u.pc) :
    let r := turn P L points i us (ts, M)
    Ok P L points (i + 1) r.1.1 r.1.2 ∧
      (values P L points (i + 1) r.1.1 ++ r.2.toList).head? =
        (values P L points (i + 1) ts ++ values P L points i us).head? := by
  induction us generalizing ts M with
  | nil => exact ⟨h, rfl⟩
  | cons t us ih =>
    have ih := fun ts M h => ih ts M h fun u hu => ht u (by simp [hu])
    obtain ⟨hh, op, hop, hw⟩ := ht t (by simp)
    have hv : values P L points i (t :: us) =
        ways P L points t.pc 0 i t.slots ++ values P L points i us := by simp [values]
    rw [hv]
    unfold turn
    rw [hop]
    cases op with
    | jump _ | split _ _ | save _ | assert _ | enter | leave _ => cases hw
    | done =>
      refine ⟨h, ?_⟩
      rw [(ways_done h.pos hop).1]
      cases values P L points (i + 1) ts <;> rfl
    | cls rs =>
      dsimp only
      by_cases hc : hit points rs i = true
      · have hh' : Halts P L points (t.pc + 1) 0 (i + 1) := by
          obtain ⟨n, x, hx⟩ := hh
          cases n with
          | zero => cases hx
          | succ n =>
            have := h.pos
            unfold run at hx
            rw [ite_eq_right (by omega), hop] at hx; dsimp only at hx; rw [ite_eq_left hc] at hx
            exact .of hx
        obtain ⟨h1, h2⟩ := h.add (t := ⟨t.pc + 1, t.slots⟩) hh'
        obtain ⟨h3, h4⟩ := ih _ _ h1
        rw [ite_eq_left hc, (ways_cls hop h.pos fun _ => hh').2, ite_eq_left hc]
        refine ⟨h3, h4.trans ?_⟩
        rw [← List.append_assoc]; exact head_append h2 _
      · obtain ⟨h3, h4⟩ := ih _ _ h
        rw [ite_eq_right hc, (ways_cls hop h.pos fun h => absurd h hc).2, ite_eq_right hc]
        exact ⟨h3, h4⟩

theorem turn_end {i : Nat} (h : points[i]? = none) (ts : List Thread) (st : List Thread × Marks) :
    (turn P L points i ts st).1 = st := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold turn
    split
    · rfl
    · rw [show hit points _ i = false from by unfold hit; rw [h]; rfl]; exact ih
    · exact ih

theorem loop_spec {empty : Slots} (h0 : ∀ j, Halts P L points 0 0 j) :
    ∀ (n i : Nat) (now : List Thread) (M : Marks) (found : Option Slots), n + i = points.length + 1 →
      Ok P L points i now M → (n = 0 → now = []) →
      loop P L points empty n i now M found =
        (values P L points i now ++ (found.toList ++ if found = none then
          (List.range' (i + 1) (points.length - i)).flatMap fun j => ways P L points 0 0 j empty
          else [])).head? := by
  intro n
  induction n with
  | zero =>
    intro i now M found hi _ hn
    rw [hn rfl]
    unfold loop
    cases found with
    | none => rw [show points.length - i = 0 by omega]; rfl
    | some s => rfl
  | succ n ih =>
    intro i now M found hi hok _
    unfold loop
    split
    · rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      cases found with
      | none => exact absurd rfl hc
      | some s => rfl
    have hnext : Ok P L points (i + 1) [] M := by
      refine ⟨hok.pos, hok.length, fun v e _ hv => ?_, fun v j hv => ?_, fun _ h => by cases h⟩
      · have := hok.old _ _ hv; omega
      · have := hok.old v _ hv; omega
    obtain ⟨h1, h2⟩ := turn_spec now [] M hnext hok.threads
    have hend : n = 0 → (turn P L points i now ([], M)).1.1 = [] := fun hn => by
      rw [turn_end (List.getElem?_eq_none (by omega))]
    generalize turn P L points i now ([], M) = r at h1 h2 hend
    obtain ⟨⟨next, M'⟩, hit⟩ := r
    dsimp only at h1 h2 hend ⊢
    have h2 : (values P L points (i + 1) next ++ hit.toList).head? = (values P L points i now).head? := by
      rw [h2]; rfl
    cases hit with
    | some s =>
      simp only [Option.some_or, reduceCtorEq, false_and, ↓reduceIte]
      rw [ih (i + 1) next M' (some s) (by omega) h1 hend]
      simp only [reduceCtorEq, ↓reduceIte, List.append_nil]
      rw [h2]
      have : values P L points i now ≠ [] := head_eq_nil h2.symm (by simp)
      rw [List.head?_append]
      cases hv : values P L points i now with
      | nil => exact absurd hv this
      | cons a l => rfl
    | none =>
      simp only [Option.none_or, Option.toList_none, List.append_nil] at h2 ⊢
      cases found with
      | some s =>
        simp only [reduceCtorEq, false_and, ↓reduceIte]
        rw [ih (i + 1) next M' (some s) (by omega) h1 hend]
        simp only [reduceCtorEq, ↓reduceIte]
        exact head_append h2 _
      | none =>
        simp only [true_and, Option.toList_none, List.nil_append, ↓reduceIte]
        by_cases hl : i < points.length
        · rw [ite_eq_left hl]
          obtain ⟨h3, h4⟩ := h1.add (t := ⟨0, empty⟩) (h0 _)
          rw [ih (i + 1) _ _ none (by omega) h3 (by omega)]
          simp only [↓reduceIte, Option.toList_none, List.nil_append]
          rw [show points.length - i = points.length - (i + 1) + 1 by omega, List.range'_succ,
            List.flatMap_cons, ← List.append_assoc]
          refine head_append (h4.trans ?_) _
          exact head_append h2 _
        · rw [ite_eq_right hl, ih (i + 1) next M' none (by omega) h1 hend]
          simp only [↓reduceIte, Option.toList_none, List.nil_append]
          rw [show points.length - i = 0 by omega, show points.length - (i + 1) = 0 by omega]
          exact head_append h2 _

/-- `search` gives the first way through the program from the leftmost position, from `start`
on, that has one. -/
theorem search_eq {empty : Slots} {start : Nat}
    (h0 : ∀ j, Halts P (nesting P + 1) points 0 0 j) (hs : start ≤ points.length) :
    search P points empty start = ((List.range' start (points.length + 1 - start)).flatMap fun j =>
      ways P (nesting P + 1) points 0 0 j empty).head? := by
  unfold search
  generalize nesting P + 1 = L at h0 ⊢
  have hok : Ok P L points start [] (List.replicate (P.length * L) none) := by
    refine ⟨by have := (h0 0).lt; omega, List.length_replicate, fun v e _ hv => ?_,
      fun v j hv => ?_, fun _ h => by cases h⟩ <;>
    · rw [List.getElem?_replicate] at hv
      split at hv <;> cases hv
  obtain ⟨h1, h2⟩ := hok.add (t := ⟨0, empty⟩) (h0 start)
  unfold searchWith
  dsimp only
  rw [loop_spec h0 _ start _ _ none (by omega) h1 (by omega)]
  simp only [↓reduceIte, Option.toList_none, List.nil_append]
  rw [show points.length + 1 - start = points.length - start + 1 by omega, List.range'_succ,
    List.flatMap_cons]
  exact head_append (h2.trans rfl) _

end Stilt.Library.Regex
