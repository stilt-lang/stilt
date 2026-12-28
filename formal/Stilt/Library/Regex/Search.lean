import Stilt.Library.Regex.Order

/-!
# The search finds the first way

`search_eq`: where trying every way through a program ends, `search` gives the first way from
the leftmost position that has one, in the order in which the program's forks prefer them.
-/

namespace Stilt.Library.Regex

variable {P : List Op} {points : List Nat}

variable (P points) in
/-- The matches that the threads of a list lead to, in order. -/
noncomputable def values (i : Nat) (ts : List Thread) : List Slots :=
  ts.flatMap fun t => ways P points t.pc i t.slots

/-- An instruction that reads a scalar value or ends a match, at which a thread waits. -/
def Waits (P : List Op) (pc : Nat) : Prop := P[pc]? = some .done ∨ ∃ rs, P[pc]? = some (.cls rs)

theorem head_eq_nil {a b : List Slots} (h : a.head? = b.head?) (hb : b ≠ []) : a ≠ [] := by
  rintro rfl
  exact hb (List.head?_eq_none_iff.1 h.symm)

theorem head_append {a a' : List Slots} (h : a.head? = a'.head?) (b : List Slots) :
    (a ++ b).head? = (a' ++ b).head? := by
  rw [List.head?_append, List.head?_append, h]

/-- What adding the thread `t` makes of a list and its marks. -/
structure Added (P : List Op) (points : List Nat) (i : Nat) (t : Thread) (L : List Thread)
    (M : Marks) (L' : List Thread) (M' : Marks) : Prop where
  first : (values P points i L').head? = (values P points i L ++ ways P points t.pc i t.slots).head?
  marked : ∀ v, M'[v]? = some (some i) → M[v]? = some (some i) ∨
    (Halts P points v i ∧ (ways P points v i [] ≠ [] → values P points i L' ≠ []))
  old : ∀ v j : Nat, M'[v]? = some (some j) → j = i ∨ M[v]? = some (some j)
  length : M'.length = M.length
  left : unmarked i M' ≤ unmarked i M
  threads : ∀ u ∈ L', u ∈ L ∨ Halts P points u.pc i ∧ Waits P u.pc

theorem Added.nonempty {i : Nat} {t : Thread} {L L' : List Thread} {M M' : Marks}
    (h : Added P points i t L M L' M') (hL : values P points i L ≠ []) :
    values P points i L' ≠ [] :=
  head_eq_nil h.first (by simp [hL])

theorem getElem_set {M : Marks} {pc v i j : Nat} (h : (M.set pc (some i))[v]? = some (some j)) :
    v = pc ∧ j = i ∨ M[v]? = some (some j) := by
  rw [List.getElem?_set] at h
  split at h
  · split at h
    · cases h; exact .inl ⟨by omega, rfl⟩
    · cases h
  · exact .inr h

/-- An instruction that leads to one other: what adding the other does. -/
theorem Added.one {i pc' : Nat} {t : Thread} {s' : Slots} {L L' : List Thread} {M M' : Marks}
    (h : Added P points i ⟨pc', s'⟩ L (M.set t.pc (some i)) L' M') (hpc : t.pc < M.length)
    (hm : M[t.pc]? ≠ some (some i)) (hh : Halts P points t.pc i)
    (hw : ways P points t.pc i t.slots = ways P points pc' i s') : Added P points i t L M L' M' where
  first := by rw [h.first, hw]
  marked v hv := by
    rcases h.marked v hv with hv | hv
    · rcases getElem_set hv with ⟨rfl, -⟩ | hv
      · refine .inr ⟨hh, fun hne => head_eq_nil h.first ?_⟩
        have : ways P points pc' i s' ≠ [] := fun he => hne (ways_nil hh _ _ (hw.trans he))
        simp [this]
      · exact .inl hv
    · exact .inr hv
  old v j hv := by
    rcases h.old v j hv with hv | hv
    · exact .inl hv
    · rcases getElem_set hv with ⟨-, h⟩ | hv
      · exact .inl h
      · exact .inr hv
  length := by rw [h.length, List.length_set]
  left := by have := h.left; have := unmarked_set hpc hm; omega
  threads := h.threads

theorem Added.none {i : Nat} {t : Thread} {L : List Thread} {M : Marks} (hpc : t.pc < M.length)
    (hm : M[t.pc]? ≠ some (some i)) (hh : Halts P points t.pc i)
    (hw : ways P points t.pc i t.slots = []) :
    Added P points i t L M L (M.set t.pc (some i)) where
  first := by rw [hw, List.append_nil]
  marked v hv := by
    rcases getElem_set hv with ⟨rfl, -⟩ | hv
    · exact .inr ⟨hh, fun hne => absurd (ways_nil hh _ _ hw) hne⟩
    · exact .inl hv
  old v j hv := by
    rcases getElem_set hv with ⟨-, h⟩ | hv
    · exact .inl h
    · exact .inr hv
  length := List.length_set
  left := by have := unmarked_set hpc hm; omega
  threads _ h := .inl h

theorem Added.push {i : Nat} {t : Thread} {L : List Thread} {M : Marks} (hpc : t.pc < M.length)
    (hm : M[t.pc]? ≠ some (some i)) (hh : Halts P points t.pc i) (hw : Waits P t.pc) :
    Added P points i t L M (L ++ [t]) (M.set t.pc (some i)) where
  first := by simp [values]
  marked v hv := by
    rcases getElem_set hv with ⟨rfl, -⟩ | hv
    · refine .inr ⟨hh, fun hne => ?_⟩
      have : ways P points t.pc i t.slots ≠ [] := fun he => hne (ways_nil hh _ _ he)
      simp [values, this]
    · exact .inl hv
  old v j hv := by
    rcases getElem_set hv with ⟨-, h⟩ | hv
    · exact .inl h
    · exact .inr hv
  length := List.length_set
  left := by have := unmarked_set hpc hm; omega
  threads u h := by
    rcases List.mem_append.1 h with h | h
    · exact .inl h
    · cases List.mem_singleton.1 h; exact .inr ⟨hh, hw⟩

/-- `add` leads to what the list and the thread lead to. The list already leads to a match when
an instruction with a mark does, but for those that take more than `n` turns to try, which are
the ones that `add` is in the middle of. -/
theorem add_spec (i : Nat) : ∀ (n m : Nat) (t : Thread) (L : List Thread) (M : Marks) (x : List Slots),
    run P points n t.pc i t.slots = some x → unmarked i M < m → M.length = P.length →
    (∀ v y, M[v]? = some (some i) → run P points n v i [] = some y → ways P points v i [] ≠ [] →
      values P points i L ≠ []) →
    Added P points i t L M (add P points i m t (L, M)).1 (add P points i m t (L, M)).2 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro m t L M x hx hu hl pre
    by_cases hs : ∃ y, run P points n t.pc i t.slots = some y
    · obtain ⟨y, hy⟩ := hs
      exact ih m t L M y hy hu hl fun v y hv h => pre v y hv (run_succ P points h)
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hh : Halts P points t.pc i := .of hx
    unfold add
    by_cases hc : M.length ≤ t.pc ∨ M[t.pc]? = some (some i)
    · rw [ite_eq_left hc]
      refine ⟨?_, fun v hv => .inl hv, fun v j hv => .inr hv, rfl, Nat.le_refl _, fun u h => .inl h⟩
      dsimp only
      by_cases hw : ways P points t.pc i t.slots = []
      · rw [hw, List.append_nil]
      · rcases hc with hc | hc
        · exact absurd (ways_out (List.getElem?_eq_none (by omega))).1 hw
        · have hne : values P points i L ≠ [] := by
            have h0 := run_shape P points (n + 1) t.pc i t.slots []
            rw [hx] at h0
            cases hy : run P points (n + 1) t.pc i [] with
            | none => rw [hy] at h0; cases h0
            | some y => exact pre _ _ hc hy fun he => hw (ways_nil hh _ _ he)
          cases hv : values P points i L with
          | nil => exact absurd hv hne
          | cons a l => rfl
    rw [ite_eq_right hc]
    obtain ⟨hpc, hm⟩ := not_or.1 hc
    have hpc : t.pc < M.length := by omega
    have hu' := unmarked_set hpc hm
    have hl' : (M.set t.pc (some i)).length = P.length := by rw [List.length_set, hl]
    have pre' : ∀ v y, (M.set t.pc (some i))[v]? = some (some i) → run P points n v i [] = some y →
        ways P points v i [] ≠ [] → values P points i L ≠ [] := by
      intro v y hv hy hne
      rcases getElem_set hv with ⟨rfl, -⟩ | hv
      · have h0 := run_shape P points n t.pc i [] t.slots
        rw [hy] at h0
        cases h : run P points n t.pc i t.slots with
        | none => rw [h] at h0; cases h0
        | some z => exact absurd ⟨z, h⟩ hs
      · exact pre v y hv (run_succ P points hy) hne
    unfold run at hx
    dsimp only
    split
    · rename_i to hop
      rw [hop] at hx
      have := ih m ⟨to, t.slots⟩ L _ x hx (by omega) hl' pre'
      exact this.one hpc hm hh ((ways_jump hop (.of hx)).2 _)
    · rename_i a b hop
      rw [hop] at hx
      dsimp only at hx
      split at hx
      · rename_i xa xb ha hb
        have h1 := ih m ⟨a, t.slots⟩ L _ xa ha (by omega) hl' pre'
        generalize add P points i m ⟨a, t.slots⟩ (L, M.set t.pc (some i)) = st at h1 ⊢
        obtain ⟨L1, M1⟩ := st
        dsimp only at h1
        have h2 := ih m ⟨b, t.slots⟩ L1 M1 xb hb (by have := h1.left; omega) (by rw [h1.length, hl'])
          (fun v y hv hy hne => by
            rcases h1.marked v hv with hv | hv
            · exact h1.nonempty (pre' v y hv hy hne)
            · exact hv.2 hne)
        have hw := (ways_split hop (.of ha) (.of hb)).2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2.first, hw, ← List.append_assoc]; exact head_append h1.first _
        · intro v hv
          rcases h2.marked v hv with hv | hv
          · rcases h1.marked v hv with hv | hv
            · rcases getElem_set hv with ⟨rfl, -⟩ | hv
              · refine .inr ⟨hh, fun hne => head_eq_nil h2.first fun he => ?_⟩
                obtain ⟨he1, he2⟩ := List.append_eq_nil_iff.1 he
                have he3 := List.head?_eq_none_iff.1 ((congrArg List.head? he1).symm.trans h1.first).symm
                have he4 := (List.append_eq_nil_iff.1 he3).2
                refine hne (ways_nil hh t.slots [] ?_)
                rw [hw, he4]; exact he2
              · exact .inl hv
            · exact .inr ⟨hv.1, fun hne => h2.nonempty (hv.2 hne)⟩
          · exact .inr hv
        · intro v j hv
          rcases h2.old v j hv with hv | hv
          · exact .inl hv
          · rcases h1.old v j hv with hv | hv
            · exact .inl hv
            · rcases getElem_set hv with ⟨-, h⟩ | hv
              · exact .inl h
              · exact .inr hv
        · rw [h2.length, h1.length, List.length_set]
        · have := h2.left; have := h1.left; omega
        · intro u hu
          rcases h2.threads u hu with hu | hu
          · exact h1.threads u hu
          · exact .inr hu
      · cases hx
    · rename_i k hop
      rw [hop] at hx
      have := ih m ⟨t.pc + 1, t.slots.set k (some i)⟩ L _ x hx (by omega) hl' pre'
      exact this.one hpc hm hh ((ways_save hop (.of hx)).2 _)
    · rename_i w hop
      rw [hop] at hx
      dsimp only at hx
      split at hx
      · rename_i hw
        rw [ite_eq_left hw]
        have := ih m ⟨t.pc + 1, t.slots⟩ L _ x hx (by omega) hl' pre'
        refine this.one hpc hm hh ?_
        rw [(ways_assert hop fun _ => .of hx).2, ite_eq_left hw]
      · rename_i hw
        rw [ite_eq_right hw]
        exact .none hpc hm hh (by rw [(ways_assert hop fun h => absurd h hw).2, ite_eq_right hw])
    · rename_i h1 h2 h3 h4
      refine .push hpc hm hh ?_
      cases hop : P[t.pc]? with
      | none => rw [List.getElem?_eq_none_iff] at hop; omega
      | some op =>
        cases op with
        | cls rs => exact .inr ⟨rs, hop⟩
        | done => exact .inl hop
        | jump to => exact absurd hop (h1 to)
        | split a b => exact absurd hop (h2 a b)
        | save k => exact absurd hop (h3 k)
        | assert w => exact absurd hop (h4 w)

/-! ## The loop -/

/-- What holds of a list and its marks between two additions at the position `i`. -/
structure Ok (P : List Op) (points : List Nat) (i : Nat) (L : List Thread) (M : Marks) : Prop where
  length : M.length = P.length
  marked : ∀ v, M[v]? = some (some i) → ways P points v i [] ≠ [] → values P points i L ≠ []
  old : ∀ v j : Nat, M[v]? = some (some j) → j ≤ i
  threads : ∀ u ∈ L, Halts P points u.pc i ∧ Waits P u.pc

theorem Ok.add {i : Nat} {t : Thread} {L : List Thread} {M : Marks} (h : Ok P points i L M)
    (ht : Halts P points t.pc i) :
    let r := Regex.add P points i (P.length + 1) t (L, M)
    Ok P points i r.1 r.2 ∧
      (values P points i r.1).head? = (values P points i L ++ ways P points t.pc i t.slots).head? := by
  obtain ⟨n, x, hx⟩ := ht.run t.slots
  have hu : unmarked i M < P.length + 1 := by
    have : unmarked i M ≤ M.length := List.countP_le_length
    have := h.length; omega
  have := add_spec i n _ t L M x hx hu h.length fun v _ hv _ => h.marked v hv
  refine ⟨⟨by rw [this.length, h.length], fun v hv hne => ?_, fun v j hv => ?_, fun u hu => ?_⟩,
    this.first⟩
  · rcases this.marked v hv with hv | hv
    · exact this.nonempty (h.marked v hv hne)
    · exact hv.2 hne
  · rcases this.old v j hv with hv | hv
    · omega
    · exact h.old v j hv
  · rcases this.threads u hu with hu | hu
    · exact h.threads u hu
    · exact hu

theorem turn_spec {i : Nat} (ts : List Thread) (L : List Thread) (M : Marks)
    (h : Ok P points (i + 1) L M) (ht : ∀ u ∈ ts, Halts P points u.pc i ∧ Waits P u.pc) :
    let r := turn P points i ts (L, M)
    Ok P points (i + 1) r.1.1 r.1.2 ∧
      (values P points (i + 1) r.1.1 ++ r.2.toList).head? =
        (values P points (i + 1) L ++ values P points i ts).head? := by
  induction ts generalizing L M with
  | nil => exact ⟨h, rfl⟩
  | cons t ts ih =>
    have ih := fun L M h => ih L M h fun u hu => ht u (by simp [hu])
    obtain ⟨hh, hw⟩ := ht t (by simp)
    have hv : values P points i (t :: ts) = ways P points t.pc i t.slots ++ values P points i ts := by
      simp [values]
    rw [hv]
    unfold turn
    rcases hw with hop | ⟨rs, hop⟩ <;> rw [hop] <;> dsimp only
    · refine ⟨h, ?_⟩
      rw [(ways_done hop).1]
      cases values P points (i + 1) L <;> rfl
    · by_cases hc : hit points rs i = true
      · have hh' : Halts P points (t.pc + 1) (i + 1) := by
          obtain ⟨n, x, hx⟩ := hh
          cases n with
          | zero => cases hx
          | succ n =>
            unfold run at hx
            rw [hop] at hx; dsimp only at hx; rw [ite_eq_left hc] at hx
            exact .of hx
        obtain ⟨h1, h2⟩ := h.add (t := ⟨t.pc + 1, t.slots⟩) hh'
        obtain ⟨h3, h4⟩ := ih _ _ h1
        rw [ite_eq_left hc, (ways_cls hop fun _ => hh').2, ite_eq_left hc]
        refine ⟨h3, h4.trans ?_⟩
        rw [← List.append_assoc]; exact head_append h2 _
      · obtain ⟨h3, h4⟩ := ih _ _ h
        rw [ite_eq_right hc, (ways_cls hop fun h => absurd h hc).2, ite_eq_right hc]
        exact ⟨h3, h4⟩

theorem turn_end {i : Nat} (h : points[i]? = none) (ts : List Thread) (st : List Thread × Marks) :
    (turn P points i ts st).1 = st := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold turn
    split
    · rfl
    · rw [show hit points _ i = false from by unfold hit; rw [h]; rfl]; exact ih
    · exact ih

theorem loop_spec {empty : Slots} (h0 : ∀ j, Halts P points 0 j) :
    ∀ (n i : Nat) (now : List Thread) (M : Marks) (found : Option Slots), n + i = points.length + 1 →
      Ok P points i now M → (n = 0 → now = []) →
      loop P points empty n i now M found =
        (values P points i now ++ (found.toList ++ if found = none then
          (List.range' (i + 1) (points.length - i)).flatMap fun j => ways P points 0 j empty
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
    have hnext : Ok P points (i + 1) [] M := by
      refine ⟨hok.length, fun v hv => ?_, fun v j hv => ?_, fun _ h => by cases h⟩
      · have := hok.old v _ hv; omega
      · have := hok.old v _ hv; omega
    obtain ⟨h1, h2⟩ := turn_spec now [] M hnext hok.threads
    have hend : n = 0 → (turn P points i now ([], M)).1.1 = [] := fun hn => by
      rw [turn_end (List.getElem?_eq_none (by omega))]
    generalize turn P points i now ([], M) = r at h1 h2 hend
    obtain ⟨⟨next, M'⟩, hit⟩ := r
    dsimp only at h1 h2 hend ⊢
    have h2 : (values P points (i + 1) next ++ hit.toList).head? = (values P points i now).head? := by
      rw [h2]; rfl
    cases hit with
    | some s =>
      simp only [Option.some_or, reduceCtorEq, false_and, ↓reduceIte]
      rw [ih (i + 1) next M' (some s) (by omega) h1 hend]
      simp only [reduceCtorEq, ↓reduceIte, List.append_nil]
      rw [h2]
      have : values P points i now ≠ [] := head_eq_nil h2.symm (by simp)
      rw [List.head?_append]
      cases hv : values P points i now with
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
theorem search_eq {empty : Slots} {start : Nat} (h0 : ∀ j, Halts P points 0 j)
    (hs : start ≤ points.length) : search P points empty start =
      ((List.range' start (points.length + 1 - start)).flatMap fun j =>
        ways P points 0 j empty).head? := by
  have hok : Ok P points start [] (List.replicate P.length none) := by
    refine ⟨List.length_replicate, fun v hv => ?_, fun v j hv => ?_, fun _ h => by cases h⟩ <;>
    · rw [List.getElem?_replicate] at hv
      split at hv <;> cases hv
  obtain ⟨h1, h2⟩ := hok.add (t := ⟨0, empty⟩) (h0 start)
  unfold search
  dsimp only
  rw [loop_spec h0 _ start _ _ none (by omega) h1 (by omega)]
  simp only [↓reduceIte, Option.toList_none, List.nil_append]
  rw [show points.length + 1 - start = points.length - start + 1 by omega, List.range'_succ,
    List.flatMap_cons]
  exact head_append (h2.trans rfl) _

end Stilt.Library.Regex
