import Stilt.Library.Json.Strings

/-!
# What `parse` reads

`value`, `array` and `object` of `std.json` read exactly the texts of the grammar, each as the
value that it stands for (std.json-parsing). `reads_ok` says that what they read is JSON, and
`reads_append` that they read all of it, given two turns for each byte.
-/

namespace Stilt.Library.Json

theorem word_null : ∀ b ∈ nullText, b ≠ 0 := by decide
theorem word_true : ∀ b ∈ trueText, b ≠ 0 := by decide
theorem word_false : ∀ b ∈ falseText, b ≠ 0 := by decide

/-! ## What is read is JSON -/

theorem Reads.space_elements {d : Nat} {vs : List Value} {a w : List Nat} (ha : Ws a)
    (h : Reads d (.elements vs) w) : Reads d (.elements vs) (a ++ w) := by
  generalize hi : Item.elements vs = it at h
  cases h with
  | element h1 h2 h3 =>
    cases hi; rw [← List.append_assoc]; exact .element (ha.append h1) h2 h3
  | elements h1 h2 h3 h4 =>
    cases hi; rw [← List.append_assoc]; exact .elements (ha.append h1) h2 h3 h4
  | _ => cases hi

theorem Reads.space_members {d : Nat} {ms : List (List Nat × Value)} {a w : List Nat} (ha : Ws a)
    (h : Reads d (.members ms) w) : Reads d (.members ms) (a ++ w) := by
  generalize hi : Item.members ms = it at h
  cases h with
  | member h1 h2 h3 h4 h5 h6 =>
    cases hi; rw [← List.append_assoc]; exact .member (ha.append h1) h2 h3 h4 h5 h6
  | members h1 h2 h3 h4 h5 h6 h7 =>
    cases hi; rw [← List.append_assoc]; exact .members (ha.append h1) h2 h3 h4 h5 h6 h7
  | _ => cases hi

theorem reads_ok (turns : Nat) :
    (∀ d r v s, d ≤ 512 → value turns d r = .ok (v, s) →
      ∃ a w, Ws a ∧ Reads d (.value v) w ∧ r = a ++ (w ++ s)) ∧
    (∀ d items r vs s, d ≤ 512 → array turns d items r = .ok (vs, s) →
      ∃ us w, vs = items ++ us ∧ Reads d (.elements us) w ∧ r = w ++ 93 :: s) ∧
    ∀ d members r ms s, d ≤ 512 → object turns d members r = .ok (ms, s) →
      ∃ us w, ms = members ++ us ∧ Reads d (.members us) w ∧ r = w ++ 125 :: s := by
  induction turns with
  | zero =>
    exact ⟨fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => by cases h⟩
  | succ turns ih =>
    obtain ⟨ihv, iha, iho⟩ := ih
    refine ⟨fun d r v s hd h => ?_, fun d items r vs s hd h => ?_, fun d members r ms s hd h => ?_⟩
    · unfold value at h
      dsimp only at h
      obtain ⟨a, ha, hr, -⟩ := space_spec r
      generalize space r = q at *
      subst hr
      split at h
      · cases h
      rename_i h512
      split at h
      · replace h := map_ok.1 h
        obtain ⟨⟨⟨⟩, s'⟩, hw, h⟩ := h
        cases h
        exact ⟨a, nullText, ha, .null, by rw [(word_ok word_null).1 hw]⟩
      split at h
      · replace h := map_ok.1 h
        obtain ⟨⟨⟨⟩, s'⟩, hw, h⟩ := h
        cases h
        exact ⟨a, trueText, ha, .true, by rw [(word_ok word_true).1 hw]⟩
      split at h
      · replace h := map_ok.1 h
        obtain ⟨⟨⟨⟩, s'⟩, hw, h⟩ := h
        cases h
        exact ⟨a, falseText, ha, .false, by rw [(word_ok word_false).1 hw]⟩
      split at h
      · rename_i h34
        replace h := map_ok.1 h
        obtain ⟨⟨t, s'⟩, hw, h⟩ := h
        cases h
        obtain ⟨w, hc, rfl⟩ := string_ok h34 hw
        exact ⟨a, _, ha, .text hc, by simp⟩
      split at h
      · rename_i h91
        have hq := of_peek h91 (by decide)
        have hd' : d < 512 := by
          have : ¬ d = 512 := fun h => h512 ⟨.inl h91, h⟩
          omega
        obtain ⟨b, hb, ht, -⟩ := space_spec q.tail
        generalize space q.tail = q' at *
        split at h
        · rename_i h93
          cases h
          refine ⟨a, _, ha, .noElements hd' hb, ?_⟩
          rw [hq, ht]; conv => lhs; rw [of_peek h93 (by decide)]
          simp
        · replace h := map_ok.1 h
          obtain ⟨⟨vs, s'⟩, hw, h⟩ := h
          cases h
          obtain ⟨us, w, rfl, hus, rfl⟩ := iha _ _ _ _ _ (by omega) hw
          refine ⟨a, _, ha, .array hd' (hus.space_elements hb), ?_⟩
          rw [hq, ht]; simp
      split at h
      · rename_i h123
        have hq := of_peek h123 (by decide)
        have hd' : d < 512 := by
          have : ¬ d = 512 := fun h => h512 ⟨.inr h123, h⟩
          omega
        obtain ⟨b, hb, ht, -⟩ := space_spec q.tail
        generalize space q.tail = q' at *
        split at h
        · rename_i h125
          cases h
          refine ⟨a, _, ha, .noMembers hd' hb, ?_⟩
          rw [hq, ht]; conv => lhs; rw [of_peek h125 (by decide)]
          simp
        · replace h := map_ok.1 h
          obtain ⟨⟨vs, s'⟩, hw, h⟩ := h
          cases h
          obtain ⟨us, w, rfl, hus, rfl⟩ := iho _ _ _ _ _ (by omega) hw
          refine ⟨a, _, ha, .object hd' (hus.space_members hb), ?_⟩
          rw [hq, ht]; simp
      split at h
      · obtain ⟨w, hw, rfl, rfl⟩ := number_ok h
        exact ⟨a, w, ha, .number hw, rfl⟩
      · cases h
    · unfold array at h
      replace h := bind_ok.1 h
      obtain ⟨⟨v, r1⟩, h1, h⟩ := h
      obtain ⟨a, w, ha, hv, rfl⟩ := ihv _ _ _ _ hd h1
      obtain ⟨b, hb, ht, -⟩ := space_spec r1
      dsimp only at h
      generalize space r1 = q at *
      subst ht
      split at h
      · rename_i h93
        cases h
        refine ⟨[v], _, rfl, .element ha hv hb, ?_⟩
        conv => lhs; rw [of_peek h93 (by decide)]
        simp
      split at h
      · cases h
      · rename_i h44
        obtain ⟨us, w', rfl, hus, ht⟩ := iha _ _ _ _ _ hd h
        refine ⟨v :: us, _, by simp, .elements ha hv hb hus, ?_⟩
        rw [of_peek (Decidable.not_not.1 h44) (by decide), ht]; simp
    · unfold object at h
      obtain ⟨a, ha, hr, -⟩ := space_spec r
      dsimp only at h
      generalize space r = q at *
      subst hr
      split at h
      · cases h
      rename_i h34
      replace h := bind_ok.1 h
      obtain ⟨⟨t, r1⟩, h1, h⟩ := h
      obtain ⟨k, hk, rfl⟩ := string_ok (Decidable.not_not.1 h34) h1
      obtain ⟨b, hb, ht, -⟩ := space_spec r1
      dsimp only at h
      generalize space r1 = q at *
      subst ht
      split at h
      · cases h
      rename_i h58
      replace h := bind_ok.1 h
      obtain ⟨⟨v, r2⟩, h2, h⟩ := h
      obtain ⟨c, w, hc, hv, h3⟩ := ihv _ _ _ _ hd h2
      obtain ⟨e, he, ht, -⟩ := space_spec r2
      have hq := of_peek (Decidable.not_not.1 h58) (by decide)
      rw [h3] at hq
      dsimp only at h
      generalize space r2 = q' at *
      subst ht
      split at h
      · rename_i h125
        cases h
        refine ⟨[(t, v)], _, rfl, .member ha hk hb hc hv he, ?_⟩
        rw [hq]; conv => lhs; rw [of_peek h125 (by decide)]
        simp
      split at h
      · cases h
      · rename_i h44
        obtain ⟨us, w', rfl, hus, ht⟩ := iho _ _ _ _ _ hd h
        refine ⟨(t, v) :: us, _, by simp, .members ha hk hb hc hv he hus, ?_⟩
        rw [hq, of_peek (Decidable.not_not.1 h44) (by decide), ht]; simp

/-! ## All JSON is read -/

theorem Number.head {w : List Nat} (h : Number w) :
    ∃ b w', w = b :: w' ∧ (b = 45 ∨ isDigit b = true) := by
  obtain ⟨sign, w1, w2, w3, hs, h1, -, -, rfl⟩ := h
  rcases hs with rfl | rfl
  · rcases h1 with rfl | ⟨⟨hn, hd⟩, -⟩
    · exact ⟨48, _, rfl, .inr rfl⟩
    · cases w1 with
      | nil => exact absurd rfl hn
      | cons b w1 => exact ⟨b, _, rfl, .inr (hd b (by simp))⟩
  · exact ⟨45, _, rfl, .inl rfl⟩

/-- The byte that a value begins with. -/
theorem reads_head {d : Nat} {v : Value} {w : List Nat} (h : Reads d (.value v) w) :
    ∃ b w', w = b :: w' ∧ isSpace b = false ∧ b ≠ 93 ∧ b ≠ 125 := by
  generalize hi : Item.value v = it at h
  cases h with
  | number hw =>
    obtain ⟨b, w', rfl, hb⟩ := hw.head
    refine ⟨b, w', rfl, ?_, ?_, ?_⟩
    · rcases hb with rfl | hb
      · rfl
      · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
        simp [isSpace]; omega
    all_goals
      rcases hb with rfl | hb
      · decide
      · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
  | element | elements | member | members => cases hi
  | _ => exact ⟨_, _, rfl, rfl, by decide, by decide⟩

theorem follow_of {b r : List Nat} {c : Nat} (hb : Ws b) (hc : c = 44 ∨ c = 93 ∨ c = 125) :
    Follow (b ++ c :: r) := by
  intro x hx
  cases b with
  | nil => cases hx; exact .inr hc
  | cons y b => cases hx; exact .inl (hb _ (by simp))

theorem follow_ws {b : List Nat} (hb : Ws b) : Follow b := fun x hx =>
  .inl (hb x (List.mem_of_mem_head? hx))

theorem stops_cons {b : Nat} {r : List Nat} (h : isSpace b = false) : Stops isSpace (b :: r) :=
  fun _ hx => by cases hx; exact h

theorem space_idem {a r : List Nat} (ha : Ws a) (hr : Stops isSpace r) :
    space (a ++ r) = space r := by
  rw [space_append ha hr]; exact (space_append ws_nil hr).symm

theorem value_space {turns d : Nat} {a r : List Nat} (ha : Ws a) (hr : Stops isSpace r) :
    value (turns + 1) d (a ++ r) = value (turns + 1) d r := by
  unfold value; rw [space_idem ha hr]

theorem array_space {turns d : Nat} {items : List Value} {a r : List Nat} (ha : Ws a)
    (hr : Stops isSpace r) :
    array (turns + 2) d items (a ++ r) = array (turns + 2) d items r := by
  unfold array; rw [value_space ha hr]

theorem object_space {turns d : Nat} {members : List (List Nat × Value)} {a r : List Nat}
    (ha : Ws a) (hr : Stops isSpace r) :
    object (turns + 1) d members (a ++ r) = object (turns + 1) d members r := by
  unfold object; rw [space_idem ha hr]

theorem value_number {turns d b : Nat} {r : List Nat} (hb : b = 45 ∨ isDigit b = true) :
    value (turns + 1) d (b :: r) = number (b :: r) := by
  have : b = 45 ∨ b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨
      b = 57 := by
    rcases hb with hb | hb
    · exact .inl hb
    · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem value_array {turns d : Nat} {r : List Nat} (hd : d < 512) :
    value (turns + 1) d (91 :: r) =
      if peek (space r) = 93 then .ok (.array [], (space r).tail)
      else (array turns (d + 1) [] (space r)).map fun p => (.array p.1, p.2) := by
  unfold value
  exact (ite_eq_right fun h => by omega).trans rfl

theorem value_object {turns d : Nat} {r : List Nat} (hd : d < 512) :
    value (turns + 1) d (123 :: r) =
      if peek (space r) = 125 then .ok (.object [], (space r).tail)
      else (object turns (d + 1) [] (space r)).map fun p => (.object p.1, p.2) := by
  unfold value
  exact (ite_eq_right fun h => by omega).trans rfl

/-- What a reader does with an item of the grammar, given two turns for each byte. -/
def Reader (d : Nat) (w : List Nat) : Item → Prop
  | .value v => ∀ turns a s, Ws a → 2 * w.length ≤ turns → Follow s →
      value turns d (a ++ (w ++ s)) = .ok (v, s)
  | .elements vs => ∀ turns items s, 2 * w.length + 1 ≤ turns →
      array turns d items (w ++ 93 :: s) = .ok (items ++ vs, s) ∧ peek (space (w ++ 93 :: s)) ≠ 93 ∧
        array turns d items (space (w ++ 93 :: s)) = array turns d items (w ++ 93 :: s)
  | .members ms => ∀ turns members s, 2 * w.length + 1 ≤ turns →
      object turns d members (w ++ 125 :: s) = .ok (members ++ ms, s) ∧
        peek (space (w ++ 125 :: s)) ≠ 125 ∧
        object turns d members (space (w ++ 125 :: s)) = object turns d members (w ++ 125 :: s)

theorem array_head {d turns : Nat} {v : Value} {items : List Value} {a w r : List Nat} (ha : Ws a)
    (hv : Reads d (.value v) w) (ht : 2 ≤ turns) :
    peek (space (a ++ (w ++ r))) ≠ 93 ∧
      array turns d items (space (a ++ (w ++ r))) = array turns d items (a ++ (w ++ r)) := by
  obtain ⟨b, w', rfl, h1, h2, -⟩ := (reads_head hv)
  have hs : Stops isSpace (b :: w' ++ r) := stops_cons h1
  obtain ⟨t, rfl⟩ : ∃ t, turns = t + 2 := ⟨turns - 2, by omega⟩
  rw [space_append ha hs, array_space ha hs]
  exact ⟨h2, rfl⟩

theorem object_head {d turns : Nat} {members : List (List Nat × Value)} {a r : List Nat} (ha : Ws a)
    (ht : 1 ≤ turns) :
    peek (space (a ++ 34 :: r)) ≠ 125 ∧
      object turns d members (space (a ++ 34 :: r)) = object turns d members (a ++ 34 :: r) := by
  have hs : Stops isSpace (34 :: r) := stops_cons rfl
  obtain ⟨t, rfl⟩ : ∃ t, turns = t + 1 := ⟨turns - 1, by omega⟩
  rw [space_append ha hs, object_space ha hs]
  exact ⟨(show (34 : Nat) ≠ 125 by decide), rfl⟩

/-- The first member of an object, up to what follows its value. -/
theorem object_member {d turns : Nat} {v : Value} {members : List (List Nat × Value)}
    {a k t b c w e r : List Nat} {x : Nat} (ha : Ws a) (hk : Chars k t) (hb : Ws b)
    (hv : value turns d (c ++ (w ++ (e ++ x :: r))) = .ok (v, e ++ x :: r)) (he : Ws e)
    (hx : isSpace x = false) :
    object (turns + 1) d members (a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e ++ x :: r)))))) =
      if x = 125 then .ok (members ++ [(t, v)], r)
      else if x ≠ 44 then .error (x :: r)
      else object turns d (members ++ [(t, v)]) r := by
  conv => lhs; unfold object
  dsimp only
  rw [space_append ha (stops_cons rfl), ite_eq_right (fun h => h rfl), string_append hk]
  simp only [bind, Except.bind]
  rw [space_append hb (stops_cons rfl), ite_eq_right (fun h => h rfl), List.tail_cons, hv]
  dsimp only
  rw [space_append he (stops_cons hx), peek_cons, List.tail_cons]

theorem turn {turns : Nat} (n : Nat) (h : n + 1 ≤ turns) : ∃ t, turns = t + 1 ∧ n ≤ t :=
  ⟨turns - 1, by omega, by omega⟩

theorem reads_append {d : Nat} {it : Item} {w : List Nat} (h : Reads d it w) : Reader d w it := by
  induction h with
  | null =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (7) ht
    rw [value_space (r := nullText ++ s) ha (stops_cons (b := 110) rfl)]; rfl
  | true =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (7) ht
    rw [value_space (r := trueText ++ s) ha (stops_cons (b := 116) rfl)]; rfl
  | false =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (9) ht
    rw [value_space (r := falseText ++ s) ha (stops_cons (b := 102) rfl)]; rfl
  | @number d w hw =>
    intro turns a s ha ht hs
    have hn := number_append hw hs
    obtain ⟨b, w', rfl, hb⟩ := hw.head
    obtain ⟨_, _, e, h1, _, _⟩ := reads_head (Reads.number (d := d) hw)
    cases e
    obtain ⟨t, rfl, -⟩ := turn (1) (Nat.le_trans (by simp; omega) ht)
    rw [value_space (r := b :: w' ++ s) ha (stops_cons h1)]
    exact (value_number hb).trans hn
  | @text d w u hw =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (1) (Nat.le_trans (by simp; omega) ht)
    have := string_append hw s
    have he : 34 :: (w ++ [34]) ++ s = 34 :: (w ++ 34 :: s) := by simp
    rw [he, value_space ha (stops_cons rfl)]
    show (string (34 :: (w ++ 34 :: s))).map _ = _
    rw [this]; rfl
  | @noElements d b hd hb =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (1) (Nat.le_trans (by simp; omega) ht)
    have he : 91 :: (b ++ [93]) ++ s = 91 :: (b ++ 93 :: s) := by simp
    rw [he, value_space ha (stops_cons rfl), value_array hd, space_append hb (stops_cons rfl)]
    rfl
  | @array d vs w hd _ ih =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, ht⟩ := turn (2 * w.length + 3) (Nat.le_trans (by simp; omega) ht)
    obtain ⟨h1, h2, h3⟩ := ih t [] s (by omega)
    have he : 91 :: (w ++ [93]) ++ s = 91 :: (w ++ 93 :: s) := by simp
    rw [he, value_space ha (stops_cons rfl), value_array hd, ite_eq_right h2, h3, h1]
    rfl
  | @noMembers d b hd hb =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, -⟩ := turn (1) (Nat.le_trans (by simp; omega) ht)
    have he : 123 :: (b ++ [125]) ++ s = 123 :: (b ++ 125 :: s) := by simp
    rw [he, value_space ha (stops_cons rfl), value_object hd, space_append hb (stops_cons rfl)]
    rfl
  | @object d ms w hd _ ih =>
    intro turns a s ha ht hs
    obtain ⟨t, rfl, ht⟩ := turn (2 * w.length + 3) (Nat.le_trans (by simp; omega) ht)
    obtain ⟨h1, h2, h3⟩ := ih t [] s (by omega)
    have he : 123 :: (w ++ [125]) ++ s = 123 :: (w ++ 125 :: s) := by simp
    rw [he, value_space ha (stops_cons rfl), value_object hd, ite_eq_right h2, h3, h1]
    rfl
  | @element d a v w b ha hv hb ih =>
    intro turns items s ht
    have hl := (reads_head hv)
    simp only [List.length_append] at ht
    have hn : 2 * w.length + 1 ≤ turns := by omega
    obtain ⟨t, rfl, hm⟩ := turn _ hn
    have he : a ++ (w ++ b) ++ 93 :: s = a ++ (w ++ (b ++ 93 :: s)) := by simp
    have hw : 1 ≤ w.length := by obtain ⟨_, _, rfl, -⟩ := hl; simp
    rw [he]
    refine ⟨?_, array_head ha hv (by omega)⟩
    unfold array
    rw [ih t a _ ha hm (follow_of hb (.inr (.inl rfl)))]
    simp only [bind, Except.bind]
    rw [space_append hb (stops_cons rfl)]
    rfl
  | @elements d a v w b vs w' ha hv hb _ ih ih' =>
    intro turns items s ht
    have hl := (reads_head hv)
    simp only [List.length_append, List.length_cons] at ht
    obtain ⟨t, rfl, ht⟩ := turn (2 * (a.length + (w.length + (b.length + (w'.length + 1))))) ht
    have he : a ++ (w ++ (b ++ 44 :: w')) ++ 93 :: s = a ++ (w ++ (b ++ 44 :: (w' ++ 93 :: s))) := by
      simp
    have hw : 1 ≤ w.length := by obtain ⟨_, _, rfl, -⟩ := hl; simp
    rw [he]
    refine ⟨?_, array_head ha hv (by omega)⟩
    unfold array
    rw [ih t a _ ha (by omega) (follow_of hb (.inl rfl))]
    simp only [bind, Except.bind]
    rw [space_append hb (stops_cons rfl), peek_cons, ite_eq_right (by decide),
      ite_eq_right (by decide), List.tail_cons, (ih' t (items ++ [v]) s (by omega)).1]
    simp
  | @member d a k t b c v w e ha hk hb hc hv he ih =>
    intro turns members s ht
    simp only [List.length_append, List.length_cons] at ht
    have hn : 2 * w.length + 1 ≤ turns := by omega
    obtain ⟨n, rfl, hm⟩ := turn _ hn
    have h1 : a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ e)))) ++ 125 :: s =
      a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e ++ 125 :: s))))) := by simp
    rw [h1]
    refine ⟨?_, object_head ha (by omega)⟩
    rw [object_member ha hk hb (ih n c _ hc hm (follow_of he (.inr (.inr rfl)))) he rfl]
    rfl
  | @members d a k t b c v w e ms w' ha hk hb hc hv he _ ih ih' =>
    intro turns members s ht
    simp only [List.length_append, List.length_cons] at ht
    have hn : 2 * w.length + 2 * w'.length + 1 + 1 ≤ turns := by omega
    obtain ⟨n, rfl, hm⟩ := turn _ hn
    have h1 : a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e ++ 44 :: w'))))) ++ 125 :: s =
      a ++ 34 :: (k ++ 34 :: (b ++ 58 :: (c ++ (w ++ (e ++ 44 :: (w' ++ 125 :: s)))))) := by simp
    rw [h1]
    refine ⟨?_, object_head ha (by omega)⟩
    rw [object_member ha hk hb (ih n c _ hc (by omega) (follow_of he (.inl rfl))) he rfl,
      ite_eq_right (by decide), ite_eq_right (by decide), (ih' n _ s (by omega)).1]
    simp

/-- `parse` reads exactly the JSON texts of RFC 8259 that nest at most 512 arrays and objects,
each as the value it stands for (std.json-parsing). -/
theorem parseBytes_ok {text : List Nat} {v : Value} : parseBytes text = .ok v ↔ Text text v := by
  unfold parseBytes
  constructor
  · intro h
    replace h := bind_ok.1 h
    obtain ⟨⟨u, r⟩, h1, h⟩ := h
    obtain ⟨a, w, ha, hw, rfl⟩ := (reads_ok _).1 _ _ _ _ (by omega) h1
    obtain ⟨c, hc, hr, -⟩ := space_spec r
    dsimp only at h
    split at h
    · cases h
    · rename_i hn
      cases h
      rw [Decidable.not_not.1 hn, List.append_nil] at hr
      exact ⟨a, w, c, ha, hw, hc, by rw [← hr]⟩
  · rintro ⟨a, w, c, ha, hw, hc, rfl⟩
    have h1 := reads_append hw (enough (a ++ (w ++ c))) a c ha
      (by simp [enough]; omega) (follow_ws hc)
    have h2 : space c = [] := by
      have := space_append (r := []) hc fun _ h => by cases h
      rwa [List.append_nil] at this
    rw [h1]
    simp only [bind, Except.bind, h2]; rfl

end Stilt.Library.Json
