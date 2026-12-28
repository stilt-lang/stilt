import Stilt.Library.Json.Escapes

/-!
# The strings of JSON

What `string` of `std.json` takes from the text and the text it makes of it, and where it
fails: at the first byte that no string of the grammar goes on with.
-/

namespace Stilt.Library.Json

/-- The loop of `string`, taking each byte as it comes rather than in pieces. -/
def chars : Nat → List Nat → List Nat → Read (List Nat)
  | 0, _, r => .error r
  | turns + 1, out, r =>
    if peek r = 34 then .ok (out, r.tail)
    else if peek r < 32 then .error r
    else if peek r = 92 then
      match escape r with
      | .error e => .error e
      | .ok (c, r) => chars turns (out ++ c) r
    else chars turns (out ++ [peek r]) r.tail

/-- The pieces of the text that `string` copies are its bytes between the escapes. -/
theorem stringLoop_eq (turns : Nat) (out q r : List Nat) :
    stringLoop turns out (q ++ r) r = chars turns (out ++ q) r := by
  induction turns generalizing out q r with
  | zero => rfl
  | succ turns ih =>
    unfold stringLoop chars
    have hp : (q ++ r).take ((q ++ r).length - r.length) = q := by
      rw [List.length_append, Nat.add_sub_cancel, List.take_left]
    dsimp only
    rw [hp]
    split
    · rfl
    split
    · rfl
    split
    · cases escape r with
      | error e => rfl
      | ok p =>
        have := ih (out ++ q ++ p.1) [] p.2
        rw [List.nil_append, List.append_nil] at this; exact this
    · rename_i h1 h2 h3
      have hr := of_peek (r := r) rfl (by omega)
      have := ih out (q ++ [peek r]) r.tail
      rw [List.append_assoc, List.singleton_append, ← hr, ← List.append_assoc] at this
      exact this

theorem string_eq (r : List Nat) : string r = chars (r.length + 1) [] r.tail := by
  have := stringLoop_eq (r.length + 1) [] [] r.tail
  rw [List.nil_append, List.append_nil] at this; exact this

theorem Escape.length {w c : List Nat} (h : Escape w c) : 2 ≤ w.length := by
  cases h <;> simp

theorem chars_ok {turns : Nat} {out r t s : List Nat} (h : chars turns out r = .ok (t, s)) :
    ∃ w c, Chars w c ∧ t = out ++ c ∧ r = w ++ 34 :: s := by
  induction turns generalizing out r with
  | zero => cases h
  | succ turns ih =>
    unfold chars at h
    split at h
    · rename_i h1; cases h
      exact ⟨[], [], .nil, by simp, of_peek h1 (by decide)⟩
    split at h
    · cases h
    split at h
    · rename_i h1 h2 h3
      cases he : escape r with
      | error e => rw [he] at h; cases h
      | ok p =>
        obtain ⟨c, r'⟩ := p
        rw [he] at h
        obtain ⟨w, hw, rfl⟩ := escape_ok h3 he
        obtain ⟨w', c', hc, rfl, rfl⟩ := ih h
        exact ⟨w ++ w', c ++ c', .escape hw hc, by simp, by simp⟩
    · rename_i h1 h2 h3
      obtain ⟨w', c', hc, rfl, hr⟩ := ih h
      refine ⟨peek r :: w', peek r :: c', .byte (by omega) h1 h3 hc, by simp, ?_⟩
      rw [List.cons_append, ← hr]; exact of_peek rfl (by omega)

theorem chars_append {w c : List Nat} (h : Chars w c) (s : List Nat) :
    ∀ (turns : Nat) (out : List Nat), w.length < turns →
      chars turns out (w ++ 34 :: s) = .ok (out ++ c, s) := by
  induction h with
  | nil =>
    intro turns out ht
    cases turns with
    | zero => omega
    | succ turns => rw [List.append_nil]; rfl
  | @byte b w t h1 h2 h3 _ ih =>
    intro turns out ht
    cases turns with
    | zero => omega
    | succ turns =>
      unfold chars
      rw [List.cons_append, peek_cons, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h3,
        List.tail_cons, ih turns _ (by simp only [List.length_cons] at ht; omega)]
      simp
  | @escape e c w t he _ ih =>
    intro turns out ht
    cases turns with
    | zero => omega
    | succ turns =>
      have h92 : peek (e ++ w ++ 34 :: s) = 92 := by cases he <;> rfl
      have hl := he.length
      unfold chars
      rw [h92, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
        List.append_assoc, escape_append he]
      dsimp only
      rw [ih turns _ (by rw [List.length_append] at ht; omega)]
      simp

theorem chars_error {turns : Nat} {out r e : List Nat} (hl : r.length < turns)
    (h : chars turns out r = .error e) :
    ∃ p w c, r = p ++ e ∧ p <+: w ++ [34] ∧ Chars w c := by
  induction turns generalizing out r with
  | zero => omega
  | succ turns ih =>
    unfold chars at h
    split at h
    · cases h
    split at h
    · cases h; exact ⟨[], [], [], rfl, List.nil_prefix, .nil⟩
    split at h
    · rename_i h1 h2 h3
      cases he : escape r with
      | error e' =>
        rw [he] at h; cases h
        obtain ⟨p, w, c, hr, hp, hw⟩ := escape_error h3 he
        refine ⟨p, w ++ [], c ++ [], hr, hp.trans ?_, .escape hw .nil⟩
        rw [List.append_nil]; exact List.prefix_append _ _
      | ok q =>
        obtain ⟨c, r'⟩ := q
        rw [he] at h
        obtain ⟨w, hw, rfl⟩ := escape_ok h3 he
        have := hw.length
        obtain ⟨p, w', c', rfl, hp, hc⟩ := ih (by rw [List.length_append] at hl; omega) h
        refine ⟨w ++ p, w ++ w', c ++ c', by simp, ?_, .escape hw hc⟩
        rw [List.append_assoc]; exact (List.prefix_append_right_inj w).2 hp
    · rename_i h1 h2 h3
      have hr := of_peek (r := r) rfl (by omega)
      have hlt : r.tail.length < turns := by
        have := congrArg List.length hr
        rw [List.length_cons] at this; omega
      obtain ⟨p, w, c, hr', hp, hc⟩ := ih hlt h
      refine ⟨peek r :: p, peek r :: w, peek r :: c, ?_, List.cons_prefix_cons.2 ⟨rfl, hp⟩,
        .byte (by omega) h1 h3 hc⟩
      rw [List.cons_append, ← hr']; exact hr

theorem string_ok {r t s : List Nat} (hr : peek r = 34) (h : string r = .ok (t, s)) :
    ∃ w, Chars w t ∧ r = 34 :: (w ++ 34 :: s) := by
  rw [string_eq] at h
  obtain ⟨w, c, hw, rfl, ht⟩ := chars_ok h
  exact ⟨w, hw, by rw [← ht]; exact of_peek hr (by decide)⟩

theorem string_append {w t : List Nat} (h : Chars w t) (s : List Nat) :
    string (34 :: (w ++ 34 :: s)) = .ok (t, s) := by
  rw [string_eq, List.tail_cons, chars_append h s _ _ (by simp; omega)]; rfl

theorem string_error {r e : List Nat} (hr : peek r = 34) (h : string r = .error e) :
    ∃ p w t, r = p ++ e ∧ p <+: 34 :: (w ++ [34]) ∧ Chars w t := by
  rw [string_eq] at h
  obtain ⟨p, w, c, ht, hp, hw⟩ := chars_error (by rw [List.length_tail]; omega) h
  refine ⟨34 :: p, w, c, ?_, List.cons_prefix_cons.2 ⟨rfl, hp⟩, hw⟩
  rw [List.cons_append, ← ht]; exact of_peek hr (by decide)

end Stilt.Library.Json
