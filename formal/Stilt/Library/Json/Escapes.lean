import Stilt.Library.Json.Scan

/-!
# The escapes of JSON

What `unit` and `escape` of `std.json` take from the text and the character they make of it,
and where they fail: at the first byte that no escape goes on with.
-/

namespace Stilt.Library.Json

open Encoding (Scalar encode)

section
variable {E A B : Type}

theorem bind_ok {x : Except E A} {f : A → Except E B} {b : B} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

theorem bind_error {x : Except E A} {f : A → Except E B} {e : E} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' =>
    exact ⟨fun h => .inl (by cases h; rfl), fun h => by
      rcases h with h | ⟨_, h, _⟩
      · cases h; rfl
      · cases h⟩
  | ok a =>
    exact ⟨fun h => .inr ⟨a, rfl, h⟩, fun h => by
      rcases h with h | ⟨_, h, h'⟩
      · cases h
      · cases h; exact h'⟩

theorem map_ok {x : Except E A} {f : A → B} {b : B} :
    x.map f = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, by cases h; rfl⟩, fun ⟨_, h, h'⟩ => by cases h; rw [← h']; rfl⟩

theorem map_error {x : Except E A} {f : A → B} {e : E} :
    x.map f = .error e ↔ x = .error e := by
  cases x with
  | error e' => exact ⟨fun h => (by cases h; rfl), fun h => by cases h; rfl⟩
  | ok a => exact ⟨fun h => (by cases h), fun h => by cases h⟩

end

/-! ## The four digits of an escape -/

theorem hexValue_bound {b n : Nat} (h : hexValue b = some n) : n ≤ 15 ∧ b ≠ 0 := by
  unfold hexValue at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h

theorem hex_ok {lo hi n : Nat} {r s : List Nat} :
    hex lo hi r = .ok (n, s) ↔ ∃ b, r = b :: s ∧ hexValue b = some n ∧ lo ≤ n ∧ n ≤ hi := by
  unfold hex
  constructor
  · intro h
    split at h
    · rename_i m hm
      split at h
      · cases h
      · cases h
        exact ⟨peek r, of_peek rfl (hexValue_bound hm).2, hm, by omega, by omega⟩
    · cases h
  · rintro ⟨b, rfl, hb, h1, h2⟩
    simp only [peek_cons, hb]
    rw [ite_eq_right (by omega)]; rfl

theorem hex_error {lo hi : Nat} {r e : List Nat} (h : hex lo hi r = .error e) : e = r := by
  unfold hex at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

/-- The units that a `\u` escape can have: after a high surrogate, only a low one, and
elsewhere any but a low one. -/
def Fits (low : Bool) (n : Nat) : Prop :=
  if low then 0xdc00 ≤ n ∧ n ≤ 0xdfff else ¬ (0xdc00 ≤ n ∧ n ≤ 0xdfff)

theorem unit_ok {low : Bool} {r s : List Nat} {n : Nat} (h : unit low r = .ok (n, s)) :
    ∃ w, Hex4 w n ∧ Fits low n ∧ r = w ++ s := by
  unfold unit at h
  replace h := bind_ok.1 h
  obtain ⟨⟨a, r1⟩, h1, h⟩ := h
  replace h := bind_ok.1 h
  obtain ⟨⟨b, r2⟩, h2, h⟩ := h
  replace h := bind_ok.1 h
  obtain ⟨⟨c, r3⟩, h3, h⟩ := h
  replace h := bind_ok.1 h
  obtain ⟨⟨d, r4⟩, h4, h⟩ := h
  cases h
  obtain ⟨x, rfl, hx, l1, l2⟩ := hex_ok.1 h1
  obtain ⟨y, rfl, hy, l3, l4⟩ := hex_ok.1 h2
  obtain ⟨z, rfl, hz, l5, l6⟩ := hex_ok.1 h3
  obtain ⟨t, rfl, ht, l7, l8⟩ := hex_ok.1 h4
  refine ⟨[x, y, z, t], ⟨x, y, z, t, a, b, c, d, rfl, hx, hy, hz, ht, rfl⟩, ?_, rfl⟩
  cases low with
  | true => simp only [Fits, ↓reduceIte, Bool.true_or] at *; omega
  | false =>
    simp only [Fits, Bool.false_eq_true, ↓reduceIte, Bool.false_or, bne_iff_ne, ne_eq] at *
    by_cases ha : a = 13
    · simp only [ha, not_true_eq_false, ↓reduceIte] at l4; omega
    · simp only [ha, not_false_eq_true, ↓reduceIte] at l4; omega

theorem unit_append {low : Bool} {w s : List Nat} {n : Nat} (h : Hex4 w n) (hf : Fits low n) :
    unit low (w ++ s) = .ok (n, s) := by
  obtain ⟨x, y, z, t, a, b, c, d, rfl, hx, hy, hz, ht, rfl⟩ := h
  have := hexValue_bound hx
  have := hexValue_bound hy
  have := hexValue_bound hz
  have := hexValue_bound ht
  unfold unit
  have h1 : hex (if low then 13 else 0) (if low then 13 else 15) ([x, y, z, t] ++ s) =
      .ok (a, y :: z :: t :: s) := hex_ok.2 ⟨x, rfl, hx, by
    cases low <;> simp only [Fits, Bool.false_eq_true, ↓reduceIte] at * <;> omega⟩
  have h2 : hex (if low then 12 else 0) (if low || a != 13 then 15 else 11) (y :: z :: t :: s) =
      .ok (b, z :: t :: s) := hex_ok.2 ⟨y, rfl, hy, by
    cases low with
    | true => simp only [Fits, ↓reduceIte, Bool.true_or] at *; omega
    | false =>
      simp only [Fits, Bool.false_eq_true, ↓reduceIte, Bool.false_or, bne_iff_ne, ne_eq] at *
      by_cases ha : a = 13
      · simp only [ha, not_true_eq_false, ↓reduceIte]; omega
      · simp only [ha, not_false_eq_true, ↓reduceIte]; omega⟩
  have h3 : hex 0 15 (z :: t :: s) = .ok (c, t :: s) := hex_ok.2 ⟨z, rfl, hz, by omega⟩
  have h4 : hex 0 15 (t :: s) = .ok (d, s) := hex_ok.2 ⟨t, rfl, ht, by omega⟩
  rw [h1]; simp only [bind, Except.bind]
  rw [h2]; simp only []
  rw [h3]; simp only []
  rw [h4]; rfl

theorem hex_zero : hexValue 48 = some 0 := rfl

theorem unit_error {low : Bool} {r e : List Nat} (h : unit low r = .error e) :
    ∃ p q n, r = p ++ e ∧ Hex4 (p ++ q) n ∧ Fits low n := by
  unfold unit at h
  replace h := bind_error.1 h
  rcases h with h | ⟨⟨a, r1⟩, h1, h⟩
  · obtain rfl := hex_error h
    cases low with
    | true =>
      exact ⟨[], [100, 99, 48, 48], 0xdc00, rfl,
        ⟨_, _, _, _, 13, 12, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [Fits]⟩
    | false =>
      exact ⟨[], [48, 48, 48, 48], 0, rfl, ⟨_, _, _, _, 0, 0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp [Fits]⟩
  obtain ⟨x, rfl, hx, l1, l2⟩ := hex_ok.1 h1
  replace h := bind_error.1 h
  rcases h with h | ⟨⟨b, r2⟩, h2, h⟩
  · obtain rfl := hex_error h
    cases low with
    | true =>
      refine ⟨[x], [99, 48, 48], _, rfl, ⟨x, 99, 48, 48, a, 12, 0, 0, rfl, hx, rfl, rfl, rfl, rfl⟩, ?_⟩
      simp only [Fits, ↓reduceIte] at *; omega
    | false =>
      refine ⟨[x], [48, 48, 48], _, rfl, ⟨x, 48, 48, 48, a, 0, 0, 0, rfl, hx, rfl, rfl, rfl, rfl⟩, ?_⟩
      simp only [Fits, Bool.false_eq_true, ↓reduceIte] at *; omega
  obtain ⟨y, rfl, hy, l3, l4⟩ := hex_ok.1 h2
  have hf : ∀ c d, c ≤ 15 → d ≤ 15 → Fits low (a * 4096 + b * 256 + c * 16 + d) := by
    intro c d hc hd
    cases low with
    | true => simp only [Fits, ↓reduceIte, Bool.true_or] at *; omega
    | false =>
      simp only [Fits, Bool.false_eq_true, ↓reduceIte, Bool.false_or, bne_iff_ne, ne_eq] at *
      by_cases ha : a = 13
      · simp only [ha, not_true_eq_false, ↓reduceIte] at l4; omega
      · simp only [ha, not_false_eq_true, ↓reduceIte] at l4; omega
  replace h := bind_error.1 h
  rcases h with h | ⟨⟨c, r3⟩, h3, h⟩
  · obtain rfl := hex_error h
    exact ⟨[x, y], [48, 48], _, rfl, ⟨x, y, 48, 48, a, b, 0, 0, rfl, hx, hy, rfl, rfl, rfl⟩,
      hf 0 0 (by omega) (by omega)⟩
  obtain ⟨z, rfl, hz, l5, l6⟩ := hex_ok.1 h3
  replace h := bind_error.1 h
  rcases h with h | ⟨⟨d, r4⟩, h4, h⟩
  · obtain rfl := hex_error h
    exact ⟨[x, y, z], [48], _, rfl, ⟨x, y, z, 48, a, b, c, 0, rfl, hx, hy, hz, rfl, rfl⟩,
      hf c 0 l6 (by omega)⟩
  · cases h

theorem Hex4.lt {w : List Nat} {n : Nat} (h : Hex4 w n) : n < 0x10000 := by
  obtain ⟨x, y, z, t, a, b, c, d, rfl, hx, hy, hz, ht, rfl⟩ := h
  have := hexValue_bound hx
  have := hexValue_bound hy
  have := hexValue_bound hz
  have := hexValue_bound ht
  omega

/-! ## Escapes -/

theorem mem_escapes {e c : Nat} (h : (e, c) ∈ escapes) (r : List Nat) :
    e ≠ 0 ∧ escapes.find? (fun x => x.1 == peek (e :: r)) = some (e, c) := by
  simp only [escapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, rfl⟩

theorem find_escape {r : List Nat} {p : Nat × Nat}
    (h : escapes.find? (fun e => e.1 == peek r) = some p) : p ∈ escapes ∧ r = p.1 :: r.tail := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, of_peek (beq_iff_eq.1 h2).symm (mem_escapes (e := p.1) (c := p.2) h1 []).1⟩

theorem word_u : ∀ b ∈ [117], b ≠ 0 := by decide
theorem word_bu : ∀ b ∈ [92, 117], b ≠ 0 := by decide

/-- The code of a surrogate pair, as `escape` computes it. -/
theorem scalar_pair {n n' : Nat} (hn : 0xd800 ≤ n ∧ n ≤ 0xdbff) (hn' : 0xdc00 ≤ n' ∧ n' ≤ 0xdfff) :
    scalar (0x10000 + (n - 0xd800) * 1024 + n' - 0xdc00) =
      encode (0x10000 + (n - 0xd800) * 1024 + (n' - 0xdc00)) := by
  rw [Nat.add_sub_assoc hn'.1]
  exact ite_eq_left (by unfold Encoding.Scalar; omega)

theorem scalar_eq {n : Nat} (h : Scalar n) : scalar n = encode n := ite_eq_left h

theorem escape_ok {r c s : List Nat} (hr : peek r = 92) (h : escape r = .ok (c, s)) :
    ∃ w, Escape w c ∧ r = w ++ s := by
  have h92 := of_peek hr (by decide)
  unfold escape at h
  dsimp only at h
  split at h
  · rename_i e c' hf
    obtain ⟨hm, ht⟩ := find_escape hf
    cases h
    exact ⟨[92, e], .letter hm, by rw [h92, ht]; rfl⟩
  · replace h := bind_ok.1 h
    obtain ⟨⟨⟨⟩, r1⟩, h1, h⟩ := h
    replace h := bind_ok.1 h
    obtain ⟨⟨n, r2⟩, h2, h⟩ := h
    have e1 := (word_ok word_u).1 h1
    obtain ⟨w, hw, hf, rfl⟩ := unit_ok h2
    have hlt := hw.lt
    simp only [Fits, Bool.false_eq_true, ↓reduceIte] at hf
    dsimp only at h
    split at h
    · rename_i hn
      cases h
      have hs : Scalar n := by unfold Encoding.Scalar; omega
      exact ⟨92 :: 117 :: w, by rw [scalar_eq hs]; exact .unit hw hs, by rw [h92, e1]; rfl⟩
    · replace h := bind_ok.1 h
      obtain ⟨⟨⟨⟩, r3⟩, h3, h⟩ := h
      replace h := bind_ok.1 h
      obtain ⟨⟨n', r4⟩, h4, h⟩ := h
      have e3 := (word_ok word_bu).1 h3
      obtain ⟨w', hw', hf', rfl⟩ := unit_ok h4
      simp only [Fits, ↓reduceIte] at hf'
      replace h := Except.ok.inj h
      dsimp only at h
      obtain ⟨h5, rfl⟩ := Prod.mk.inj h
      rename_i hn
      refine ⟨92 :: 117 :: (w ++ (92 :: 117 :: w')), ?_, by rw [h92, e1, e3]; simp⟩
      have hn : 0xd800 ≤ n ∧ n ≤ 0xdbff := by omega
      have hp := Escape.pair hw hn hw' hf'
      rw [← h5, scalar_pair hn hf']
      exact hp

theorem escape_append {w c : List Nat} (h : Escape w c) (s : List Nat) :
    escape (w ++ s) = .ok (c, s) := by
  have hu : ∀ r, escapes.find? (fun e => e.1 == peek (117 :: r)) = none := fun r => rfl
  cases h with
  | letter hm =>
    unfold escape
    simp only [List.cons_append, List.nil_append, List.tail_cons, (mem_escapes hm s).2]
    rfl
  | @unit w n hw hs =>
    have h1 : word [117] (117 :: (w ++ s)) = .ok ((), w ++ s) := (word_ok word_u).2 rfl
    have h2 : unit false (w ++ s) = .ok (n, s) := unit_append hw (by
      simp only [Fits, Bool.false_eq_true, ↓reduceIte]; unfold Encoding.Scalar at hs; omega)
    unfold escape
    simp only [List.cons_append, List.tail_cons, hu, h1, bind, Except.bind, h2]
    rw [ite_eq_left (by unfold Encoding.Scalar at hs; omega), scalar_eq hs]; rfl
  | @pair w w' n n' hw hn hw' hn' =>
    have h1 : word [117] (117 :: (w ++ (92 :: 117 :: (w' ++ s)))) =
        .ok ((), w ++ (92 :: 117 :: (w' ++ s))) := (word_ok word_u).2 rfl
    have h2 : unit false (w ++ (92 :: 117 :: (w' ++ s))) = .ok (n, 92 :: 117 :: (w' ++ s)) :=
      unit_append hw (by simp only [Fits, Bool.false_eq_true, ↓reduceIte]; omega)
    have h3 : word [92, 117] (92 :: 117 :: (w' ++ s)) = .ok ((), w' ++ s) :=
      (word_ok word_bu).2 rfl
    have h4 : unit true (w' ++ s) = .ok (n', s) := unit_append hw' (by
      simp only [Fits, ↓reduceIte]; omega)
    unfold escape
    simp only [List.cons_append, List.tail_cons, List.append_assoc, hu, h1, bind, Except.bind, h2]
    rw [ite_eq_right (by omega)]
    simp only [h3, h4]
    rw [scalar_pair hn hn']; rfl

/-- A lone surrogate fails at the first byte that shows it is one, and any other escape at the
first byte that it can't have. -/
theorem escape_error {r e : List Nat} (hr : peek r = 92) (h : escape r = .error e) :
    ∃ p w c, r = p ++ e ∧ p <+: w ∧ Escape w c := by
  have h92 := of_peek hr (by decide)
  have dc00 : Hex4 [100, 99, 48, 48] 0xdc00 :=
    ⟨_, _, _, _, 13, 12, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold escape at h
  dsimp only at h
  split at h
  · cases h
  · replace h := bind_error.1 h
    rcases h with h | ⟨⟨⟨⟩, r1⟩, h1, h⟩
    · obtain ⟨p, hp, hpw⟩ := word_error word_u h
      have hw : Hex4 [48, 48, 48, 48] 0 := ⟨_, _, _, _, 0, 0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨92 :: p, _, _, by rw [h92, hp]; rfl, ?_, .unit hw (.inl (by decide))⟩
      exact List.cons_prefix_cons.2 ⟨rfl, hpw.trans ⟨_, rfl⟩⟩
    have e1 := (word_ok word_u).1 h1
    have pair : ∀ {w n q w' n'}, Hex4 w n → Fits false n → ¬ (n < 0xd800 ∨ n > 0xdbff) →
        Hex4 w' n' → Fits true n' → q <+: 92 :: 117 :: w' →
        ∃ v c, 92 :: 117 :: (w ++ q) <+: v ∧ Escape v c := by
      intro w n q w' n' hw hf hn hw' hf' hq
      simp only [Fits, ↓reduceIte] at hf'
      refine ⟨_, _, ?_, .pair hw (by omega) hw' hf'⟩
      exact List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2
        ⟨rfl, (List.prefix_append_right_inj w).2 hq⟩⟩
    replace h := bind_error.1 h
    rcases h with h | ⟨⟨n, r2⟩, h2, h⟩
    · obtain ⟨p, q, n, rfl, hw, hf⟩ := unit_error h
      have hlt := hw.lt
      have hr' : r = 92 :: 117 :: p ++ e := by rw [h92, e1]; rfl
      by_cases hn : n < 0xd800 ∨ n > 0xdbff
      · simp only [Fits, Bool.false_eq_true, ↓reduceIte] at hf
        refine ⟨_, _, _, hr', ?_, .unit hw (by unfold Encoding.Scalar; omega)⟩
        exact List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, ⟨q, rfl⟩⟩⟩
      · obtain ⟨v, c, hv, he⟩ := pair (q := []) hw hf hn dc00 (by simp [Fits]) List.nil_prefix
        refine ⟨_, v, c, hr', List.IsPrefix.trans ?_ hv, he⟩
        exact List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, by simp⟩⟩
    obtain ⟨w, hw, hf, rfl⟩ := unit_ok h2
    dsimp only at h
    split at h
    · cases h
    rename_i hn
    replace h := bind_error.1 h
    rcases h with h | ⟨⟨⟨⟩, r3⟩, h3, h⟩
    · obtain ⟨p, rfl, hpw⟩ := word_error word_bu h
      obtain ⟨v, c, hv, he⟩ := pair (q := p) hw hf hn dc00 (by simp [Fits]) (hpw.trans ⟨_, rfl⟩)
      exact ⟨92 :: 117 :: (w ++ p), v, c, by rw [h92, e1]; simp, hv, he⟩
    have e3 := (word_ok word_bu).1 h3
    replace h := bind_error.1 h
    rcases h with h | ⟨⟨n', r4⟩, h4, h⟩
    · obtain ⟨p, q, n', rfl, hw', hf'⟩ := unit_error h
      obtain ⟨v, c, hv, he⟩ := pair (q := 92 :: 117 :: p) hw hf hn hw' hf'
        (List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, ⟨q, rfl⟩⟩⟩)
      exact ⟨92 :: 117 :: (w ++ 92 :: 117 :: p), v, c, by rw [h92, e1, e3]; simp, hv, he⟩
    · cases h

end Stilt.Library.Json
