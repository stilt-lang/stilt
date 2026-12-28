import Stilt.Library.Json.Grammar

/-!
# The words and numbers of JSON

What `space`, `word`, `digits` and `number` of `std.json` take from the text, and where they
fail. Each failure is one of a text that could still go on: the bytes before it begin some
text that the grammar has.
-/

namespace Stilt.Library.Json

/-- The first byte left, if any, doesn't have the property. -/
def Stops (p : Nat → Bool) (r : List Nat) : Prop := ∀ b ∈ r.head?, p b = false

theorem peek_cons (b : Nat) (r : List Nat) : peek (b :: r) = b := rfl

/-- A byte other than 0 that `peek` gives is the first byte left. -/
theorem of_peek {r : List Nat} {b : Nat} (h : peek r = b) (hb : b ≠ 0) : r = b :: r.tail := by
  cases r with
  | nil => exact absurd h.symm hb
  | cons c r => rw [← h]; rfl

theorem Ws.append {a b : List Nat} (ha : Ws a) (hb : Ws b) : Ws (a ++ b) := fun c hc =>
  (List.mem_append.1 hc).elim (ha c) (hb c)

theorem ws_nil : Ws [] := fun _ h => by cases h

theorem space_spec (r : List Nat) : ∃ a, Ws a ∧ r = a ++ space r ∧ Stops isSpace (space r) := by
  induction r with
  | nil => exact ⟨[], ws_nil, rfl, fun _ h => by cases h⟩
  | cons b r ih =>
    unfold space
    by_cases h : isSpace b = true
    · obtain ⟨a, ha, he, hs⟩ := ih
      rw [ite_eq_left h]
      refine ⟨b :: a, fun c hc => ?_, by rw [List.cons_append, ← he], hs⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact ha c hc
    · rw [ite_eq_right h]
      refine ⟨[], ws_nil, rfl, fun c hc => ?_⟩
      cases hc; simpa using h

theorem space_append {a r : List Nat} (ha : Ws a) (hr : Stops isSpace r) : space (a ++ r) = r := by
  induction a with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [space, hr b rfl]
  | cons b a ih =>
    rw [List.cons_append, space, ite_eq_left (ha b (by simp))]
    exact ih fun c hc => ha c (by simp [hc])

theorem space_length (r : List Nat) : (space r).length ≤ r.length := by
  obtain ⟨a, -, he, -⟩ := space_spec r
  have := congrArg List.length he
  rw [List.length_append] at this; omega

/-! ## Words -/

theorem word_ok {w r s : List Nat} (hw : ∀ b ∈ w, b ≠ 0) :
    word w r = .ok ((), s) ↔ r = w ++ s := by
  induction w generalizing r with
  | nil => simp [word]
  | cons b w ih =>
    have hb := hw b (by simp)
    unfold word
    by_cases h : peek r = b
    · rw [ite_eq_right (not_not_intro h), ih fun c hc => hw c (by simp [hc])]
      have hr := of_peek h hb
      constructor
      · intro h'; rw [hr, h']; rfl
      · intro h'; rw [h']; rfl
    · rw [ite_eq_left h]
      exact ⟨fun h' => (by cases h'), fun h' => absurd (by rw [h']; rfl) h⟩

theorem word_error {w r e : List Nat} (hw : ∀ b ∈ w, b ≠ 0) (h : word w r = .error e) :
    ∃ p, r = p ++ e ∧ p <+: w := by
  induction w generalizing r with
  | nil => cases h
  | cons b w ih =>
    unfold word at h
    by_cases hp : peek r = b
    · rw [ite_eq_right (not_not_intro hp)] at h
      obtain ⟨p, hr, hpw⟩ := ih (fun c hc => hw c (by simp [hc])) h
      refine ⟨b :: p, ?_, List.cons_prefix_cons.2 ⟨rfl, hpw⟩⟩
      rw [of_peek hp (hw b (by simp)), hr]; rfl
    · rw [ite_eq_left hp] at h; cases h
      exact ⟨[], rfl, List.nil_prefix⟩

/-! ## Digits -/

theorem isDigit_ne_zero {b : Nat} (h : isDigit b = true) : b ≠ 0 := by
  intro h0; rw [h0] at h; cases h

theorem skipDigits_spec (r : List Nat) :
    ∃ ds, (∀ b ∈ ds, isDigit b = true) ∧ r = ds ++ skipDigits r ∧ Stops isDigit (skipDigits r) := by
  induction r with
  | nil => exact ⟨[], fun _ h => (by cases h), rfl, fun _ h => by cases h⟩
  | cons b r ih =>
    unfold skipDigits
    by_cases h : isDigit b = true
    · obtain ⟨a, ha, he, hs⟩ := ih
      rw [ite_eq_left h]
      refine ⟨b :: a, fun c hc => ?_, by rw [List.cons_append, ← he], hs⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact ha c hc
    · rw [ite_eq_right h]
      refine ⟨[], fun _ h => (by cases h), rfl, fun c hc => ?_⟩
      cases hc; simpa using h

theorem skipDigits_append {ds r : List Nat} (hd : ∀ b ∈ ds, isDigit b = true)
    (hr : Stops isDigit r) : skipDigits (ds ++ r) = r := by
  induction ds with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [skipDigits, hr b rfl]
  | cons b ds ih =>
    rw [List.cons_append, skipDigits, ite_eq_left (hd b (by simp))]
    exact ih fun c hc => hd c (by simp [hc])

theorem digits_ok {r s : List Nat} :
    digits r = .ok ((), s) ↔ ∃ ds, Digits ds ∧ r = ds ++ s ∧ Stops isDigit s := by
  unfold digits
  constructor
  · intro h
    split at h
    · rename_i hd
      cases h
      obtain ⟨ds, h1, h2, h3⟩ := skipDigits_spec r
      refine ⟨ds, ⟨fun hn => ?_, h1⟩, h2, h3⟩
      rw [hn, List.nil_append] at h2
      rw [← h2] at h3
      have hr := of_peek (r := r) rfl (isDigit_ne_zero hd)
      have := h3 (peek r) (by rw [hr]; rfl)
      rw [hd] at this; cases this
    · cases h
  · rintro ⟨ds, ⟨hn, hd⟩, rfl, hs⟩
    cases ds with
    | nil => exact absurd rfl hn
    | cons b ds =>
      rw [List.cons_append, peek_cons, ite_eq_left (hd b (by simp)), ← List.cons_append,
        skipDigits_append hd hs]

theorem digits_error {r e : List Nat} (h : digits r = .error e) : e = r ∧ Stops isDigit r := by
  unfold digits at h
  split at h
  · cases h
  · rename_i hd
    cases h
    refine ⟨rfl, fun b hb => ?_⟩
    cases r with
    | nil => cases hb
    | cons c r => cases hb; simpa [peek] using hd

theorem digits_zero : Digits [48] := ⟨by simp, by simp [isDigit]⟩

/-! ## Numbers -/

/-- What follows a number doesn't go on with it. -/
theorem Follow.number {r : List Nat} (h : Follow r) :
    Stops isDigit r ∧ (∀ b ∈ r.head?, b ≠ 46 ∧ b ≠ 101 ∧ b ≠ 69) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases h b hb with h | rfl | rfl | rfl
    · simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl
    all_goals rfl
  · rcases h b hb with h | rfl | rfl | rfl
    · simp only [isSpace, Bool.or_eq_true, beq_iff_eq] at h
      omega
    all_goals omega

theorem whole_ok {r s : List Nat} (h : whole r = .ok ((), s)) : ∃ w, Whole w ∧ r = w ++ s := by
  unfold whole at h
  split at h
  · rename_i h0; cases h
    exact ⟨[48], .inl rfl, of_peek h0 (by decide)⟩
  · rename_i h0
    obtain ⟨ds, hd, rfl, -⟩ := digits_ok.1 h
    refine ⟨ds, .inr ⟨hd, fun hh => h0 ?_⟩, rfl⟩
    cases ds with
    | nil => cases hh
    | cons b ds => cases hh; rfl

theorem whole_append {w s : List Nat} (hw : Whole w) (hs : Stops isDigit s) :
    whole (w ++ s) = .ok ((), s) := by
  unfold whole
  rcases hw with rfl | ⟨hd, hh⟩
  · rfl
  · have : peek (w ++ s) ≠ 48 := by
      cases w with
      | nil => exact absurd rfl hd.1
      | cons b w => exact fun h => hh (by rw [show b = 48 from h]; rfl)
    rw [ite_eq_right this]
    exact digits_ok.2 ⟨w, hd, rfl, hs⟩

theorem fraction_ok {r s : List Nat} (h : fraction r = .ok ((), s)) :
    ∃ w, Fraction w ∧ r = w ++ s := by
  unfold fraction at h
  split at h
  · rename_i h0
    obtain ⟨ds, hd, hr, -⟩ := digits_ok.1 h
    refine ⟨46 :: ds, .inr ⟨ds, hd, rfl⟩, ?_⟩
    rw [of_peek h0 (by decide), hr]; rfl
  · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem fraction_append {w s : List Nat} (hw : Fraction w) (hs : Stops isDigit s)
    (h46 : ∀ b ∈ s.head?, b ≠ 46) : fraction (w ++ s) = .ok ((), s) := by
  unfold fraction
  rcases hw with rfl | ⟨ds, hd, rfl⟩
  · rw [ite_eq_right]; · rfl
    cases s with
    | nil => decide
    | cons b s => exact h46 b rfl
  · rw [List.cons_append, peek_cons, ite_eq_left rfl]
    exact digits_ok.2 ⟨ds, hd, rfl, hs⟩

theorem exponent_ok {r s : List Nat} (h : exponent r = .ok ((), s)) :
    ∃ w, Exponent w ∧ r = w ++ s := by
  unfold exponent at h
  split at h
  · rename_i h0
    have hr : ∃ e, (e = 101 ∨ e = 69) ∧ r = e :: r.tail := by
      rcases h0 with h0 | h0
      · exact ⟨101, .inl rfl, of_peek h0 (by decide)⟩
      · exact ⟨69, .inr rfl, of_peek h0 (by decide)⟩
    obtain ⟨e, he, hr⟩ := hr
    obtain ⟨ds, hd, hr', -⟩ := digits_ok.1 h
    split at hr'
    · rename_i h1
      have hs : ∃ c, (c = 43 ∨ c = 45) ∧ r.tail = c :: r.tail.tail := by
        rcases h1 with h1 | h1
        · exact ⟨43, .inl rfl, of_peek h1 (by decide)⟩
        · exact ⟨45, .inr rfl, of_peek h1 (by decide)⟩
      obtain ⟨c, hc, ht⟩ := hs
      refine ⟨e :: ([c] ++ ds), .inr ⟨e, [c], ds, he, ?_, hd, rfl⟩, ?_⟩
      · rcases hc with rfl | rfl <;> simp
      · rw [hr, ht, hr']; rfl
    · refine ⟨e :: ([] ++ ds), .inr ⟨e, [], ds, he, .inl rfl, hd, rfl⟩, ?_⟩
      rw [hr, hr']; rfl
  · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem digit_not_sign {ds s : List Nat} (hd : Digits ds) :
    ¬ (peek (ds ++ s) = 43 ∨ peek (ds ++ s) = 45) := by
  cases ds with
  | nil => exact absurd rfl hd.1
  | cons b ds =>
    have := hd.2 b (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [List.cons_append, peek_cons]; omega

theorem exponent_append {w s : List Nat} (hw : Exponent w) (hs : Stops isDigit s)
    (he : ∀ b ∈ s.head?, b ≠ 101 ∧ b ≠ 69) : exponent (w ++ s) = .ok ((), s) := by
  unfold exponent
  rcases hw with rfl | ⟨e, sign, ds, he', hsign, hd, rfl⟩
  · rw [ite_eq_right]; · rfl
    cases s with
    | nil => decide
    | cons b s => have := he b rfl; rw [List.nil_append, peek_cons]; omega
  · rw [List.cons_append, peek_cons, ite_eq_left he', List.tail_cons, List.append_assoc]
    have hds : digits (ds ++ s) = .ok ((), s) := digits_ok.2 ⟨ds, hd, rfl, hs⟩
    rcases hsign with rfl | rfl | rfl
    · rw [List.nil_append, ite_eq_right (digit_not_sign hd)]; exact hds
    · exact hds
    · exact hds

/-- What `whole`, `fraction` and `exponent` stop at when they take nothing more. -/
theorem head_part {w s : List Nat} {P : Nat → Prop} (hw : ∀ b ∈ w.head?, P b)
    (hs : ∀ b ∈ s.head?, P b) : ∀ b ∈ (w ++ s).head?, P b := by
  cases w with
  | nil => exact hs
  | cons c w => exact hw

theorem Fraction.head {w : List Nat} (h : Fraction w) : ∀ b ∈ w.head?, b = 46 := by
  rcases h with rfl | ⟨ds, -, rfl⟩ <;> intro b hb <;> cases hb; rfl

theorem Exponent.head {w : List Nat} (h : Exponent w) : ∀ b ∈ w.head?, b = 101 ∨ b = 69 := by
  rcases h with rfl | ⟨e, s, ds, he, -, -, rfl⟩ <;> intro b hb <;> cases hb; exact he

/-- The bytes of a number are a number of the grammar. -/
theorem number_ok {r s : List Nat} {v : Value} (h : number r = .ok (v, s)) :
    ∃ w, Number w ∧ v = .number w ∧ r = w ++ s := by
  unfold number at h
  cases h1 : whole (if peek r = 45 then r.tail else r) with
  | error e => rw [h1] at h; cases h
  | ok p1 =>
    obtain ⟨⟨⟩, s1⟩ := p1
    cases h2 : fraction s1 with
    | error e => rw [h1] at h; simp only [bind, Except.bind, h2] at h; cases h
    | ok p2 =>
      obtain ⟨⟨⟩, s2⟩ := p2
      cases h3 : exponent s2 with
      | error e => rw [h1] at h; simp only [bind, Except.bind, h2, h3] at h; cases h
      | ok p3 =>
        obtain ⟨⟨⟩, s3⟩ := p3
        rw [h1] at h
        simp only [bind, Except.bind, h2, h3, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w1, g1, e1⟩ := whole_ok h1
        obtain ⟨w2, g2, rfl⟩ := fraction_ok h2
        obtain ⟨w3, g3, rfl⟩ := exponent_ok h3
        have hr : ∃ sign, (sign = [] ∨ sign = [45]) ∧ r = sign ++ (w1 ++ (w2 ++ (w3 ++ s3))) := by
          split at e1
          · rename_i h45
            exact ⟨[45], .inr rfl, by rw [of_peek h45 (by decide), e1]; rfl⟩
          · exact ⟨[], .inl rfl, e1⟩
        obtain ⟨sign, hs, hr⟩ := hr
        have hw : r = (sign ++ (w1 ++ (w2 ++ w3))) ++ s3 := by rw [hr]; simp
        refine ⟨_, ⟨sign, w1, w2, w3, hs, g1, g2, g3, rfl⟩, ?_, hw⟩
        congr 1
        rw [hw, List.length_append, Nat.add_sub_cancel, List.take_left]

/-- A number of the grammar is read whole. -/
theorem number_append {w s : List Nat} (hw : Number w) (hs : Follow s) :
    number (w ++ s) = .ok (.number w, s) := by
  obtain ⟨sign, w1, w2, w3, hsign, h1, h2, h3, rfl⟩ := hw
  obtain ⟨f1, f2⟩ := hs.number
  have e3 := exponent_append h3 f1 fun b hb => (f2 b hb).2
  have s3 : Stops isDigit (w3 ++ s) := head_part (P := fun b => isDigit b = false)
    (fun b hb => by rcases h3.head b hb with rfl | rfl <;> rfl) f1
  have e2 := fraction_append (s := w3 ++ s) h2 s3 (head_part (P := fun b => b ≠ 46)
    (fun b hb => by rcases h3.head b hb with rfl | rfl <;> decide) fun b hb => (f2 b hb).1)
  have e1 := whole_append (s := w2 ++ (w3 ++ s)) h1 (head_part (P := fun b => isDigit b = false)
    (fun b hb => by rw [h2.head b hb]; rfl) s3)
  have hsig : (if peek (sign ++ (w1 ++ (w2 ++ (w3 ++ s)))) = 45 then
      (sign ++ (w1 ++ (w2 ++ (w3 ++ s)))).tail else sign ++ (w1 ++ (w2 ++ (w3 ++ s)))) =
      w1 ++ (w2 ++ (w3 ++ s)) := by
    rcases hsign with rfl | rfl
    · rw [List.nil_append, ite_eq_right]
      rcases h1 with rfl | ⟨hd, -⟩
      · exact (by decide : ¬ (48 : Nat) = 45)
      · exact fun h => digit_not_sign hd (.inr h)
    · rfl
  unfold number
  have ha : sign ++ (w1 ++ (w2 ++ w3)) ++ s = sign ++ (w1 ++ (w2 ++ (w3 ++ s))) := by simp
  rw [ha, hsig, e1]
  simp only [bind, Except.bind, e2, e3, pure, Except.pure]
  rw [← ha, List.length_append, Nat.add_sub_cancel, List.take_left]

/-- Where `number` fails, a digit would go on: the bytes before it begin a number. -/
theorem number_error {r e : List Nat} (h : number r = .error e) :
    ∃ p, r = p ++ e ∧ Number (p ++ [48]) := by
  have hz : Whole [48] := .inl rfl
  have sign : ∃ sign, (sign = [] ∨ sign = [45]) ∧
      r = sign ++ (if peek r = 45 then r.tail else r) := by
    split
    · rename_i h45; exact ⟨[45], .inr rfl, of_peek h45 (by decide)⟩
    · exact ⟨[], .inl rfl, rfl⟩
  obtain ⟨sg, hsg, hr⟩ := sign
  unfold number at h
  generalize (if peek r = 45 then r.tail else r) = r1 at *
  cases h1 : whole r1 with
  | error e1 =>
    rw [h1] at h; cases h
    have : e = r1 := by
      unfold whole at h1
      split at h1
      · cases h1
      · exact (digits_error h1).1
    subst this
    exact ⟨sg, hr, sg, [48], [], [], hsg, hz, .inl rfl, .inl rfl, by simp⟩
  | ok p1 =>
    obtain ⟨⟨⟩, s1⟩ := p1
    obtain ⟨w1, g1, rfl⟩ := whole_ok h1
    cases h2 : fraction s1 with
    | error e2 =>
      rw [h1] at h; simp only [bind, Except.bind, h2] at h; cases h
      unfold fraction at h2
      split at h2
      · rename_i h46
        obtain rfl := (digits_error h2).1
        refine ⟨sg ++ (w1 ++ [46]), ?_, sg, w1, 46 :: [48], [], hsg, g1,
          .inr ⟨[48], digits_zero, rfl⟩, .inl rfl, by simp⟩
        rw [hr]; conv => lhs; rw [of_peek h46 (by decide)]
        simp
      · cases h2
    | ok p2 =>
      obtain ⟨⟨⟩, s2⟩ := p2
      obtain ⟨w2, g2, rfl⟩ := fraction_ok h2
      cases h3 : exponent s2 with
      | error e3 =>
        rw [h1] at h; simp only [bind, Except.bind, h2, h3] at h; cases h
        unfold exponent at h3
        split at h3
        · rename_i h0
          have hs2 : ∃ c, (c = 101 ∨ c = 69) ∧ s2 = c :: s2.tail := by
            rcases h0 with h0 | h0
            · exact ⟨101, .inl rfl, of_peek h0 (by decide)⟩
            · exact ⟨69, .inr rfl, of_peek h0 (by decide)⟩
          obtain ⟨c, hc, hs2⟩ := hs2
          have he := (digits_error h3).1
          have ht : ∃ t, (t = [] ∨ t = [43] ∨ t = [45]) ∧ s2.tail = t ++ e := by
            split at he
            · rename_i h4
              rcases h4 with h4 | h4
              · exact ⟨[43], .inr (.inl rfl), by rw [he]; exact of_peek h4 (by decide)⟩
              · exact ⟨[45], .inr (.inr rfl), by rw [he]; exact of_peek h4 (by decide)⟩
            · exact ⟨[], .inl rfl, by rw [he]; rfl⟩
          obtain ⟨t, ht, hs3⟩ := ht
          refine ⟨sg ++ (w1 ++ (w2 ++ c :: t)), ?_, sg, w1, w2, c :: (t ++ [48]), hsg, g1, g2,
            .inr ⟨c, t, [48], hc, ht, digits_zero, rfl⟩, by simp⟩
          rw [hr, hs2, hs3]; simp
        · cases h3
      | ok p3 =>
        rw [h1] at h; simp only [bind, Except.bind, h2, h3] at h; cases h

end Stilt.Library.Json
