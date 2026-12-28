import Stilt.Library.Regex.Choices

/-!
# The texts that a pattern matches

`Lang` says which parts of a text a pattern matches, whatever it prefers (std.regex-syntax),
and `ends_code` and `code_ends` that its instructions lead from the start of such a part to its
end, and to nothing else. This holds of every pattern, with repeated parts that may match
nothing too.
-/

namespace Stilt.Library.Regex

/-- `n` repetitions, one after another. -/
def Power (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ m, R i m ∧ Power R n m j

section
variable (points : List Nat)

mutual

/-- The pattern matches the text from the position `i` to the position `j`. -/
def Lang : Node → Nat → Nat → Prop
  | .empty, i, j => i = j
  | .chars rs, i, j => hit points rs i = true ∧ j = i + 1
  | .seq items, i, j => LangSeq items i j
  | .either options, i, j => LangEither options i j
  | .group _ inner, i, j => Lang inner i j
  | .rep inner min none _, i, j => ∃ n, min ≤ n ∧ Power (Lang inner) n i j
  | .rep inner min (some max) _, i, j => ∃ n, min ≤ n ∧ n ≤ max ∧ Power (Lang inner) n i j
  | .test w, i, j => holds w points i = true ∧ i = j

def LangSeq : List Node → Nat → Nat → Prop
  | [], i, j => i = j
  | n :: ns, i, j => ∃ m, Lang n i m ∧ LangSeq ns m j

/-- There is at least one alternative. -/
def LangEither : List Node → Nat → Nat → Prop
  | [], i, j => i = j
  | [n], i, j => Lang n i j
  | n :: o :: ns, i, j => Lang n i j ∨ LangEither (o :: ns) i j

end

end

variable (P : List Op) (points : List Nat) in
/-- `n` instructions lead from an address and a position to the end of a match. -/
inductive Ends : Nat → Nat → Nat → Prop
  | done {pc i} : P[pc]? = some .done → Ends 0 pc i
  | cls {n pc i rs} : P[pc]? = some (.cls rs) → hit points rs i = true → Ends n (pc + 1) (i + 1) →
      Ends (n + 1) pc i
  | jump {n pc i to} : P[pc]? = some (.jump to) → Ends n to i → Ends (n + 1) pc i
  | first {n pc i a b} : P[pc]? = some (.split a b) → Ends n a i → Ends (n + 1) pc i
  | second {n pc i a b} : P[pc]? = some (.split a b) → Ends n b i → Ends (n + 1) pc i
  | save {n pc i k} : P[pc]? = some (.save k) → Ends n (pc + 1) i → Ends (n + 1) pc i
  | assert {n pc i w} : P[pc]? = some (.assert w) → holds w points i = true → Ends n (pc + 1) i →
      Ends (n + 1) pc i

variable {P : List Op} {points : List Nat}

/-! ## From one instruction -/

theorem Ends.of_cls {n pc i : Nat} {rs : List (Nat × Nat)} (h : Ends P points n pc i)
    (hp : P[pc]? = some (.cls rs)) :
    hit points rs i = true ∧ ∃ m, m < n ∧ Ends P points m (pc + 1) (i + 1) := by
  cases h with
  | cls h1 h2 h3 => rw [hp] at h1; cases h1; exact ⟨h2, _, Nat.lt_succ_self _, h3⟩
  | done h1 | jump h1 | first h1 | second h1 | save h1 | assert h1 => rw [hp] at h1; cases h1

theorem Ends.of_jump {n pc i to : Nat} (h : Ends P points n pc i) (hp : P[pc]? = some (.jump to)) :
    ∃ m, m < n ∧ Ends P points m to i := by
  cases h with
  | jump h1 h2 => rw [hp] at h1; cases h1; exact ⟨_, Nat.lt_succ_self _, h2⟩
  | done h1 | cls h1 | first h1 | second h1 | save h1 | assert h1 => rw [hp] at h1; cases h1

theorem Ends.of_split {n pc i a b : Nat} (h : Ends P points n pc i)
    (hp : P[pc]? = some (.split a b)) :
    ∃ m, m < n ∧ (Ends P points m a i ∨ Ends P points m b i) := by
  cases h with
  | first h1 h2 => rw [hp] at h1; cases h1; exact ⟨_, Nat.lt_succ_self _, .inl h2⟩
  | second h1 h2 => rw [hp] at h1; cases h1; exact ⟨_, Nat.lt_succ_self _, .inr h2⟩
  | done h1 | cls h1 | jump h1 | save h1 | assert h1 => rw [hp] at h1; cases h1

theorem Ends.of_choice {n pc i e : Nat} {greedy : Bool} (h : Ends P points n pc i)
    (hp : P[pc]? = some (choice (pc + 1) e greedy)) :
    ∃ m, m < n ∧ (Ends P points m (pc + 1) i ∨ Ends P points m e i) := by
  cases greedy with
  | true => exact h.of_split hp
  | false => obtain ⟨m, h1, h2⟩ := h.of_split hp; exact ⟨m, h1, h2.symm⟩

theorem Ends.choice {n pc i e : Nat} {greedy : Bool}
    (hp : P[pc]? = some (Regex.choice (pc + 1) e greedy))
    (h : Ends P points n (pc + 1) i ∨ Ends P points n e i) : Ends P points (n + 1) pc i := by
  cases greedy with
  | true => exact h.elim (.first hp) (.second hp)
  | false => exact h.elim (.second hp) (.first hp)

theorem Ends.of_save {n pc i k : Nat} (h : Ends P points n pc i) (hp : P[pc]? = some (.save k)) :
    ∃ m, m < n ∧ Ends P points m (pc + 1) i := by
  cases h with
  | save h1 h2 => exact ⟨_, Nat.lt_succ_self _, h2⟩
  | done h1 | cls h1 | jump h1 | first h1 | second h1 | assert h1 => rw [hp] at h1; cases h1

theorem Ends.of_assert {n pc i w : Nat} (h : Ends P points n pc i)
    (hp : P[pc]? = some (.assert w)) :
    holds w points i = true ∧ ∃ m, m < n ∧ Ends P points m (pc + 1) i := by
  cases h with
  | assert h1 h2 h3 => rw [hp] at h1; cases h1; exact ⟨h2, _, Nat.lt_succ_self _, h3⟩
  | done h1 | cls h1 | jump h1 | first h1 | second h1 | save h1 => rw [hp] at h1; cases h1

/-! ## The code leads through what the pattern matches -/

variable (P points) in
/-- The code `c`, of `len` instructions, leads from `i` to its end at `j` just when `R i j`. -/
def Matching (c : Nat → List Op) (len : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ b, Here P b (c b) → ∀ i,
    (∀ n, Ends P points n b i → ∃ j m, m ≤ n ∧ R i j ∧ Ends P points m (b + len) j) ∧
    ∀ j m, R i j → Ends P points m (b + len) j → ∃ n, Ends P points n b i

section
variable {c : Nat → List Op} {len : Nat} {R : Nat → Nat → Prop}

theorem Power.append {n m i j k : Nat} (h : Power R n i j) (h' : Power R m j k) :
    Power R (n + m) i k := by
  induction n generalizing i with
  | zero => cases h; rwa [Nat.zero_add]
  | succ n ih =>
    obtain ⟨l, h1, h2⟩ := h
    rw [Nat.succ_add]
    exact ⟨l, h1, ih h2⟩

theorem Power.split {n m i k : Nat} (h : Power R (n + m) i k) :
    ∃ j, Power R n i j ∧ Power R m j k := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add] at h; exact ⟨i, rfl, h⟩
  | succ n ih =>
    rw [Nat.succ_add] at h
    obtain ⟨l, h1, h2⟩ := h
    obtain ⟨j, h3, h4⟩ := ih h2
    exact ⟨j, ⟨l, h1, h3⟩, h4⟩

theorem matching_copies (hc : Matching P points c len R) (hl : ∀ b, (c b).length = len) (k : Nat) :
    Matching P points (fun b => copies c len b k) (k * len) (Power R k) := by
  induction k with
  | zero =>
    intro b _ i
    rw [Nat.zero_mul]
    exact ⟨fun n h => ⟨i, n, Nat.le_refl _, rfl, h⟩, fun j m h h' => by cases h; exact ⟨m, h'⟩⟩
  | succ k ih =>
    intro b hb i
    obtain ⟨h1, h2⟩ := here_append hb
    rw [hl] at h2
    have he : b + (k + 1) * len = b + len + k * len := by rw [Nat.succ_mul]; omega
    rw [he]
    constructor
    · intro n h
      obtain ⟨j, m, hm, hr, h⟩ := (hc b h1 i).1 n h
      obtain ⟨j', m', hm', hr', h⟩ := (ih _ h2 j).1 m h
      exact ⟨j', m', by omega, ⟨j, hr, hr'⟩, h⟩
    · rintro j m ⟨l, hr, hr'⟩ h
      obtain ⟨n, h⟩ := (ih _ h2 l).2 j m hr' h
      exact (hc b h1 i).2 l n hr h

theorem matching_forks (hc : Matching P points c len R) (hl : ∀ b, (c b).length = len) {e : Nat}
    {greedy : Bool} (k : Nat) : ∀ b, Here P b (forks c len e greedy b k) → b + k * (len + 1) = e →
      ∀ i, (∀ n, Ends P points n b i → ∃ j m r, m ≤ n ∧ r ≤ k ∧ Power R r i j ∧ Ends P points m e j) ∧
        ∀ j m r, r ≤ k → Power R r i j → Ends P points m e j → ∃ n, Ends P points n b i := by
  induction k with
  | zero =>
    intro b _ he i
    rw [Nat.zero_mul] at he
    subst he
    refine ⟨fun n h => ⟨i, n, 0, Nat.le_refl _, Nat.le_refl _, rfl, h⟩, fun j m r hr h h' => ?_⟩
    obtain rfl : r = 0 := by omega
    cases h; exact ⟨m, h'⟩
  | succ k ih =>
    intro b hb he i
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [hl] at h3
    have ih := ih _ h3 (by rw [Nat.succ_mul] at he; omega)
    constructor
    · intro n h
      obtain ⟨m, hm, h | h⟩ := h.of_choice h1
      · obtain ⟨j, m1, hm1, hr, h⟩ := (hc _ h2 i).1 m h
        obtain ⟨j', m2, r, hm2, hr2, hr', h⟩ := (ih j).1 m1 h
        exact ⟨j', m2, r + 1, by omega, by omega, ⟨j, hr, hr'⟩, h⟩
      · exact ⟨i, m, 0, by omega, Nat.zero_le _, rfl, h⟩
    · intro j m r hr hp h
      cases r with
      | zero => cases hp; exact ⟨m + 1, .choice h1 (.inr h)⟩
      | succ r =>
        obtain ⟨l, hr1, hp⟩ := hp
        obtain ⟨n, h⟩ := (ih l).2 j m r (by omega) hp h
        obtain ⟨n, h⟩ := (hc _ h2 i).2 l n hr1 h
        exact ⟨n + 1, .choice h1 (.inl h)⟩

theorem matching_loop (hc : Matching P points c len R) {top : Nat} {greedy : Bool}
    (h1 : P[top]? = some (choice (top + 1) (top + (len + 2)) greedy))
    (h2 : Here P (top + 1) (c (top + 1))) (h3 : P[top + 1 + len]? = some (.jump top)) :
    (∀ n i, Ends P points n top i →
      ∃ j m r, m ≤ n ∧ Power R r i j ∧ Ends P points m (top + (len + 2)) j) ∧
    ∀ r i j m, Power R r i j → Ends P points m (top + (len + 2)) j → ∃ n, Ends P points n top i := by
  constructor
  · intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i h
      obtain ⟨m, hm, h | h⟩ := h.of_choice h1
      · obtain ⟨j, m1, hm1, hr, h⟩ := (hc _ h2 i).1 m h
        obtain ⟨m2, hm2, h⟩ := h.of_jump h3
        obtain ⟨j', m3, r, hm3, hr', h⟩ := ih m2 (by omega) j h
        exact ⟨j', m3, r + 1, by omega, ⟨j, hr, hr'⟩, h⟩
      · exact ⟨i, m, 0, by omega, rfl, h⟩
  · intro r
    induction r with
    | zero => intro i j m hp h; cases hp; exact ⟨m + 1, .choice h1 (.inr h)⟩
    | succ r ih =>
      rintro i j m ⟨l, hr, hp⟩ h
      obtain ⟨n, h⟩ := ih l j m hp h
      obtain ⟨n, h⟩ := (hc _ h2 i).2 l _ hr (.jump h3 h)
      exact ⟨n + 1, .choice h1 (.inl h)⟩

end

mutual

theorem matching_code : ∀ (n : Node), inBounds n = true →
    Matching P points (code n) (count n) (Lang points n)
  | .empty, _ => fun b _ i =>
    ⟨fun n h => ⟨i, n, Nat.le_refl _, rfl, h⟩, fun j m h h' => by cases h; exact ⟨m, h'⟩⟩
  | .chars rs, _ => fun b hb i => by
    have hp := (here_cons hb).1
    constructor
    · intro n h
      obtain ⟨h1, m, hm, h⟩ := h.of_cls hp
      exact ⟨i + 1, m, by omega, ⟨h1, rfl⟩, h⟩
    · rintro j m ⟨h1, rfl⟩ h
      exact ⟨m + 1, .cls hp h1 h⟩
  | .test w, _ => fun b hb i => by
    have hp := (here_cons hb).1
    constructor
    · intro n h
      obtain ⟨h1, m, hm, h⟩ := h.of_assert hp
      exact ⟨i, m, by omega, ⟨h1, rfl⟩, h⟩
    · rintro j m ⟨h1, rfl⟩ h
      exact ⟨m + 1, .assert hp h1 h⟩
  | .seq items, h => fun b hb i => by
    rw [inBounds] at h; rw [code] at hb; rw [count]
    have := matching_seq items h b hb i
    simpa only [Lang] using this
  | .either options, h => fun b hb i => by
    rw [inBounds] at h; rw [code] at hb; rw [count]
    have := matching_either options h b _ rfl hb i
    simpa only [Lang] using this
  | .group index inner, h => fun b hb i => by
    rw [inBounds] at h; rw [code] at hb; rw [count]
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    have h3 := (here_cons h3).1
    have hi := matching_code inner h (b + 1) h2 i
    rw [show b + (count inner + 2) = b + 1 + count inner + 1 by omega]
    simp only [Lang]
    constructor
    · intro n h
      obtain ⟨m, hm, h⟩ := h.of_save h1
      obtain ⟨j, m1, hm1, hr, h⟩ := hi.1 m h
      obtain ⟨m2, hm2, h⟩ := h.of_save h3
      exact ⟨j, m2, by omega, hr, h⟩
    · intro j m hr h
      obtain ⟨n, h⟩ := hi.2 j _ hr (.save h3 h)
      exact ⟨n + 1, .save h1 h⟩
  | .rep inner min none greedy, h => fun b hb i => by
    simp only [inBounds, Bool.and_eq_true] at h
    rw [code] at hb; rw [count]
    have hin := matching_code inner h.1
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_copies (length_code inner)] at h2
    obtain ⟨h2, h3⟩ := here_cons h2
    obtain ⟨h3, h4⟩ := here_append h3
    rw [length_code] at h4
    have hm := matching_copies hin (length_code inner) min b h1 i
    obtain ⟨hl1, hl2⟩ := matching_loop hin h2 h3 (here_cons h4).1
    rw [← Nat.add_assoc]
    simp only [Lang]
    constructor
    · intro n h
      obtain ⟨j, m, hle, hr, h⟩ := hm.1 n h
      obtain ⟨j', m', r, hle', hr', h⟩ := hl1 m j h
      exact ⟨j', m', by omega, ⟨min + r, by omega, hr.append hr'⟩, h⟩
    · rintro j m ⟨r, hle, hr⟩ h
      obtain ⟨l, h5, h6⟩ := Power.split (n := min) (m := r - min) (by rwa [Nat.add_sub_cancel' hle])
      obtain ⟨n, h⟩ := hl2 _ l j m h6 h
      exact hm.2 l n h5 h
  | .rep inner min (some max) greedy, h => fun b hb i => by
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [code] at hb; rw [count]
    have hin := matching_code inner h.1.1
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_copies (length_code inner)] at h2
    have hm := matching_copies hin (length_code inner) min b h1 i
    have hf := matching_forks hin (length_code inner) (max - min) _ h2 rfl
    rw [← Nat.add_assoc]
    simp only [Lang]
    constructor
    · intro n h
      obtain ⟨j, m, hle, hr, h⟩ := hm.1 n h
      obtain ⟨j', m', r, hle', hk, hr', h⟩ := (hf j).1 m h
      exact ⟨j', m', by omega, ⟨min + r, by omega, by omega, hr.append hr'⟩, h⟩
    · rintro j m ⟨r, hle, hle', hr⟩ h
      obtain ⟨l, h5, h6⟩ := Power.split (n := min) (m := r - min) (by rwa [Nat.add_sub_cancel' hle])
      obtain ⟨n, h⟩ := (hf l).2 j m _ (by omega) h6 h
      exact hm.2 l n h5 h

theorem matching_seq : ∀ (ns : List Node), allInBounds ns = true →
    Matching P points (codeSeq ns) (counts ns) (LangSeq points ns)
  | [], _ => fun b _ i => by
    simp only [LangSeq]
    exact ⟨fun n h => ⟨i, n, Nat.le_refl _, rfl, h⟩, fun j m h h' => by cases h; exact ⟨m, h'⟩⟩
  | n :: ns, h => fun b hb i => by
    simp only [allInBounds, Bool.and_eq_true] at h
    rw [codeSeq] at hb; rw [counts, ← Nat.add_assoc]
    obtain ⟨h1, h2⟩ := here_append hb
    rw [length_code] at h2
    have ha := matching_code n h.1 b h1 i
    have hs := matching_seq ns h.2 _ h2
    simp only [LangSeq]
    constructor
    · intro k h
      obtain ⟨j, m, hm, hr, h⟩ := ha.1 k h
      obtain ⟨j', m', hm', hr', h⟩ := (hs j).1 m h
      exact ⟨j', m', by omega, ⟨j, hr, hr'⟩, h⟩
    · rintro j m ⟨l, hr, hr'⟩ h
      obtain ⟨k, h⟩ := (hs l).2 j m hr' h
      exact ha.2 l k hr h

theorem matching_either : ∀ (ns : List Node), allInBounds ns = true → ∀ (b e : Nat),
    b + countEither ns = e → Here P b (codeEither ns e b) → ∀ i,
      (∀ n, Ends P points n b i → ∃ j m, m ≤ n ∧ LangEither points ns i j ∧ Ends P points m e j) ∧
      ∀ j m, LangEither points ns i j → Ends P points m e j → ∃ n, Ends P points n b i
  | [], _, b, e, he, _, i => by
    rw [countEither] at he; subst he
    simp only [LangEither]
    exact ⟨fun n h => ⟨i, n, Nat.le_refl _, rfl, h⟩, fun j m h h' => by cases h; exact ⟨m, h'⟩⟩
  | [n], hp, b, e, he, hb, i => by
    simp only [allInBounds, Bool.and_true] at hp
    rw [countEither] at he; subst he
    have := matching_code n hp b hb i
    simpa only [LangEither] using this
  | n :: o :: ns, hp, b, e, he, hb, i => by
    rw [allInBounds, Bool.and_eq_true] at hp
    rw [countEither] at he; rw [codeEither] at hb
    obtain ⟨h1, h2⟩ := here_cons hb
    obtain ⟨h2, h3⟩ := here_append h2
    rw [length_code] at h3
    obtain ⟨h3, h4⟩ := here_cons h3
    have ha := matching_code n hp.1 (b + 1) h2 i
    have hr := matching_either (o :: ns) hp.2 (b + count n + 2) e
      (by omega) (by rwa [show b + 1 + count n + 1 = b + count n + 2 by omega] at h4) i
    simp only [LangEither]
    constructor
    · intro k h
      obtain ⟨m, hm, h | h⟩ := h.of_split h1
      · obtain ⟨j, m1, hm1, hl, h⟩ := ha.1 m h
        obtain ⟨m2, hm2, h⟩ := h.of_jump h3
        exact ⟨j, m2, by omega, .inl hl, h⟩
      · obtain ⟨j, m1, hm1, hl, h⟩ := hr.1 m h
        exact ⟨j, m1, by omega, .inr hl, h⟩
    · rintro j m (hl | hl) h
      · obtain ⟨k, h⟩ := ha.2 j _ hl (.jump h3 h)
        exact ⟨k + 1, .first h1 h⟩
      · obtain ⟨k, h⟩ := hr.2 j m hl h
        exact ⟨k + 1, .second h1 h⟩

end

end Stilt.Library.Regex
