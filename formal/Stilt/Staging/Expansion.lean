/-!
# Nested expansions, and the limits that end them

An expansion may hold uses of macros, which expand in turn. `Step` expands any use of the code
that has one, in no order, and `Fails` says when an expansion breaks a limit: a use inside
`maxDepth` nested expansions, or expansions of more than `maxTokens` tokens in all.

Three facts hold of every order. Expansion ends, after a number of steps that the limit on
tokens bounds (`steps_bounded`). Two orders that finish give the same code (`finish_unique`).
And when one finishes, none fails (`finish_or_fail`). Which of the two limits a use breaks first
does depend on the order: `code_depends_on_order`, in `Stilt.Staging.Order`, gives a use that is
E0224 in one order and E0231 in another. So macros.expansion-size fixes the order, and there each
use has one answer (`source_answers`, `source_error_unique`).

What a macro is stays a parameter, `Macros`: what a use expands to, as a function of the use. A
use that no arm matches, or whose macro fails, stands as one token.
-/

namespace Stilt.Staging

/-- A use is expanded inside fewer nested expansions than this (macros.nested-expansions). -/
def maxDepth : Nat := 128

/-- The expansions of a written use hold at most so many tokens (macros.expansion-size). -/
def maxTokens : Nat := 100000

/-- Code that may hold uses: a token, or a use inside some number of nested expansions. -/
inductive Item (T U : Type) where
  | tok (t : T)
  | use (depth : Nat) (u : U)

/-- What the macros in scope expand a use to: tokens, and uses. -/
structure Macros (T U : Type) where
  /-- What a use expands to. -/
  expand : U → List (T ⊕ U)
  /-- The tokens of a use. -/
  size : U → Nat
  /-- A use is a path, a `!` and a group, whose brackets are two tokens (macros.uses). -/
  four : ∀ u, 4 ≤ size u

variable {T U : Type}

/-- The tokens of an expansion. -/
def Macros.tokens (M : Macros T U) (c : List (T ⊕ U)) : Nat :=
  (c.map fun | .inl _ => 1 | .inr u => M.size u).sum

/-- What a use expands to, its own uses inside one more expansion. -/
def Macros.items (M : Macros T U) (d : Nat) (u : U) : List (Item T U) :=
  (M.expand u).map fun | .inl t => .tok t | .inr u => .use (d + 1) u

/-- Code, and the tokens of the expansions so far. -/
abbrev State (T U : Type) := List (Item T U) × Nat

/-- One use is expanded, any of them, within both limits. -/
inductive Step (M : Macros T U) : State T U → State T U → Prop
  | expand {pre post : List (Item T U)} {d n : Nat} {u : U} :
      d < maxDepth → n + M.tokens (M.expand u) ≤ maxTokens →
      Step M (pre ++ .use d u :: post, n) (pre ++ (M.items d u ++ post), n + M.tokens (M.expand u))

/-- The errors of an expansion. -/
inductive Limit where
  /-- E0224, *expansion too deep*. -/
  | depth
  /-- E0231, *expansion too large*. -/
  | size
  deriving DecidableEq

/-- Expanding some use breaks a limit (macros.nested-expansions, macros.expansion-size). -/
inductive Fails (M : Macros T U) : State T U → Limit → Prop
  | depth {pre post : List (Item T U)} {d n : Nat} {u : U} :
      maxDepth ≤ d → Fails M (pre ++ .use d u :: post, n) .depth
  | size {pre post : List (Item T U)} {d n : Nat} {u : U} :
      d < maxDepth → maxTokens < n + M.tokens (M.expand u) →
      Fails M (pre ++ .use d u :: post, n) .size

/-- A number of steps, in some order. -/
inductive Steps (M : Macros T U) : Nat → State T U → State T U → Prop
  | refl {s : State T U} : Steps M 0 s s
  | step {k : Nat} {s s' s'' : State T U} : Step M s s' → Steps M k s' s'' → Steps M (k + 1) s s''

/-- Code without a use left. -/
def tokens (ts : List T) : List (Item T U) := ts.map .tok

/-! ## Progress and the bound on steps -/

/-- The uses left in code. -/
def pending : List (Item T U) → Nat
  | [] => 0
  | .tok _ :: c => pending c
  | .use _ _ :: c => pending c + 1

theorem pending_append (a b : List (Item T U)) : pending (a ++ b) = pending a + pending b := by
  induction a with
  | nil => simp [pending]
  | cons i a ih => cases i <;> simp [pending, ih]; omega

theorem Macros.pending_items (M : Macros T U) (d : Nat) (u : U) :
    4 * pending (M.items d u) ≤ M.tokens (M.expand u) := by
  unfold Macros.items Macros.tokens
  induction M.expand u with
  | nil => simp [pending]
  | cons i c ih =>
    cases i with
    | inl t => simp only [List.map_cons, pending, List.sum_cons]; omega
    | inr v =>
      have := M.four v
      simp only [List.map_cons, pending, List.sum_cons]
      omega

theorem Steps.bound {M : Macros T U} {k : Nat} {s s' : State T U} (h : Steps M k s s') :
    4 * k + 4 * pending s'.1 + s.2 ≤ s'.2 + 4 * pending s.1 := by
  induction h with
  | refl => omega
  | step h _ ih =>
    cases h with
    | @expand pre post d n u _ _ =>
      have := M.pending_items d u
      simp only [pending_append, pending] at ih ⊢
      omega

theorem Steps.within {M : Macros T U} {k : Nat} {s s' : State T U} (h : Steps M k s s')
    (hs : s.2 ≤ maxTokens) : s'.2 ≤ maxTokens := by
  induction h with
  | refl => exact hs
  | step h _ ih => cases h with | expand _ h => exact ih h

/-- **Expansion ends.** Whatever the order, a use that the user wrote leads to at most
25,001 expansions: each one after the first is of a use that some expansion holds in four
tokens or more, and all of them hold at most 100,000 (macros.expansion-size). -/
theorem steps_bounded {M : Macros T U} {k : Nat} {u : U} {s : State T U}
    (h : Steps M k ([.use 0 u], 0) s) : k ≤ 25001 := by
  have h₁ := h.bound
  have h₂ := h.within (Nat.zero_le _)
  simp only [pending, maxTokens] at h₁ h₂
  omega

/-- Code with no use to expand is tokens. -/
theorem done_or_pending (c : List (Item T U)) :
    (∃ ts : List T, c = tokens ts) ∨ ∃ pre d u post, c = pre ++ .use d u :: post := by
  induction c with
  | nil => exact .inl ⟨[], rfl⟩
  | cons i c ih =>
    cases i with
    | use d u => exact .inr ⟨[], d, u, c, rfl⟩
    | tok t =>
      rcases ih with ⟨ts, rfl⟩ | ⟨pre, d, u, post, rfl⟩
      · exact .inl ⟨t :: ts, rfl⟩
      · exact .inr ⟨.tok t :: pre, d, u, post, rfl⟩

/-- Expansion never waits: it is done, takes a step, or breaks a limit. -/
theorem progress (M : Macros T U) (s : State T U) :
    (∃ ts : List T, s.1 = tokens ts) ∨ (∃ s', Step M s s') ∨ ∃ e, Fails M s e := by
  obtain ⟨c, n⟩ := s
  rcases done_or_pending c with h | ⟨pre, d, u, post, rfl⟩
  · exact .inl h
  · right
    by_cases hd : d < maxDepth
    · by_cases hn : n + M.tokens (M.expand u) ≤ maxTokens
      · exact .inl ⟨_, .expand hd hn⟩
      · exact .inr ⟨_, .size hd (by omega)⟩
    · exact .inr ⟨_, .depth (by omega)⟩

/-! ## Every order gives the same code -/

/-- The code that uses stand for, and the tokens of all their expansions, with no order and no
limit on tokens. -/
inductive Full (M : Macros T U) : List (Item T U) → List T → Nat → Prop
  | nil : Full M [] [] 0
  | tok {t : T} {c : List (Item T U)} {ts : List T} {n : Nat} :
      Full M c ts n → Full M (.tok t :: c) (t :: ts) n
  | use {d : Nat} {u : U} {c : List (Item T U)} {ts us : List T} {n m : Nat} :
      d < maxDepth → Full M (M.items d u) ts n → Full M c us m →
      Full M (.use d u :: c) (ts ++ us) (M.tokens (M.expand u) + n + m)

variable {M : Macros T U}

theorem Full.of_tokens (ts : List T) : Full M (tokens ts) ts 0 := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .tok ih

theorem Full.tokens_eq {ts us : List T} {n : Nat} (h : Full M (tokens ts) us n) :
    us = ts ∧ n = 0 := by
  induction ts generalizing us n with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons t ts ih => cases h with | tok h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩

theorem Full.append {a b : List (Item T U)} {ts us : List T} {n m : Nat} (ha : Full M a ts n)
    (hb : Full M b us m) : Full M (a ++ b) (ts ++ us) (n + m) := by
  induction a generalizing ts n with
  | nil => cases ha; simpa using hb
  | cons i a ih =>
    cases ha with
    | tok ha => exact .tok (ih ha)
    | use hd hu ha =>
      have := Full.use hd hu (ih ha)
      rwa [← List.append_assoc, ← Nat.add_assoc] at this

theorem Full.split {a b : List (Item T U)} {ts : List T} {n : Nat} (h : Full M (a ++ b) ts n) :
    ∃ us vs k m, Full M a us k ∧ Full M b vs m ∧ ts = us ++ vs ∧ n = k + m := by
  induction a generalizing ts n with
  | nil => exact ⟨[], ts, 0, n, .nil, h, rfl, by omega⟩
  | cons i a ih =>
    cases h with
    | tok h =>
      obtain ⟨us, vs, k, m, ha, hb, rfl, rfl⟩ := ih h
      exact ⟨_, vs, k, m, .tok ha, hb, rfl, rfl⟩
    | use hd hu h =>
      obtain ⟨us, vs, k, m, ha, hb, rfl, rfl⟩ := ih h
      exact ⟨_, vs, _, m, .use hd hu ha, hb, by simp, by omega⟩

theorem Full.unique {c : List (Item T U)} {ts : List T} {n : Nat} (h : Full M c ts n) :
    ∀ {us : List T} {m : Nat}, Full M c us m → ts = us ∧ n = m := by
  induction h with
  | nil => intro us m h; cases h; exact ⟨rfl, rfl⟩
  | tok _ ih => intro us m h; cases h with | tok h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | use _ _ _ ih₁ ih₂ =>
    intro us m h
    cases h with
    | use _ h₁ h₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁
      obtain ⟨rfl, rfl⟩ := ih₂ h₂
      exact ⟨rfl, rfl⟩

/-- A step changes neither the code that is stood for nor the count of all tokens. -/
theorem Step.full_iff {s s' : State T U} (h : Step M s s') (ts : List T) (total : Nat) :
    (∃ n, Full M s.1 ts n ∧ s.2 + n = total) ↔ ∃ n, Full M s'.1 ts n ∧ s'.2 + n = total := by
  cases h with
  | expand hd _ =>
    constructor
    · rintro ⟨_, hf, rfl⟩
      obtain ⟨us, _, k, _, ha, hb, rfl, rfl⟩ := hf.split
      cases hb with
      | use _ hu hc => exact ⟨_, ha.append (hu.append hc), by dsimp only; omega⟩
    · rintro ⟨_, hf, rfl⟩
      obtain ⟨us, _, k, _, ha, hb, rfl, rfl⟩ := hf.split
      obtain ⟨vs, ws, l, m, hu, hc, rfl, rfl⟩ := hb.split
      exact ⟨_, ha.append (.use hd hu hc), by dsimp only; omega⟩

theorem Steps.full_iff {k : Nat} {s s' : State T U} (h : Steps M k s s') (ts : List T)
    (total : Nat) :
    (∃ n, Full M s.1 ts n ∧ s.2 + n = total) ↔ ∃ n, Full M s'.1 ts n ∧ s'.2 + n = total := by
  induction h with
  | refl => exact Iff.rfl
  | step h _ ih => exact (h.full_iff ts total).trans ih

/-- A run that finishes gives what its code stands for. -/
theorem Steps.finish {k : Nat} {s : State T U} {ts : List T} {n : Nat}
    (h : Steps M k s (tokens ts, n)) : ∃ m, Full M s.1 ts m ∧ s.2 + m = n :=
  (h.full_iff ts n).2 ⟨0, .of_tokens ts, rfl⟩

/-- **Every order gives the same expansion**: two runs that finish give the same code and count
the same tokens, whichever use each expanded first. So the order in which uses expand is not
observable in an expansion (macros.running). -/
theorem finish_unique {j k : Nat} {s : State T U} {ts us : List T} {n m : Nat}
    (h : Steps M j s (tokens ts, n)) (h' : Steps M k s (tokens us, m)) : ts = us ∧ n = m := by
  obtain ⟨a, ha, rfl⟩ := h.finish
  obtain ⟨b, hb, rfl⟩ := h'.finish
  obtain ⟨rfl, rfl⟩ := ha.unique hb
  exact ⟨rfl, rfl⟩

/-- **Whether a use has an expansion doesn't depend on the order**: when one run finishes within
the limits of macros.nested-expansions and macros.expansion-size, no run breaks one. -/
theorem finish_or_fail {j k : Nat} {s s' : State T U} {ts : List T} {n : Nat} {e : Limit}
    (hs : s.2 ≤ maxTokens) (h : Steps M j s (tokens ts, n)) (h' : Steps M k s s') :
    ¬ Fails M s' e := by
  obtain ⟨m, hf, hm⟩ := h.finish
  have hn : n ≤ maxTokens := h.within hs
  obtain ⟨l, hf, hl⟩ := (h'.full_iff ts n).1 ⟨m, hf, hm⟩
  intro hfail
  cases hfail with
  | depth hd =>
    obtain ⟨_, _, _, _, _, hb, _, _⟩ := hf.split
    cases hb with
    | use hd' _ _ => omega
  | size _ hsize =>
    obtain ⟨_, _, _, _, _, hb, _, rfl⟩ := hf.split
    cases hb with
    | use _ _ _ => dsimp only at hl; omega

end Stilt.Staging
