import Stilt.Grammar.Readings
import Stilt.Grammar.Unambiguous

/-!
# Where a grammar error is

A grammar error is at the first token from which no program can continue
(syntax.grammar-errors). The parser reads classes, and the class of a token can depend on
those after it: a `$` before `..` begins a spread, and a `without` before a `{` the limits of a
function type. So `parseAs` can stop at a token that others could follow. `readings` gives the
classes that some tokens could have, whatever comes after them, and `parseTokens` puts the error
at the first token where none of them goes on.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- Whether a program could begin with these tokens. -/
def goesOnTo (n : Name) (us : List Seen) : Bool :=
  (readings us).any fun vs =>
    match parseAs n vs with
    | .error (_ :: _) => false
    | _ => true

/-- The tokens from the first that no program goes on with. `vs` are those before `us`. -/
def firstError (n : Name) : (vs us : List Seen) → List Seen
  | _, [] => []
  | vs, u :: us => if goesOnTo n (vs ++ [u]) then firstError n (vs ++ [u]) us else u :: us

/-- Reads tokens as the production `n`. The parser stops at the error or before it. -/
def parseTokens (n : Name) (us : List Seen) : Grammar.Answer Term Name Seen :=
  match parseAs n us with
  | .tree f => .tree f
  | .error rest => .error (firstError n (us.take (us.length - rest.length)) rest)

theorem parseTokens_eq_tree {n : Name} {us : List Seen} {f : Forest Term Name Seen} :
    parseTokens n us = .tree f ↔ parseAs n us = .tree f := by
  unfold parseTokens
  split <;> simp_all

/-! ## An error is at one of the tokens -/

namespace Grammar

variable {T N A : Type} [DecidableEq T] [DecidableEq N] {g : Grammar T N} {cls : A → Nat}
variable {rank : N → Nat} {bound : Nat}

theorem run_suffix (hg : g.Sound rank bound) {fuel : Nat} {p : Point T N} {ts rest : List A}
    (h : g.run cls fuel p ts = .stuck rest) : ∃ us, ts = us ++ rest := by
  induction fuel generalizing p ts with
  | zero => cases h
  | succ fuel ih =>
    have stop : ∀ {ts : List A},
        (if p.nullable then Result.done (T := T) (N := N) .nil ts else .stuck ts) = .stuck rest →
        ∃ us, ts = us ++ rest := by
      intro ts h
      split at h <;> cases h
      exact ⟨[], rfl⟩
    cases ts with
    | nil => exact stop h
    | cons a ts =>
      simp only [run] at h
      split at h
      · exact stop h
      · split at h
        · cases h
        · obtain ⟨us, rfl⟩ := ih h
          exact ⟨a :: us, rfl⟩
      · split at h
        · rename_i kids us hk
          obtain ⟨hy, _⟩ := run_sound hg.nonempty hk
          split at h
          · cases h
          · obtain ⟨ws, rfl⟩ := ih h
            exact ⟨kids.yield ++ ws, by rw [hy, List.append_assoc]⟩
        · exact ih h

theorem parse_suffix (hg : g.Sound rank bound) {n : N} {ts rest : List A}
    (h : g.parse cls bound n ts = .error rest) : ∃ us, ts = us ++ rest := by
  unfold parse at h
  split at h
  · cases h
  · rename_i hr
    cases h
    exact ⟨_, (run_sound hg.nonempty hr).1⟩
  · rename_i hr
    cases h
    exact run_suffix hg hr
  · cases h
    exact ⟨[], rfl⟩

end Grammar

/-! ## Errors -/

theorem firstError_spec {n : Name} : ∀ {us vs : List Seen}, ∃ ws,
    us = ws ++ firstError n vs us ∧ (ws = [] ∨ goesOnTo n (vs ++ ws))
      ∧ ∀ u r, firstError n vs us = u :: r → goesOnTo n (vs ++ ws ++ [u]) = false := by
  intro us
  induction us with
  | nil => exact fun {vs} => ⟨[], by simp [firstError], .inl rfl, by simp [firstError]⟩
  | cons u us ih =>
    intro vs
    unfold firstError
    split
    · rename_i hu
      obtain ⟨ws, h₁, h₂, h₃⟩ := ih (vs := vs ++ [u])
      refine ⟨u :: ws, by rw [List.cons_append, ← h₁], .inr ?_, fun v r h => ?_⟩
      · rcases h₂ with rfl | h₂
        · exact hu
        · simpa using h₂
      · simpa using h₃ v r h
    · rename_i hu
      refine ⟨[], rfl, .inl rfl, fun v r h => ?_⟩
      cases h
      simpa using hu

/-- Where `goesOnTo` says no, no text that is read in one of the ways is the start of a program. -/
theorem not_program {n : Name} {us vs : List Seen} (h : goesOnTo n us = false)
    (hv : vs ∈ readings us) (ws : List Seen) (f : Forest Term Name Seen) :
    ¬ (IsTree n (vs ++ ws) f ∧ Settled n f) := by
  have hp := List.any_eq_false.1 h vs hv
  split at hp
  · rename_i u r he
    obtain ⟨xs, rfl⟩ := Grammar.parse_suffix sound he
    rw [List.append_assoc, List.cons_append]
    exact parseAs_error he _ f
  · simp at hp

/-- An error is at the first token from which no program can continue (syntax.grammar-errors). The
tokens before it can be read in a way that goes on. Those up to it begin no text of the production
`n`, whatever tokens follow them, with the classes that those give to the ones before. An error at
the end of the file says that the text is no program. -/
theorem parseTokens_error {n : Name} {eof : Nat × Nat} {ts : List Placed} {u : Seen} {r : List Seen}
    (h : parseTokens n (classify eof ts) = .error (u :: r)) :
    (∀ f, ¬ (IsTree n (classify eof ts) f ∧ Settled n f))
      ∧ (u.class_ = .endOfFile ∨ ∃ pre t rest, ts = pre ++ t :: rest ∧ u.tok = t.tok
        ∧ u.offset = t.offset
        ∧ ∀ eof' rest' f, ¬ (IsTree n (classify eof' (pre ++ t :: rest')) f ∧ Settled n f)) := by
  unfold parseTokens at h
  split at h
  · cases h
  rename_i start he
  simp only [Grammar.Answer.error.injEq] at h
  refine ⟨fun f hf => by (rw [parseAs_eq_tree.2 hf] at he; cases he), ?_⟩
  obtain ⟨xs, hx⟩ := Grammar.parse_suffix sound he
  have hxs : (classify eof ts).take ((classify eof ts).length - start.length) = xs := by
    simp [hx]
  rw [hxs] at h
  obtain ⟨ws, hw, _, hno⟩ := firstError_spec (n := n) (us := start) (vs := xs)
  rw [h] at hw
  have hno := hno u r h
  -- The tokens up to the error, and those of the text that they come from.
  have hall : classesFrom [] [] ts []
      ++ [{ class_ := .endOfFile, tok := .sep, offset := eof.1, line := eof.2 }]
      = (xs ++ ws) ++ u :: r := by
    rw [← classifyFrom_eq, List.append_assoc, ← hw, ← hx]
    rfl
  rcases List.append_eq_append_iff.1 hall with ⟨zs, hz₁, hz₂⟩ | ⟨zs, hz₁, hz₂⟩
  · cases zs with
    | nil => cases hz₂; exact .inl rfl
    | cons z zs => simp at hz₂
  · cases zs with
    | nil => cases hz₂; exact .inl rfl
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hz₂
      obtain ⟨rfl, _⟩ := hz₂
      obtain ⟨pre, t, rest, half, rfl, h₁, h₂, h₃, h₄⟩ := classesFrom_cut hz₁
      refine .inr ⟨pre, t, rest, rfl, h₁, h₂, fun eof' rest' f => ?_⟩
      have hmem := classesFrom_mem_readings (pre ++ [t]) (rest.map (·.tok) ++ [])
        (rest'.map (·.tok)) [] []
      rw [h₃] at hmem
      obtain ⟨b, q, hb⟩ := classifyFrom_append (pre ++ [t]) [] []
      have hb := hb rest'
      rw [List.append_assoc, List.singleton_append] at hb
      unfold classify
      rw [hb]
      rcases h₄ with rfl | ⟨s, rfl, hs, hs'⟩
      · rw [List.append_assoc]
        exact not_program hno hmem _ f
      · have he : (xs ++ ws) ++ [u, s] = ((xs ++ ws) ++ [u]) ++ [s] := by simp
        rw [he] at hmem
        obtain ⟨vs, hvs, hv⟩ := readings_half hs hs' hmem
        rw [hv, List.append_assoc, List.append_assoc]
        exact not_program hno hvs _ f

end Stilt.Grammar
