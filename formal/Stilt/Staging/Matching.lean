import Stilt.Staging.Patterns

/-!
# Matching a use

`runAll` matches a use's tokens as macros.matching orders it, with no way back: a fragment takes
the longest form of its kind, and a repetition runs as many rounds as it can, stopping before a
separator that no round follows. A round takes at least one token, which the Reference leaves
unsaid of a repetition whose rounds could hold nothing. What it finds is a way for the tokens to
fit (`runAll_fits`).

It finds a fit wherever there is one when nothing that may follow a repetition could begin a
round (`settledAll`, `runAll_complete`). Without that it may find none, as
`$($a: name)* $b: name` on `x y`, whose repetition leaves no name for `$b`:
`Stilt.Staging.SmallGrammar` runs it.
-/

namespace Stilt.Staging

/-- How many trees the longest form of a kind takes at the start of a list (macros.matching). -/
def Grammar.longest (G : Grammar) (k : Kind) (ts : List Tree) : Option Nat :=
  (List.range (ts.length + 1)).reverse.find? fun n => G.accepts k (ts.take n)

/-- Where a round begins: at once for the first, after its separator for another. -/
def roundStart (sep : Option Tok) (first : Bool) (ts : List Tree) : Option (List Tree) :=
  if first then some ts
  else match sep, ts with
    | none, ts => some ts
    | some s, .tok t :: rest => if t = s then some rest else none
    | some _, _ => none

/-- As many rounds as `step` matches, at most `n`, each taking one tree or more
(macros.matching). -/
def rounds (step : List Tree → Option (List Found × List Tree)) (sep : Option Tok) :
    Nat → Bool → List Tree → List (List Found) × List Tree
  | 0, _, ts => ([], ts)
  | n + 1, first, ts =>
    match roundStart sep first ts with
    | none => ([], ts)
    | some start =>
      match step start with
      | none => ([], ts)
      | some (fs, rest) =>
        if rest.length < start.length then
          let more := rounds step sep n false rest
          (fs :: more.1, more.2)
        else ([], ts)

section

variable (G : Grammar)

mutual

/-- Matches one matcher at the start of a list, and gives what is left (macros.matching). -/
def Matcher.run : Matcher → List Tree → Option (Found × List Tree)
  | .tok t, .tok t' :: ts => if t = t' then some (.tok, ts) else none
  | .tok _, _ => none
  | .group d ms, .group d' ts' :: ts =>
    if d = d' then
      match runAll ms ts' with
      | some (fs, []) => some (.group fs, ts)
      | _ => none
    else none
  | .group _ _, _ => none
  | .frag x k, ts => (G.longest k ts).map fun n => (.frag x k (ts.take n), ts.drop n)
  | .rep ms sep plus, ts =>
    let found := rounds (runAll ms) sep ts.length true ts
    if plus && found.1.isEmpty then none else some (.rep found.1, found.2)

/-- Matches matchers one after another. -/
def runAll : List Matcher → List Tree → Option (List Found × List Tree)
  | [], ts => some ([], ts)
  | m :: ms, ts =>
    match m.run ts with
    | none => none
    | some (f, rest) => (runAll ms rest).map fun p => (f :: p.1, p.2)

end

end

/-! ## What matching finds fits -/

section

variable {G : Grammar}

theorem Grammar.longest_some {k : Kind} {ts : List Tree} {n : Nat} (h : G.longest k ts = some n) :
    G.accepts k (ts.take n) = true ∧ ∀ m, m ≤ ts.length → G.accepts k (ts.take m) = true → m ≤ n := by
  unfold Grammar.longest at h
  refine ⟨by simpa using List.find?_some h, fun m hm ha => ?_⟩
  obtain ⟨as, bs, hl, hn⟩ := (List.find?_eq_some_iff_append.1 h).2
  -- A longer form would come before `n` in the list, which counts down.
  have hmem : m ∈ as ++ n :: bs := by rw [← hl]; simp; omega
  have hsorted : (as ++ n :: bs).Pairwise (· > ·) := by
    rw [← hl, List.pairwise_reverse]; exact List.pairwise_lt_range
  rcases List.mem_append.1 hmem with hmem | hmem
  · exact absurd ha (by simpa using hn m hmem)
  · rcases List.mem_cons.1 hmem with rfl | hmem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.1 (List.pairwise_append.1 hsorted).2.1).1 m hmem)

theorem Grammar.longest_isSome {k : Kind} {a r : List Tree} (h : G.accepts k a = true) :
    ∃ n, G.longest k (a ++ r) = some n := by
  have : (G.longest k (a ++ r)).isSome := by
    simp only [Grammar.longest, List.find?_isSome, List.mem_reverse, List.mem_range]
    exact ⟨a.length, by simp; omega, by simpa using h⟩
  exact Option.isSome_iff_exists.1 this

/-- The longest form at the start of a list whose rest ends a fragment is the form before it. -/
theorem Grammar.longest_eq {k : Kind} {a r : List Tree} (h : G.accepts k a = true)
    (hr : k.isOpen = true → Stops r) : G.longest k (a ++ r) = some a.length := by
  obtain ⟨n, hn⟩ := G.longest_isSome (r := r) h
  obtain ⟨hacc, hmax⟩ := Grammar.longest_some hn
  have hle : a.length ≤ n := hmax a.length (by simp) (by simpa using h)
  have hlen : n ≤ (a ++ r).length := by
    have := List.mem_of_find?_eq_some hn
    simp only [List.mem_reverse, List.mem_range] at this
    omega
  rw [hn]
  cases hk : k.isOpen with
  | false =>
    have h1 := G.accepts_one hk h
    have h2 := G.accepts_one hk hacc
    rw [List.length_take, Nat.min_eq_left hlen] at h2
    rw [h1, h2]
  | true =>
    rw [G.accepts_open hk] at h hacc
    rw [List.take_append, List.take_of_length_le hle] at hacc
    by_cases hc : r.take (n - a.length) = []
    · rcases List.take_eq_nil_iff.1 hc with hz | rfl
      · congr 1; omega
      · -- Nothing follows the form, so no form is longer.
        rw [List.append_nil] at hlen
        congr 1; omega
    · refine absurd ?_ (G.ends k hk a _ h hacc hc)
      cases r with
      | nil => simp at hc
      | cons t r =>
        cases hm : n - a.length with
        | zero => simp [hm] at hc
        | succ m => rw [List.take_succ_cons]; exact Stops.of_append (b := r.drop m) (by simpa using hr hk)

/-- A round begins past the separator, except the first. -/
theorem roundStart_eq {sep : Option Tok} {first : Bool} {ts start : List Tree}
    (h : roundStart sep first ts = some start) :
    ts = (if first then [] else sepTrees sep) ++ start := by
  unfold roundStart at h
  split at h
  · cases h; simp_all
  · split at h
    · cases h; simp_all [sepTrees]
    · split at h <;> simp_all [sepTrees]
    · cases h

theorem rounds_fits {ms : List Matcher} {sep : Option Tok}
    (hstep : ∀ ts fs rest, runAll G ms ts = some (fs, rest) → ∃ a, ts = a ++ rest ∧ FitsAll G ms a fs) :
    ∀ (n : Nat) (first : Bool) (ts : List Tree) (rs : List (List Found)) (rest : List Tree),
      rounds (runAll G ms) sep n first ts = (rs, rest) → ∃ a, Rounds G ms sep a rs ∧
        ts = (if first || rs.isEmpty then a else sepTrees sep ++ a) ++ rest := by
  intro n
  induction n with
  | zero => intro first ts rs rest h; cases h; exact ⟨[], .nil, by simp⟩
  | succ n ih =>
    intro first ts rs rest h
    unfold rounds at h
    split at h
    · cases h; exact ⟨[], .nil, by simp⟩
    · rename_i start hs
      have hts := roundStart_eq hs
      split at h
      · cases h; exact ⟨[], .nil, by simp⟩
      · rename_i fs rest' hr
        split at h
        · obtain ⟨a, rfl, ha⟩ := hstep _ _ _ hr
          cases hmore : rounds (runAll G ms) sep n false rest' with
          | mk more last =>
            rw [hmore] at h
            cases h
            obtain ⟨b, hb, hrest⟩ := ih false rest' more last hmore
            cases more with
            | nil =>
              cases hb
              refine ⟨a, .last ha, ?_⟩
              simp only [Bool.false_or, List.isEmpty_nil, ite_true, List.nil_append] at hrest
              rw [hts, hrest]
              cases first <;> simp
            | cons gs more =>
              refine ⟨a ++ (sepTrees sep ++ b), .cons ha hb, ?_⟩
              simp only [Bool.false_or, List.isEmpty_cons, Bool.false_eq_true, ite_false] at hrest
              rw [hts, hrest]
              cases first <;> simp
        · cases h; exact ⟨[], .nil, by simp⟩

mutual

theorem Matcher.run_fits : ∀ (m : Matcher) {ts rest : List Tree} {f : Found},
    m.run G ts = some (f, rest) → ∃ a, ts = a ++ rest ∧ Fits G m a f
  | .tok t, ts, rest, f, h => by
    rcases ts with _ | ⟨⟨t'⟩ | ⟨d, us⟩, ts⟩ <;> simp only [Matcher.run, reduceCtorEq] at h
    split at h
    · rename_i ht; subst ht; cases h; exact ⟨_, rfl, .tok⟩
    · cases h
  | .group d ms, ts, rest, f, h => by
    rcases ts with _ | ⟨⟨t'⟩ | ⟨d', us⟩, ts⟩ <;> simp only [Matcher.run, reduceCtorEq] at h
    split at h
    · rename_i hd; subst hd
      split at h
      · rename_i hr
        cases h
        obtain ⟨a, ha, hf⟩ := runAll_fits ms hr
        rw [List.append_nil] at ha
        subst ha
        exact ⟨_, rfl, .group hf⟩
      · cases h
    · cases h
  | .frag x k, ts, rest, f, h => by
    simp only [Matcher.run, Option.map_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    cases h
    exact ⟨ts.take n, (List.take_append_drop n ts).symm, .frag (Grammar.longest_some hn).1⟩
  | .rep ms sep plus, ts, rest, f, h => by
    simp only [Matcher.run] at h
    obtain ⟨a, ha, hts⟩ := rounds_fits (sep := sep) (fun ts fs rest => runAll_fits ms) ts.length true ts
      _ _ rfl
    split at h
    · cases h
    · rename_i hp
      cases h
      refine ⟨a, by simpa using hts, .rep ha fun hplus he => hp ?_⟩
      simp [hplus, he]

/-- What matching finds is a way for the tokens it took to fit the matchers
(macros.matching). -/
theorem runAll_fits : ∀ (ms : List Matcher) {ts rest : List Tree} {fs : List Found},
    runAll G ms ts = some (fs, rest) → ∃ a, ts = a ++ rest ∧ FitsAll G ms a fs
  | [], ts, rest, fs, h => by cases h; exact ⟨[], rfl, .nil⟩
  | m :: ms, ts, rest, fs, h => by
    simp only [runAll] at h
    split at h
    · cases h
    · rename_i f rest' hm
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨gs, rest''⟩, hr, h⟩ := h
      cases h
      obtain ⟨a, rfl, ha⟩ := Matcher.run_fits m hm
      obtain ⟨b, rfl, hb⟩ := runAll_fits ms hr
      exact ⟨a ++ b, by simp, .cons ha hb⟩

end

end

end Stilt.Staging
