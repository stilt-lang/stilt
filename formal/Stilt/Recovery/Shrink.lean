/-!
# Shrinking a counterexample

The search of tests.shrinking, over any values `α` whose candidates `cands` lists: a property's
values are the tuple of its parameters, whose candidates are those of each parameter in order,
with the others as they are. `run` says how the closure's run on some values ends.

`counterexample_same` proves that the counterexample fails in the way that the case did, and
`counterexample_minimal` what more it guarantees: unless the 1,000 runs were used up, none of its
candidates fails so. That is all: `smaller_exists`, in `Stilt.Recovery.Chains`, is a property with
a smaller failing value that no candidate reaches. `shrink_ends` proves that the search would end
without the bound on runs, when no chain of candidates goes on for ever, as
`Stilt.Recovery.Chains` proves.
-/

namespace Stilt.Recovery

/-- How a run of a property's closure ends (tests.running-cases). -/
inductive Verdict where
  | holds
  /-- It returns `false`. -/
  | isFalse
  | raises
  /-- It panics, with the number of its kind. -/
  | panics (kind : Nat)
  deriving DecidableEq, Repr

/-- Whether a run fails in the way that the case did, `how` (tests.shrinking). A raise counts
whatever it raises, and a panic when its kind is the same. -/
def sameWay (how v : Verdict) : Bool := how ≠ .holds && v = how

/-- The search for a counterexample: `n` runs are left, `v` is the best value so far, and `cs`
are the candidates of `v` that are still to run. -/
def shrink {α : Type} (cands : α → List α) (run : α → Verdict) (how : Verdict) :
    Nat → α → List α → α
  | 0, v, _ => v
  | _ + 1, v, [] => v
  | n + 1, v, c :: cs =>
    if sameWay how (run c) then shrink cands run how n c (cands c)
    else shrink cands run how n v cs

/-- The counterexample of a case that fails with the values `v`. -/
def counterexample {α : Type} (cands : α → List α) (run : α → Verdict) (v : α) : α :=
  shrink cands run (run v) 1000 v (cands v)

variable {α : Type} {cands : α → List α} {run : α → Verdict} {how : Verdict}

theorem shrink_keeps {P : α → Prop} (hc : ∀ v c, P v → c ∈ cands v → P c) :
    ∀ n v cs, P v → (∀ c ∈ cs, P c) → P (shrink cands run how n v cs)
  | 0, _, _, h, _ => h
  | _ + 1, _, [], h, _ => h
  | n + 1, v, c :: cs, h, hs => by
    simp only [shrink]
    split
    · have := hs c List.mem_cons_self
      exact shrink_keeps hc n c _ this fun d hd => hc c d this hd
    · exact shrink_keeps hc n v cs h fun d hd => hs d (List.mem_cons_of_mem _ hd)

theorem shrink_same : ∀ n v cs, run v = how → run (shrink cands run how n v cs) = how
  | 0, _, _, h => h
  | _ + 1, _, [], h => h
  | n + 1, v, c :: cs, h => by
    simp only [shrink]
    split
    · rename_i hc
      simp only [sameWay, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact shrink_same n c _ hc.2
    · exact shrink_same n v cs h

/-- **A counterexample fails in the way that its case did** (tests.shrinking): it returns
`false`, raises, or panics with the same kind. So shrinking never turns one failure into
another, nor into a run that passes. -/
theorem counterexample_same (v : α) : run (counterexample cands run v) = run v :=
  shrink_same _ _ _ rfl

/-! ## What it guarantees -/

/-- How many runs the search makes. -/
def runs {α : Type} (cands : α → List α) (run : α → Verdict) (how : Verdict) :
    Nat → α → List α → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | n + 1, v, c :: cs =>
    if sameWay how (run c) then runs cands run how n c (cands c) + 1
    else runs cands run how n v cs + 1

/-- The closure runs at most as often as is allowed. -/
theorem runs_le : ∀ n v cs, runs cands run how n v cs ≤ n
  | 0, _, _ => Nat.le_refl _
  | _ + 1, _, [] => Nat.zero_le _
  | n + 1, v, c :: cs => by
    simp only [runs]
    split
    · exact Nat.succ_le_succ (runs_le n c _)
    · exact Nat.succ_le_succ (runs_le n v cs)

theorem shrink_minimal : ∀ n v (tried cs : List α), cands v = tried ++ cs →
    (∀ c ∈ tried, sameWay how (run c) = false) → runs cands run how n v cs < n →
    ∀ c ∈ cands (shrink cands run how n v cs), sameWay how (run c) = false
  | 0, _, _, _, _, _, hr => by simp [runs] at hr
  | _ + 1, v, tried, [], h, ht, _ => by
    simp only [shrink]; rw [h, List.append_nil]; exact ht
  | n + 1, v, tried, c :: cs, h, ht, hr => by
    simp only [shrink]
    simp only [runs] at hr
    split
    · rename_i hc
      rw [ite_eq_left hc] at hr
      exact shrink_minimal n c [] _ rfl (fun _ h => absurd h List.not_mem_nil) (by omega)
    · rename_i hc
      rw [ite_eq_right hc] at hr
      refine shrink_minimal n v (tried ++ [c]) cs (by rw [h]; simp) (fun d hd => ?_) (by omega)
      rcases List.mem_append.1 hd with hd | hd
      · exact ht d hd
      · rw [List.mem_singleton.1 hd]; simpa using hc

/-- **What a counterexample guarantees** (tests.shrinking): when the search ended before its
1,000 runs, no candidate of the counterexample fails in the way that the case did. -/
theorem counterexample_minimal {v : α} (h : runs cands run (run v) 1000 v (cands v) < 1000) :
    ∀ c ∈ cands (counterexample cands run v), sameWay (run v) (run c) = false :=
  shrink_minimal _ _ [] _ rfl (fun _ h => absurd h List.not_mem_nil) h

/-- Shrinking ends without the bound on runs, when no chain of candidates goes on for ever: from
some number of runs on, more change nothing. -/
theorem shrink_ends {v : α} (hv : Acc (fun c v => c ∈ cands v) v) (how : Verdict) :
    ∃ N, ∀ n ≥ N, runs cands run how n v (cands v) < n := by
  induction hv with
  | intro v _ ih =>
    have key : ∀ cs, (∀ c ∈ cs, c ∈ cands v) → ∃ N, ∀ n ≥ N, runs cands run how n v cs < n := by
      intro cs
      induction cs with
      | nil =>
        intro _
        exact ⟨1, fun n hn => by cases n with | zero => omega | succ n => simp [runs]⟩
      | cons c cs ihcs =>
        intro hcs
        obtain ⟨N, hN⟩ := ihcs fun d hd => hcs d (List.mem_cons_of_mem _ hd)
        obtain ⟨M, hM⟩ := ih c (hcs c List.mem_cons_self)
        refine ⟨max N M + 1, fun n hn => ?_⟩
        cases n with
        | zero => omega
        | succ n =>
          simp only [runs]
          split
          · have := hM n (by omega); omega
          · have := hN n (by omega); omega
    exact key _ fun _ h => h

/-- A property that fails in one way on every value shrinks to a value without candidates. -/
theorem always_fails {v : α} (hf : ∀ w, run w = run v) (hv : run v ≠ .holds)
    (h : runs cands run (run v) 1000 v (cands v) < 1000) :
    cands (counterexample cands run v) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  have := counterexample_minimal h c hc
  simp [sameWay, hf c, hv] at this

end Stilt.Recovery
