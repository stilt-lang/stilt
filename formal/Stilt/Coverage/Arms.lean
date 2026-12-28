import Stilt.Coverage.Build
import Stilt.Coverage.Ends
import Stilt.Coverage.Literals

/-!
# The arms of a `match`

The two checks on the arms of a `match`, both decided and both proved right in each direction
for the calculus's values and matching.

* `uncovered D τ arms` answers whether the arms cover the type `τ` (patterns.algorithm), with a
  missing pattern when they don't. `uncovered_iff` proves that it accepts exactly the arms that
  leave no value of `τ`, and `uncovered_value` that the pattern it gives names values of `τ`, some
  of them real, that no arm without a guard or a constant matches (patterns.non-exhaustive-matches
  and patterns.guards-and-constants).
* `unreachable D τ before p` answers whether an arm `p` after the arms `before` can never match
  (patterns.unreachable-arms). `unreachable_never` proves that such an arm never runs, and
  `reachable_value` that any other has a value that the arms before leave.

The values are those of the types that a call gives the type parameters in scope: a claim that
nothing is left holds of every call, and a value left exists in every call that gives them types
with values. `uncovered_value` and `reachable_value` ask that the arms hold fewer than 256 integer
literals, for the reason that `Stilt.Coverage.Witness` gives.
-/

namespace Stilt.Coverage

variable {D : Decls} {m : Bool}

/-- The rows of the arms that cover values: those without a guard or a constant. -/
def covering (D : Decls) (m : Bool) (τ : Ty) (arms : List Arm) : List (List Pat) :=
  (arms.filter Arm.counts).map fun a => [read D m τ a.pattern]

/-- Whether the arms leave a value of the type, with a pattern for those left. -/
def uncovered (D : Decls) (τ : Ty) (arms : List Arm) : Answer :=
  useful D (fuelFor (covering D true τ arms) .wild) [τ] (covering D true τ arms) [.wild]

/-- Whether an arm matches a value that the arms before it leave, with a pattern for those. -/
def reached (D : Decls) (τ : Ty) (before : List Arm) (p : Pattern) : Answer :=
  useful D (fuelFor (covering D true τ before) (read D true τ p)) [τ] (covering D true τ before) [read D true τ p]

/-- Whether an arm can never match (patterns.unreachable-arms). -/
def unreachable (D : Decls) (τ : Ty) (before : List Arm) (p : Pattern) : Bool :=
  match reached D τ before p with
  | .no => true
  | _ => false

/-- The pattern of each arm fits the type matched. -/
def ArmsFit (D : Decls) (τ : Ty) (arms : List Arm) : Prop := ∀ a ∈ arms, ∃ σs, PatFits D a.pattern τ σs

theorem covering_fit (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms) :
    RowsFit D (covering D m τ arms) [τ] := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  obtain ⟨σs, hp⟩ := h a ((List.mem_filter.1 ha).1)
  exact .cons (read_fits hD hp) .nil

theorem matchesAll_one {p : Pat} {v : Value} : matchesAll [p] [v] = p.matches v := by
  simp [matchesAll]

theorem all_one {V : Value → Ty → Prop} {v : Value} {τ : Ty} (h : V v τ) : All V [v] [τ] := .cons h .nil

theorem Arm.noConst {a : Arm} (h : a.counts = true) : a.pattern.hasConst = false := by
  simp only [Arm.counts, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- A row of the arms matches a value when an arm that covers values does. -/
theorem covering_matches (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {s : TySubst} {η : REnv} {v : Value} (hv : typedAt D s η v τ) :
    (∃ r ∈ covering D m τ arms, matchesAll r [v] = true) ↔ ∃ a ∈ arms, a.counts = true ∧ Hits a.pattern v := by
  have R := typedAt_reads hD s η
  constructor
  · rintro ⟨r, hr, hm⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    obtain ⟨ha, hc⟩ := List.mem_filter.1 ha
    obtain ⟨σs, hp⟩ := h a ha
    rw [matchesAll_one] at hm
    exact ⟨a, ha, hc, (read_same R hD hp hv).2 (Arm.noConst hc) hm⟩
  · rintro ⟨a, ha, hc, hm⟩
    obtain ⟨σs, hp⟩ := h a ha
    refine ⟨_, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, hc⟩, rfl⟩, ?_⟩
    rw [matchesAll_one]
    exact (read_same R hD hp hv).1 hm

/-! ## Exhaustive arms -/

theorem uncovered_ne_out (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms) :
    uncovered D τ arms ≠ .out := fuelFor_ends hD.ctorNames (covering_fit (m := true) hD h) .wild

/-- **Arms accepted cover every value of the type** (patterns.algorithm), whatever types a call
gives the type parameters: an arm without a guard or a constant matches it. -/
theorem uncovered_no (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    (hno : uncovered D τ arms = .no) (s : TySubst) (η : REnv) {v : Value} (hv : typedAt D s η v τ) :
    ∃ a ∈ arms, a.counts = true ∧ Hits a.pattern v := by
  have := useful_says (typedAt_reads hD s η) hD.ctorNames (fuelFor (covering D true τ arms) .wild)
    (covering_fit (m := true) hD h) (.cons .wild .nil)
  rw [show useful D _ [τ] (covering D true τ arms) [.wild] = .no from hno] at this
  exact (covering_matches (m := true) hD h hv).1 (this [v] (all_one hv) (by simp [matchesAll, Pat.matches]))

/-- What a call must give for a value to be shown: type arguments that have values, which make
the type ground. The patterns name fewer than 256 integers. -/
structure Shown (D : Decls) (τ : Ty) (s : TySubst) (ps : List Pattern) : Prop where
  views : ViewsDeclared D
  args : ∀ p ∈ s, Ty.Inhabited D p.2
  good : Good (τ.substTys s)
  ints : ∃ l : List Int, l.length < 256 ∧ ∀ p ∈ ps, ∀ n ∈ p.ints, n ∈ l

theorem covering_ints {τ : Ty} {arms : List Arm} {l : List Int}
    (h : ∀ p ∈ arms.map Arm.pattern, ∀ n ∈ p.ints, n ∈ l) : IntsIn l (covering D m τ arms) := by
  intro r hr n hn
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  simp only [patsInts, List.append_nil] at hn
  exact h _ (List.mem_map_of_mem ((List.mem_filter.1 ha).1)) n (read_ints D m _ τ n hn)

/-- **A missing pattern is right**: a value of the type that it matches exists, and none that it
matches is matched by an arm without a guard or a constant
(patterns.non-exhaustive-matches). -/
theorem uncovered_value (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {w : List Pat} (hw : uncovered D τ arms = .yes w) {s : TySubst}
    (hs : Shown D τ s (arms.map Arm.pattern)) (η : REnv) : ∃ p, w = [p] ∧
      (∃ v, typedAt D s η v τ ∧ p.matches v = true) ∧
      ∀ v, typedAt D s η v τ → p.matches v = true → ∀ a ∈ arms, a.counts = true → ¬ Hits a.pattern v := by
  have R := typedAt_reads hD s η
  have says := useful_says R hD.ctorNames (fuelFor (covering D true τ arms) .wild)
    (covering_fit (m := true) hD h) (.cons .wild .nil)
  rw [show useful D _ [τ] (covering D true τ arms) [.wild] = .yes w from hw] at says
  obtain ⟨says, hl⟩ := says
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨l, hlt, hl⟩ := hs.ints
  obtain ⟨vs, hvs, hm⟩ := useful_real (typedAt_makes hD hs.views hs.args η) hD.ctorNames hlt _
    (covering_fit (m := true) hD h) (.cons .wild .nil) (fun σ hσ => List.mem_singleton.1 hσ ▸ hs.good)
    (covering_ints hl) hw
  refine ⟨p, rfl, ?_, fun v hv hpm a ha hc hit => ?_⟩
  · cases hvs with
    | cons hv hvs =>
      cases hvs
      exact ⟨_, hv, by simpa [matchesAll] using hm⟩
  · obtain ⟨r, hr, hrm⟩ := (covering_matches (m := true) hD h hv).2 ⟨a, ha, hc, hit⟩
    rw [(says [v] (all_one hv) (by simpa [matchesAll] using hpm)).2 r hr] at hrm
    exact nomatch hrm

/-- **The check accepts exactly the exhaustive arms**: those of which one without a guard or a
constant matches each value of the type. -/
theorem uncovered_iff (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {s : TySubst} (hs : Shown D τ s (arms.map Arm.pattern)) (η : REnv) :
    uncovered D τ arms = .no ↔
      ∀ v, typedAt D s η v τ → ∃ a ∈ arms, a.counts = true ∧ Hits a.pattern v := by
  refine ⟨fun hno v hv => uncovered_no hD h hno s η hv, fun hall => ?_⟩
  cases hu : uncovered D τ arms with
  | no => rfl
  | out => exact absurd hu (uncovered_ne_out hD h)
  | yes w =>
    obtain ⟨p, -, ⟨v, hv, hm⟩, hnone⟩ := uncovered_value hD h hu hs η
    obtain ⟨a, ha, hc, hit⟩ := hall v hv
    exact absurd hit (hnone v hv hm a ha hc)

/-- A `match` with no arms is accepted exactly on a type without values
(patterns.empty-matches). -/
theorem uncovered_nil (hD : D.WellFormed) {τ : Ty} {s : TySubst}
    (hs : Shown D τ s []) : uncovered D τ [] = .no ↔ ¬ Ty.Inhabited D τ := by
  have hη : REnv := fun _ => []
  rw [uncovered_iff hD (arms := []) (fun a ha => nomatch ha) hs hη]
  constructor
  · intro h hi
    obtain ⟨v, hv⟩ := (typedAt_makes hD hs.views hs.args hη).some hs.good hi
    obtain ⟨a, ha, -⟩ := h v hv
    exact nomatch ha
  · intro h v hv
    exact absurd (Ty.Inhabited.of_substTys hD.paramsDeclared s (hv.inhabited hD _ hη rfl) τ rfl) h

/-! ## Unreachable arms -/

/-- **An arm reported unreachable never runs** (patterns.unreachable-arms): an arm before it,
without a guard or a constant, matches every value that it matches. -/
theorem unreachable_never (hD : D.WellFormed) {τ : Ty} {before : List Arm} {p : Pattern} {σs : List Ty}
    (h : ArmsFit D τ before) (hp : PatFits D p τ σs) (hu : unreachable D τ before p = true)
    (s : TySubst) (η : REnv) {v : Value} (hv : typedAt D s η v τ) (hit : Hits p v) :
    ∃ a ∈ before, a.counts = true ∧ Hits a.pattern v := by
  have R := typedAt_reads hD s η
  have := useful_says R hD.ctorNames (fuelFor (covering D true τ before) (read D true τ p))
    (covering_fit (m := true) hD h) (.cons (read_fits (m := true) hD hp) .nil)
  simp only [unreachable] at hu
  split at hu
  · rename_i hno
    rw [show useful D _ [τ] (covering D true τ before) [read D true τ p] = .no from hno] at this
    refine (covering_matches (m := true) hD h hv).1 (this [v] (all_one hv) ?_)
    rw [matchesAll_one]
    exact (read_same (m := true) R hD hp hv).1 hit
  · exact nomatch hu

/-- **An arm that isn't reported has a value left**: one of the type that no arm before it without
a guard or a constant matches, and that it matches itself when it holds no constant. -/
theorem reachable_value (hD : D.WellFormed) {τ : Ty} {before : List Arm} {p : Pattern} {σs : List Ty}
    (h : ArmsFit D τ before) (hp : PatFits D p τ σs) (hu : unreachable D τ before p = false)
    {s : TySubst} (hs : Shown D τ s (p :: before.map Arm.pattern)) (η : REnv) :
    ∃ v, typedAt D s η v τ ∧ (read D true τ p).matches v = true ∧ (p.hasConst = false → Hits p v) ∧
      ∀ a ∈ before, a.counts = true → ¬ Hits a.pattern v := by
  have R := typedAt_reads hD s η
  have hr := covering_fit (m := true) hD h
  have hq := FitsAll.cons (read_fits (m := true) hD hp) .nil
  have says := useful_says R hD.ctorNames (fuelFor (covering D true τ before) (read D true τ p)) hr hq
  cases ha : reached D τ before p with
  | no => simp [unreachable, ha] at hu
  | out => exact absurd ha (fuelFor_ends hD.ctorNames hr (read_fits (m := true) hD hp))
  | yes w =>
    rw [show useful D _ [τ] (covering D true τ before) [read D true τ p] = .yes w from ha] at says
    obtain ⟨l, hlt, hl⟩ := hs.ints
    obtain ⟨vs, hvs, hm⟩ := useful_real (typedAt_makes hD hs.views hs.args η) hD.ctorNames hlt _ hr hq
      (fun σ hσ => List.mem_singleton.1 hσ ▸ hs.good)
      (covering_ints fun p hp => hl p (List.mem_cons_of_mem _ hp)) ha
    obtain ⟨hqm, hrows⟩ := says.1 vs hvs hm
    cases hvs with
    | @cons v _ vs _ hv hvs =>
      cases hvs
      rw [matchesAll_one] at hqm
      refine ⟨v, hv, hqm, fun hc => (read_same (m := true) R hD hp hv).2 hc hqm, fun a ha hc hit => ?_⟩
      obtain ⟨r, hr, hrm⟩ := (covering_matches (m := true) hD h hv).2 ⟨a, ha, hc, hit⟩
      rw [hrows r hr] at hrm
      exact nomatch hrm

end Stilt.Coverage
