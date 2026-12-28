import Stilt.Selection
import Stilt.Unreachable.Decide

/-!
# Arms that never run

An arm whose pattern, with each constant in it read as `_`, matches nothing that the earlier arms
leave is an unreachable arm (patterns.unreachable-arms). `Arm.neverMatches` decides it with
`leavesNone`, on the rows of the earlier arms that count (`armRows`). Such an arm never runs: a
`match` with it and one without it are the same evaluation, in every model of memory
(`select_neverMatches`). It rests on the earlier arms alone, so it holds whatever guard the arm has,
and whether or not the `match` is exhaustive.

An `if let` is a `match` of its one arm and a wildcard that runs its `else`, as the export writes it
(`Expr.ifLet`), so it is always exhaustive, and when its pattern alone covers the type, its `else`
never runs.

What the model leaves out: the warnings W0301 and W0303 themselves and their places, and arms on a
part whose type is the error type, which no program of the calculus has.
-/

namespace Stilt

namespace Eval

variable {σ : Type} {M : Memory σ} {run : Expr → Eval σ Value} {v : Value}

/-- A `match` whose first arms cover the value never looks at those after them. -/
theorem select_covered : ∀ {before : List Arm}, Covered before v → ∀ after after' : List Arm,
    select M run (before ++ after) v = select M run (before ++ after') v
  | [], h, _, _ => by obtain ⟨_, h, _⟩ := h; exact nomatch h
  | arm :: before, h, after, after' => by
    rw [List.cons_append, List.cons_append, select, select]
    cases hg : arm.guard with
    | some g =>
      simp only
      rw [select_covered (h.tail fun hn => by rw [hg] at hn; exact nomatch hn) after after']
    | none =>
      simp only
      cases hm : arm.pattern.matchOn v with
      | some us => rfl
      | none => exact select_covered (h.tail fun _ => hm) after after'

/-- An arm whose pattern doesn't match the value doesn't run. -/
theorem select_unmatched {arm : Arm} (hm : arm.pattern.matchOn v = none) :
    ∀ before after : List Arm,
      select M run (before ++ arm :: after) v = select M run (before ++ after) v
  | [], after => by
    rw [List.nil_append, List.nil_append, select]
    cases arm.guard with
    | none => simp only [hm]
    | some g => simp only [Pattern.ways_eq_nil hm, guarded]
  | b :: before, after => by
    rw [List.cons_append, List.cons_append, select, select, select_unmatched hm before after]

end Eval

/-! ## Unreachable arms -/

/-- Whether the usefulness algorithm finds that an arm of a `match` on a `τ` can never match after
the arms `before`: that its pattern, with each constant in it read as `_`, matches no value that
the earlier arms without guards or constants leave (patterns.unreachable-arms). -/
def Arm.neverMatches (D : Decls) (fuel : Nat) (before : List Arm) (τ : Ty) (arm : Arm) : Bool :=
  leavesNone D fuel (armRows before) [[arm.pattern.openConsts]] [τ]

variable {D : Decls} {η : REnv}

theorem Eval.Covered.of_row {arms : List Arm} {v : Value} {row : List Pattern}
    (hrow : row ∈ armRows arms) (hm : RowMatches row [v]) : Eval.Covered arms v := by
  obtain ⟨arm, harm, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨harm, hc⟩ := List.mem_filter.1 harm
  simp only [Arm.counts, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  exact ⟨arm, harm, hc.1, (rowMatches_cons.1 hm).1⟩

/-- Each value of its type that an arm found never to match does match is one that an earlier arm
without a guard takes (patterns.unreachable-arms). -/
theorem Arm.neverMatches_covered (hD : D.WellFormed) {fuel : Nat} {before : List Arm} {arm : Arm}
    {τ : Ty} {σs : List Ty} (hfit : PatFits D arm.pattern τ σs)
    (h : arm.neverMatches D fuel before τ = true) {v : Value} (hv : Value.Typed D v (τ.close η))
    (hm : (arm.pattern.matchOn v).isSome = true) : Eval.Covered before v := by
  obtain ⟨row, hrow, hr⟩ := leavesNone_sound hD fuel h _ (.cons hv .nil)
    ⟨_, List.mem_singleton_self _, by simp [patternsPlain, hfit.plain],
      rowMatches_cons.2 ⟨Pattern.matchOn_openConsts _ v hm, rowMatches_nil⟩⟩
  exact .of_row hrow hr

/-- **An unreachable arm never runs** (patterns.unreachable-arms): a `match` with an arm found never
to match is the `match` without it, on every value of its type, in every model of memory. -/
theorem select_neverMatches (hD : D.WellFormed) {fuel : Nat} {before after : List Arm} {arm : Arm}
    {τ : Ty} {σs : List Ty} (hfit : PatFits D arm.pattern τ σs)
    (h : arm.neverMatches D fuel before τ = true) {v : Value} (hv : Value.Typed D v (τ.close η))
    {σ : Type} (M : Memory σ) (run : Expr → Eval σ Value) :
    Eval.select M run (before ++ arm :: after) v = Eval.select M run (before ++ after) v := by
  cases hm : arm.pattern.matchOn v with
  | none => exact Eval.select_unmatched hm before after
  | some us =>
    exact Eval.select_covered (Arm.neverMatches_covered hD hfit h hv (by simp [hm])) _ _

/-! ## `if let` -/

/-- The arms of `if let p = e { body } else { other }` (expressions.if-let-matching). -/
def ifLetArms (p : Pattern) (body other : Expr) : List Arm :=
  [⟨p, p.binders, none, body⟩, ⟨.wild, [], none, other⟩]

/-- `if let p = e { body } else { other }`, for an `e` of type `τ`: a `match` of its one arm and a
wildcard. Without an `else`, `other` is `()`. -/
def Expr.ifLet (e : Expr) (τ : Ty) (p : Pattern) (body other : Expr) : Expr :=
  .match e τ (ifLetArms p body other)

/-- An `if let` is never an error of exhaustiveness: its arms cover every type
(expressions.if-let-matching). -/
theorem ifLet_exhaustive (D : Decls) (p : Pattern) (body other : Expr) (τ : Ty) :
    Exhaustive D (armRows (ifLetArms p body other)) [τ] := by
  refine .default (.done ?_)
  refine List.mem_flatMap.2 ⟨[.wild], List.mem_map.2 ⟨⟨.wild, [], none, other⟩, ?_, rfl⟩,
    List.mem_singleton_self _⟩
  exact List.mem_filter.2 ⟨by simp [ifLetArms], rfl⟩

/-- An `if let` runs its first block with the parts its pattern binds when the pattern matches the
value of `e`, evaluated once, and its `else` when it doesn't, as a `match` arm would be matched
(expressions.if-let-matching). -/
theorem ifLet_select {p : Pattern} {τ : Ty} {σs : List Ty} (hD : D.WellFormed)
    (hfit : PatFits D p τ σs) {v : Value} (hv : Value.Typed D v (τ.close η)) (body other : Expr)
    {σ : Type} (M : Memory σ) (run : Expr → Eval σ Value) :
    Eval.select M run (ifLetArms p body other) v = match p.matchOn v with
      | some us => Eval.withVars M (p.binders.zip us) (run body)
      | none => run other := by
  rw [ifLetArms, Eval.select]
  simp only
  cases hm : p.matchOn v with
  | none => simp [Eval.select, Pattern.matchOn, Eval.withVars]
  | some us =>
    have hl : p.binders.length = us.length :=
      hfit.length.trans (PatFits.bound hD hfit hv hm).length.symm
    simp only [hl, ↓reduceIte]

/-- **An `if let` that always matches** runs its first block and never its `else`: when the
usefulness algorithm finds that its one arm covers the type of `e`, every value of the type matches,
so another `else` changes nothing, and it is the `match` of that one arm, which is what a `let` of
the pattern runs before the rest of its block (expressions.if-let-always). -/
theorem ifLet_always (hD : D.WellFormed) {fuel : Nat} {p : Pattern} {body : Expr} {τ : Ty}
    (h : exhaustive D fuel (armRows [⟨p, p.binders, none, body⟩]) [τ] = true) {v : Value}
    (hv : Value.Typed D v (τ.close η)) (other : Expr) {σ : Type} (M : Memory σ)
    (run : Expr → Eval σ Value) :
    (p.matchOn v).isSome = true ∧ Eval.select M run (ifLetArms p body other) v =
      Eval.select M run [⟨p, p.binders, none, body⟩] v := by
  have hc : Eval.Covered [⟨p, p.binders, none, body⟩] v :=
    Exhaustive.select hD (armRows_exhaustive h) hv
  refine ⟨?_, Eval.select_covered hc [⟨.wild, [], none, other⟩] []⟩
  obtain ⟨arm, harm, -, hm⟩ := hc
  obtain rfl := List.mem_singleton.1 harm
  exact hm

/-! ## The promise -/

/-- What the checks of a `match`'s arms promise, for a program's declarations. -/
structure Decls.ArmsKept (D : Decls) : Prop where
  /-- patterns.unreachable-arms: an arm that the check finds can never match is never the one that
  runs, so the `match` without it is the same evaluation (`select_neverMatches`).

  Missing from patterns.unreachable-arms: the warning's place, and an arm with a pattern on a value
  of the error type. -/
  unreachable : ∀ (fuel : Nat) (before after : List Arm) (arm : Arm) {τ : Ty} {σs : List Ty}
      {η : REnv} {v : Value}, PatFits D arm.pattern τ σs →
      arm.neverMatches D fuel before τ = true → Value.Typed D v (τ.close η) →
      ∀ run : Expr → Eval Copy.State Value, Eval.select Copy.memory run (before ++ arm :: after) v =
        Eval.select Copy.memory run (before ++ after) v
  /-- expressions.if-let-matching: an `if let` covers every value, and runs its first block with
  the parts that its pattern binds, or its `else` (`ifLet_exhaustive`, `ifLet_select`). -/
  ifLet : ∀ (p : Pattern) (body other : Expr) {τ : Ty} {σs : List Ty},
      Exhaustive D (armRows (ifLetArms p body other)) [τ] ∧
      (PatFits D p τ σs → ∀ {η : REnv} {v : Value}, Value.Typed D v (τ.close η) →
        ∀ run : Expr → Eval Copy.State Value,
        Eval.select Copy.memory run (ifLetArms p body other) v = match p.matchOn v with
          | some us => Eval.withVars Copy.memory (p.binders.zip us) (run body)
          | none => run other)
  /-- expressions.if-let-always: an `if let` whose one arm the check finds covers the type always
  runs its first block, and never its `else` (`ifLet_always`).

  Missing from expressions.if-let-always: the warning W0303, its place, and the two cases that
  don't get it. -/
  always : ∀ (fuel : Nat) (p : Pattern) (body other : Expr) {τ : Ty} {η : REnv} {v : Value},
      exhaustive D fuel (armRows [⟨p, p.binders, none, body⟩]) [τ] = true →
      Value.Typed D v (τ.close η) → (p.matchOn v).isSome = true ∧
        ∀ run : Expr → Eval Copy.State Value, Eval.select Copy.memory run (ifLetArms p body other) v =
          Eval.select Copy.memory run [⟨p, p.binders, none, body⟩] v

theorem Decls.WellFormed.armsKept (hD : D.WellFormed) : D.ArmsKept where
  unreachable _ _ _ _ _ _ _ _ hfit h hv run := select_neverMatches hD hfit h hv Copy.memory run
  ifLet p body other _ _ := ⟨ifLet_exhaustive D p body other _,
    fun hfit _ _ hv run => ifLet_select hD hfit hv body other Copy.memory run⟩
  always _ _ _ other _ _ _ h hv := ⟨(ifLet_always hD h hv other Copy.memory fun _ => Eval.fail .stuck).1,
    fun run => (ifLet_always hD h hv other Copy.memory run).2⟩

end Stilt
