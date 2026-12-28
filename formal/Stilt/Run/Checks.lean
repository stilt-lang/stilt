import Stilt.Accepted

/-!
# The checks that a program is run through

Every check of `Program.Accepted` but typing is a computation, on a program none of whose
functions keeps a limit that asks for a set of functions (`Program.unlimited`), as the export
writes every program: `Program.failedChecks` names those that a program fails, and a well-typed
program that fails none is accepted (`Program.WellTyped.accepted`), so `soundness` holds of it.

`stilt-model` runs them on each program that the reference interpreter exports, which its checker
has accepted: one that fails a check is one on which the calculus and the checker disagree
(`Program.disagreements`). Two disagreements are known, both of what the export writes and not of the
program, and `soundness` says nothing of a program that has one:

* a program that calls `par.fold` or `Iter.fold`. The export writes each once, generic in the type
  of its result, and the checks of views refuse a body whose type parameter may stand for a view
  that reads what the body binds;
* a field of type `T` read through an `Option` in a function that the program uses at an `Option`.
  `Form.Known` is about the function as it is written, and the export writes it at each instance.

What is left is `Program.WellTyped`, a derivation, for which there is no procedure.
-/

namespace Stilt

/-- Whether no function of a program and not `main` keeps a limit whose check asks for a set of
functions: `panic`, `overflow`, `div`, `alloc` and `copy` (facts.without). The capabilities'
limits are computed. -/
def Program.unlimited (p : Program) : Bool :=
  let free := fun l : Limits => !(l.panic || l.overflow || l.div || l.alloc || l.copy)
  p.decls.fns.all (free ·.limits) && free p.limits

namespace Program

variable {p : Program}

private theorem unlimited_fns (h : p.unlimited = true) {d : FnDecl} (hd : d ∈ p.decls.fns) :
    d.limits.panic = false ∧ d.limits.overflow = false ∧ d.limits.div = false ∧
      d.limits.alloc = false ∧ d.limits.copy = false := by
  simp only [unlimited, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 d hd
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

private theorem unlimited_main (h : p.unlimited = true) :
    p.limits.panic = false ∧ p.limits.overflow = false ∧ p.limits.div = false ∧
      p.limits.alloc = false ∧ p.limits.copy = false := by
  simp only [unlimited, Bool.and_eq_true] at h
  have := h.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

/-- The set of no function, which every limit that nothing asks for is kept by. -/
private def none' (overflows panics : Bool) : Limited :=
  ⟨fun _ => false, fun _ _ => false, overflows, panics⟩

private theorem panicKept (limited : Limits → Bool) (overflows panics : Bool)
    (hfns : ∀ d ∈ p.decls.fns, limited d.limits = false) (hmain : limited p.limits = false) :
    p.PanicKeptBy limited overflows panics :=
  ⟨none' overflows panics, rfl, rfl, ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩,
    fun d hd h => absurd h (by simp [hfns d hd]), fun h => absurd h (by simp [hmain])⟩

private theorem inPlace (h : p.unlimited = true) : p.decls.InPlaceParams fun _ _ => false :=
  ⟨fun _ _ h => (nomatch h), fun d hd ha => absurd ha (by simp [(unlimited_fns h hd).2.2.2.1])⟩

/-- A program in which nothing asks for them keeps the limits against `panic`, `overflow`, `div`,
`alloc` and `copy` (facts.without). -/
theorem limits_of_unlimited (h : p.unlimited = true) :
    p.PanicLimited ∧ p.OverflowLimited ∧ p.OverflowAloneLimited ∧ p.DivLimited ∧ p.AllocLimited ∧
      p.CopyLimited :=
  ⟨panicKept _ _ _ (fun d hd => (unlimited_fns h hd).1) (unlimited_main h).1,
    panicKept _ _ _ (fun d hd => by simp [(unlimited_fns h hd).1]) (by simp [(unlimited_main h).1]),
    panicKept _ _ _ (fun d hd => (unlimited_fns h hd).2.1) (unlimited_main h).2.1,
    ⟨none' true false, fun _ => 0, fun _ => .parts 0, fun _ => [], fun _ _ _ h => (nomatch h),
      fun _ _ _ _ h => (nomatch h), fun d hd ha => absurd ha (by simp [(unlimited_fns h hd).2.2.1]),
      fun ha => absurd ha (by simp [(unlimited_main h).2.2.1])⟩,
    ⟨none' true false, fun _ _ => false, inPlace h,
      ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩,
      fun d hd ha => absurd ha (by simp [(unlimited_fns h hd).2.2.2.1]),
      fun ha => absurd ha (by simp [(unlimited_main h).2.2.2.1])⟩,
    ⟨none' true false, fun _ _ => false, inPlace h,
      ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩,
      fun d hd ha => absurd ha (by simp [(unlimited_fns h hd).2.2.2.2]),
      fun ha => absurd ha (by simp [(unlimited_main h).2.2.2.2])⟩⟩

end Program

/-! ## Each check as a computation -/

instance (p : Program) : Decidable p.Exclusive := by unfold Program.Exclusive; exact inferInstance
instance (p : Program) : Decidable p.HeldNames := by unfold Program.HeldNames; exact inferInstance
instance (p : Program) : Decidable p.ViewsRead := by unfold Program.ViewsRead; exact inferInstance
instance (p : Program) : Decidable p.ViewsContained := by unfold Program.ViewsContained; exact inferInstance
instance (p : Program) : Decidable p.OneShot := by unfold Program.OneShot; exact inferInstance
instance (p : Program) : Decidable p.Locks := by unfold Program.Locks; exact inferInstance
instance (p : Program) : Decidable p.Projections := by unfold Program.Projections; exact inferInstance
instance (p : Program) : Decidable p.ViewsWrite := by unfold Program.ViewsWrite; exact inferInstance
instance (p : Program) : Decidable p.ScopesKept := by unfold Program.ScopesKept; exact inferInstance
instance (p : Program) : Decidable p.LazyLocks := by unfold Program.LazyLocks; exact inferInstance
instance (p : Program) : Decidable p.WithPaired := by unfold Program.WithPaired; exact inferInstance

/-- Whether a type is an `Option<V>`. -/
private def Ty.isOption : Ty → Bool
  | .variant R [_] => R == optionName
  | _ => false

private theorem Ty.isOption_iff {U : Ty} : U.isOption = false ↔ ∀ V : Ty, U ≠ V.option := by
  unfold Ty.isOption
  split
  · rename_i R V
    constructor
    · intro h W e
      cases e
      simp at h
    · intro h
      simp only [beq_eq_false_iff_ne]
      exact fun e => h V (by rw [e])
  · rename_i h
    simp only [true_iff]
    exact fun V e => h _ V e

instance (f : Form) (m : Expr) : Decidable (Form.Known f m) := by
  unfold Form.Known
  split
  · exact decidable_of_iff _ Ty.isOption_iff
  · exact .isTrue trivial

instance (p : Program) : Decidable p.FormsKnown := by unfold Program.FormsKnown; exact inferInstance

/-- Whether a head isn't a record's whose name `P` picks. -/
private def Head.isNo (P : Name → Bool) : Head → Bool
  | .record R => !P R
  | _ => true

private theorem Head.isNo_iff {P : Name → Bool} {h : Head} :
    h.isNo P = true ↔ ∀ R, h = .record R → P R = false := by
  cases h <;> simp [Head.isNo]

instance (D : Decls) : Decidable D.AnonymousRecords :=
  decidable_of_iff ((∀ r ∈ D.records, anonymousName r.name = true → r.fields ≠ [] ∧ r.typeParams = []) ∧
    (∀ r ∈ D.records, anonymousName r.name = true → (r.fields.map Prod.fst).Pairwise (· < ·)) ∧
    (∀ r ∈ D.records, ∀ r' ∈ D.records, anonymousName r.name = true →
      anonymousName r'.name = true → r.fields.Perm r'.fields → r.name = r'.name) ∧
    (∀ i ∈ D.impls, anonymousName i.type = false) ∧
    ∀ i ∈ D.traitImpls, i.type.isNo anonymousName = true)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi => Head.isNo_iff.1 (h.2.2.2.2 i hi)⟩,
      fun h => ⟨h.fields, h.sorted, h.same, h.noInherent, fun i hi => Head.isNo_iff.2 (h.noImpls i hi)⟩⟩

/-- Whether the fields are an array's, its list alone. -/
private def isArrayFields : List (Name × Ty) → Bool
  | [(f, .list _)] => f == arrayField
  | _ => false

private theorem isArrayFields_iff {fs : List (Name × Ty)} :
    isArrayFields fs = true ↔ ∃ τ, fs = [(arrayField, .list τ)] := by
  unfold isArrayFields
  split
  · simp
  · rename_i h
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun τ e => h _ τ e

instance (D : Decls) : Decidable D.Arrays :=
  decidable_of_iff ((∀ r ∈ D.records, arrayName r.name = true →
      r.typeParams = [] ∧ (arraySize? r.name).isSome ∧ isArrayFields r.fields = true) ∧
    (∀ i ∈ D.impls, arrayName i.type = false) ∧ ∀ i ∈ D.traitImpls, i.type.isNo arrayName = true)
    ⟨fun h => ⟨fun r hr ha => ⟨(h.1 r hr ha).1, (h.1 r hr ha).2.1, isArrayFields_iff.1 (h.1 r hr ha).2.2⟩,
        h.2.1, fun i hi => Head.isNo_iff.1 (h.2.2 i hi)⟩,
      fun h => ⟨fun r hr ha => ⟨(h.records r hr ha).1, (h.records r hr ha).2.1,
        isArrayFields_iff.2 (h.records r hr ha).2.2⟩, h.noInherent,
        fun i hi => Head.isNo_iff.2 (h.noImpls i hi)⟩⟩

/-- Whether a record literal, if it is an array's, has as many elements as its size. -/
private def arrayLitOk : Name × List (Name × Expr) → Bool
  | (R, [(f, .list _ es)]) =>
    !(arrayName R && f == arrayField) || arraySize? R == some (es.length : Int)
  | _ => true

private theorem arrayLitOk_iff {l : Name × List (Name × Expr)} : arrayLitOk l = true ↔
    (arrayName l.1 = true → ∀ τ es, l.2 = [(arrayField, Expr.list τ es)] →
      arraySize? l.1 = some (es.length : Int)) := by
  unfold arrayLitOk
  split
  · rename_i R f τ es
    constructor
    · intro h ha τ' es' he
      simp only [List.cons.injEq, Prod.mk.injEq, Expr.list.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simpa [ha] using h
    · intro h
      by_cases ha : arrayName R = true
      · by_cases hf : f = arrayField
        · subst hf; simp [h ha τ es rfl]
        · simp [hf]
      · simp [ha]
  · rename_i h
    simp only [true_iff]
    intro _ τ es he
    obtain ⟨R, fs⟩ := l
    exact absurd (congrArg (Prod.mk R) he) (h R arrayField τ es)

instance (p : Program) : Decidable p.ArrayLiterals :=
  decidable_of_iff (∀ l ∈ p.recordLits, arrayLitOk l = true)
    ⟨fun h l hl => arrayLitOk_iff.1 (h l hl), fun h l hl => arrayLitOk_iff.2 (h l hl)⟩

/-- The name of a check that fails, and nothing of one that passes. -/
private def check (name : String) (passes : Bool) : List String := if passes then [] else [name]

private theorem check_nil {name : String} {passes : Bool} : check name passes = [] ↔ passes = true := by
  cases passes <;> simp [check]

namespace Program

/-- The checks of `Program.Accepted` but typing that `p` fails, each by its field's name. -/
def failedChecks (p : Program) : List String :=
  check "exclusive" (decide p.Exclusive) ++ (check "heldNames" (decide p.HeldNames) ++
  (check "viewsRead" (decide p.ViewsRead) ++ (check "viewsContained" (decide p.ViewsContained) ++
  (check "oneShot" (decide p.OneShot) ++ (check "locks" (decide p.Locks) ++
  (check "limits" p.unlimited ++ (check "projections" (decide p.Projections) ++
  (check "capLimits" (decide p.CapLimited) ++ (check "viewsWrite" (decide p.ViewsWrite) ++
  (check "demands" (decide p.Demands) ++ (check "parDemands" (decide p.ParDemands) ++
  (check "formsKnown" (decide p.FormsKnown) ++ (check "scopes" (decide p.ScopesKept) ++
  (check "lazyLocks" (decide p.LazyLocks) ++
  (check "anonymous" (decide p.decls.AnonymousRecords) ++
  (check "arrays" (decide p.decls.Arrays) ++ (check "arrayLiterals" (decide p.ArrayLiterals) ++
  (check "withPaired" (decide p.WithPaired) ++ (check "kinds" (decide p.kinds.Checked) ++
  check "valueParams" (decide p.ValueParams))))))))))))))))))))

private theorem pass {name : String} {P : Prop} [Decidable P] {rest : List String}
    (h : check name (decide P) ++ rest = []) : P ∧ rest = [] :=
  let h := List.append_eq_nil_iff.1 h
  ⟨of_decide_eq_true (check_nil.1 h.1), h.2⟩

/-- A well-typed program that fails none of the checks is accepted, so every run of it keeps the
promises of `soundness`. -/
theorem WellTyped.accepted {p : Program} (ht : p.WellTyped) (h : p.failedChecks = []) :
    p.Accepted := by
  unfold failedChecks at h
  obtain ⟨h₁, h⟩ := pass h
  obtain ⟨h₂, h⟩ := pass h
  obtain ⟨h₃, h⟩ := pass h
  obtain ⟨h₄, h⟩ := pass h
  obtain ⟨h₅, h⟩ := pass h
  obtain ⟨h₆, h⟩ := pass h
  obtain ⟨h₇, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h₈, h⟩ := pass h
  obtain ⟨h₉, h⟩ := pass h
  obtain ⟨h₁₀, h⟩ := pass h
  obtain ⟨h₁₁, h⟩ := pass h
  obtain ⟨h₁₂, h⟩ := pass h
  obtain ⟨h₁₃, h⟩ := pass h
  obtain ⟨h₁₄, h⟩ := pass h
  obtain ⟨h₁₅, h⟩ := pass h
  obtain ⟨h₁₆, h⟩ := pass h
  obtain ⟨h₁₇, h⟩ := pass h
  obtain ⟨h₁₈, h⟩ := pass h
  obtain ⟨h₁₉, h⟩ := pass h
  obtain ⟨h₂₀, h⟩ := pass h
  have h₂₁ := of_decide_eq_true (check_nil.1 h)
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := limits_of_unlimited (check_nil.1 h₇)
  exact ⟨ht, h₁, h₂, h₃, h₄, h₅, h₆, l₁, l₂, l₃, l₄, h₈, l₅, l₆, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅,
    h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁⟩

/-- The functions that the calculus writes generic in the type of their result, for `par.fold` and
`Iter.fold`. -/
def genericFolds : List Name := [foldTreeName, Iter.fnName "fold"]

/-- `p` with the bodies of those functions left out. -/
def withoutFolds (p : Program) : Program :=
  let written (d : FnDecl) : FnDecl :=
    if d.name ∈ genericFolds then { d with body := .loop .unit } else d
  { p with decls := { p.decls with functions := p.decls.functions.map written } }

/-- The checks that `p` fails but for the two known disagreements: the checks of views when only the
functions of `genericFolds` fail them, and `formsKnown`. -/
def disagreements (p : Program) : List String :=
  match p.failedChecks with
  | [] => []
  | failed =>
    let rest := p.withoutFolds.failedChecks
    failed.filter fun c => c != "formsKnown" && (rest.contains c || !c.startsWith "views")

end Program

end Stilt
