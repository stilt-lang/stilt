import Stilt.Coverage.Written

/-!
# Where a pattern must match every value

The patterns of `let` and `var` without `else`, of `for` heads and of closure parameters are
irrefutable, or E0321 (patterns.irrefutable-positions). With `else`, the pattern decides what the
statement means (patterns.else-after-pattern): a refutable one makes a let-else, and an
irrefutable one the `Option` fallback, `let P = (e else x)`, whose pattern is read again, against
what the `Option` holds.

`readLet_matches` proves what the rule is for: a statement that isn't a let-else matches every
value that it can be given. `readLet_letElse` proves that a let-else's pattern is refutable, which
the typing of a let-else asks (`HasType.letElse`).
-/

namespace Stilt.Coverage

open Check (irrefutable allIrrefutable fieldsIrrefutable irrefutable_of)

variable {D : Decls}

mutual

/-- What the decision says is irrefutable is. -/
theorem irrefutable_sound : ∀ {p : Pattern}, irrefutable D p = true → p.Irrefutable D
  | .wild, _ => .wild
  | .bind _, _ => .bind
  | .unit, _ => .unit
  | .tuple _, h => .tuple (allIrrefutable_sound h)
  | .record _ _, h => .record (fieldsIrrefutable_sound h)
  | .variant T C ps, h => by
    simp only [irrefutable, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨t, hT, hl⟩, h⟩ := h
    exact .variant hT hl (allIrrefutable_sound h)
  | .list ps r, h => by
    simp only [irrefutable, Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne] at h
    obtain ⟨rfl, h⟩ := h
    exact .rest h
  | .or p q, h => by
    simp only [irrefutable, Bool.or_eq_true] at h
    exact h.elim (fun h => .orLeft (irrefutable_sound h)) fun h => .orRight (irrefutable_sound h)
  | .int _, h | .bool _, h | .str _, h | .const .., h => by simp [irrefutable] at h
termination_by p => sizeOf p

theorem allIrrefutable_sound : ∀ {ps : List Pattern}, allIrrefutable D ps = true → ∀ p ∈ ps, p.Irrefutable D
  | [], _ => fun _ hp => nomatch hp
  | q :: ps, h => by
    simp only [allIrrefutable, Bool.and_eq_true] at h
    have h₁ := irrefutable_sound h.1
    have h₂ := allIrrefutable_sound h.2
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h₁
    · exact h₂ p hp
termination_by ps => sizeOf ps

theorem fieldsIrrefutable_sound : ∀ {fs : List (Name × Pattern)}, fieldsIrrefutable D fs = true →
    ∀ f ∈ fs, f.2.Irrefutable D
  | [], _ => fun _ hf => nomatch hf
  | (n, q) :: fs, h => by
    simp only [fieldsIrrefutable, Bool.and_eq_true] at h
    have h₁ := irrefutable_sound h.1
    have h₂ := fieldsIrrefutable_sound h.2
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h₁
    · exact h₂ f hf
termination_by fs => sizeOf fs

end

/-- Why a pattern can't stand where it is. -/
inductive Misplaced where
  | unread (why : Unread)
  /-- E0321, *refutable pattern*. -/
  | refutable
  /-- E0311: an `else` after an irrefutable pattern asks an `Option` of what is before it
  (expressions.option-fallback). -/
  | notOption
  deriving DecidableEq, Repr

/-- The pattern of a `for` head or a closure's parameter, whose type is `none` where nothing gives
it, or of a `let` or `var` without `else` (patterns.irrefutable-positions). -/
def readHead (D : Decls) (N : Name → Option InScope) (τ : Option Ty) (w : WPat) : Except Misplaced Pattern :=
  match w.read D N τ with
  | .ok p => if irrefutable D p then .ok p else .error .refutable
  | .error u => .error (.unread u)

/-- What a `let` or a `var` statement means. -/
inductive LetForm where
  /-- `let P = e`. -/
  | binds (p : Pattern)
  /-- `let P = e else x`, with `x` for the values that `P` doesn't match. -/
  | letElse (p : Pattern)
  /-- `let P = (e else x)`, with `x` for `None`. -/
  | fallback (p : Pattern)

/-- What the prelude's `Option` holds. -/
def optionItem : Ty → Option Ty
  | .variant T [υ] => if T = optionName then some υ else none
  | _ => none

/-- The names in scope, where a name that nothing declares is unsettled. -/
def settle (N : Name → Option InScope) (V : Name) : Option InScope := some ((N V).getD .unsettled)

/-- What `let P = e` and `let P = e else x` mean, for an `e` of type `σ` and an annotation, if there
is one (patterns.else-after-pattern). The names of `P` before an `else` are read against the
annotation or, without one, against `σ`. A name that is then neither a variant of the type nor in
scope doesn't make `P` refutable: it may be a variant of what the `Option` holds, as `Meters` is in
`let Meters(m) = found else units.Meters(0.0)`. When `P` is irrefutable, it is read again against
the type of `e else x`, where it must be irrefutable and each name must be one. -/
def readLet (D : Decls) (N : Name → Option InScope) (annotation : Option Ty) (σ : Ty) (hasElse : Bool) (w : WPat) :
    Except Misplaced LetForm :=
  if hasElse then
    match w.read D (settle N) (some (annotation.getD σ)) with
    | .error u => .error (.unread u)
    | .ok p =>
      if irrefutable D p then
        match optionItem σ with
        | some υ => (readHead D N (some (annotation.getD υ)) w).map .fallback
        | none => .error .notOption
      else match w.read D N (some (annotation.getD σ)) with
        | .ok p => .ok (.letElse p)
        | .error u => .error (.unread u)
  else (readHead D N (some (annotation.getD σ)) w).map .binds

theorem settle_mono {N : Name → Option InScope} (V : Name) (i : InScope) (h : N V = some i) :
    settle N V = some i := by rw [settle, h]; rfl

/-- **E0321** (patterns.irrefutable-positions): a pattern whose names are read is refused in such a
position exactly when it is refutable, by its form alone. -/
theorem readHead_refutable {N : Name → Option InScope} {τ : Option Ty} {w : WPat} :
    readHead D N τ w = .error .refutable ↔ ∃ p, w.read D N τ = .ok p ∧ ¬ p.Irrefutable D := by
  unfold readHead
  split
  · rename_i p hp
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_exists, not_and, Classical.not_not]
      intro q hq
      rw [hp] at hq; cases hq
      exact irrefutable_sound h
    · rename_i h
      simp only [true_iff]
      exact ⟨p, hp, fun hi => h (irrefutable_of D hi)⟩
  · rename_i u hu
    simp [hu]

/-- **A pattern in such a position matches every value** of its type
(patterns.irrefutable-positions). -/
theorem readHead_matches (hD : D.WellFormed) {N : Name → Option InScope} {τ : Option Ty} {w : WPat} {p : Pattern}
    (h : readHead D N τ w = .ok p) {υ : Ty} {σs : List Ty} (hf : PatFits D p υ σs) {η : REnv} {v : Value}
    (hv : Value.Typed D v (υ.close η)) : (p.matchOn v).isSome = true := by
  unfold readHead at h
  split at h
  · split at h <;> cases h
    exact irrefutable_matches hD hf (irrefutable_sound ‹_›) hv
  · cases h

/-- **A statement that isn't a let-else matches every value** (patterns.else-after-pattern): `let P = e`
matches each value of `P`'s type, and so does the fallback `let P = (e else x)`, whose value
is what the `Option` holds or `x`. -/
theorem readLet_matches (hD : D.WellFormed) {N : Name → Option InScope} {annotation : Option Ty} {σ : Ty}
    {hasElse : Bool} {w : WPat} {p : Pattern}
    (h : readLet D N annotation σ hasElse w = .ok (.binds p) ∨
      readLet D N annotation σ hasElse w = .ok (.fallback p))
    {υ : Ty} {σs : List Ty} (hf : PatFits D p υ σs) {η : REnv} {v : Value} (hv : Value.Typed D v (υ.close η)) :
    (p.matchOn v).isSome = true := by
  have head : ∀ {τ : Option Ty} {f : Pattern → LetForm} {g : LetForm}, (readHead D N τ w).map f = .ok g →
      ∃ q, readHead D N τ w = .ok q ∧ f q = g := by
    intro τ f g h
    cases hq : readHead D N τ w with
    | error => rw [hq] at h; cases h
    | ok q => rw [hq] at h; cases h; exact ⟨q, rfl, rfl⟩
  unfold readLet at h
  rcases h with h | h <;> split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · obtain ⟨_, _, h⟩ := head h; cases h
        · cases h
      · split at h <;> cases h
  · obtain ⟨q, hq, h⟩ := head h; cases h; exact readHead_matches hD hq hf hv
  · split at h
    · cases h
    · split at h
      · split at h
        · obtain ⟨q, hq, h⟩ := head h; cases h; exact readHead_matches hD hq hf hv
        · cases h
      · split at h <;> cases h
  · obtain ⟨_, _, h⟩ := head h; cases h

/-- **A let-else is a statement whose pattern is refutable** (patterns.let-else and
patterns.else-after-pattern), read against the annotation or the type of `e`. -/
theorem readLet_letElse {N : Name → Option InScope} {annotation : Option Ty} {σ : Ty} {hasElse : Bool} {w : WPat}
    {p : Pattern} : readLet D N annotation σ hasElse w = .ok (.letElse p) ↔
      hasElse = true ∧ w.read D N (some (annotation.getD σ)) = .ok p ∧ ¬ p.Irrefutable D := by
  have none : ∀ {τ : Option Ty} {f : Pattern → LetForm}, (∀ q, f q ≠ .letElse p) →
      (readHead D N τ w).map f ≠ .ok (.letElse p) := by
    intro τ f hf h
    cases hq : readHead D N τ w with
    | error => rw [hq] at h; cases h
    | ok q => rw [hq] at h; exact hf q (Except.ok.inj h)
  unfold readLet
  split
  · rename_i he
    constructor
    · intro h
      split at h
      · cases h
      · rename_i q hr
        split at h
        · split at h
          · exact absurd h (none fun _ h => nomatch h)
          · cases h
        · rename_i hi
          split at h
          · rename_i p' hp
            cases h
            rw [read_mono settle_mono hp] at hr
            cases hr
            exact ⟨he, hp, fun h => hi (irrefutable_of D h)⟩
          · cases h
    · rintro ⟨-, hp, hn⟩
      have hi : irrefutable D p = false := Bool.eq_false_iff.2 fun h => hn (irrefutable_sound h)
      simp only [read_mono settle_mono hp, hi, hp]
      rfl
  · rename_i he
    constructor
    · intro h; exact absurd h (none fun _ h => nomatch h)
    · rintro ⟨h, -⟩; exact absurd h he

end Stilt.Coverage
