import Stilt.Declarations.Constants

/-!
# Constants computed while the program is checked

The value of a constant expression, computed from those of the constants that it names
(declarations.constant-arithmetic): `Expr.constRun` gives it, a panic included.
`Expr.withoutValue?` finds the operation that is E0355, one whose operands have values and which has
none at them (`Expr.IsConstant.hasNoValue`), and what is left once there is none panics only where
declarations.constant-evaluation says that it may (`Expr.IsConstant.panics_only`). Each constant of a
program is computed once, from those declared before it, and `Decls.constRun` is what it computes to.
`Declarations.ConstantValues` proves that a read of the constant runs to it.
-/

namespace Stilt

/-- The fields of a record of type `R`, written in any order, in the order that they are declared. -/
def Decls.recordOf (D : Decls) (R : Name) (written : List (Name × Value)) : Except Fault Value :=
  match D.record? R with
  | some r =>
    match r.fields.mapM (fun (f, _) => (written.lookup f).map (f, ·)) with
    | some fields => .ok (.record R fields)
    | none => .error .stuck
  | none => .error .stuck

mutual

/-- What a constant expression computes to, its value or a panic, from those of the constants it
names, which `env` gives (declarations.constant-arithmetic). -/
def Expr.constRun (D : Decls) (env : Name → Except Fault Value) : Expr → Except Fault Value
  | .int n => .ok (.int n)
  | .bool b => .ok (.bool b)
  | .unit => .ok .unit
  | .var x => env x
  | .op o es => exprsConstRun D env es >>= o.apply
  | .list _ es => .list <$> exprsConstRun D env es
  | .variant T _ C es => .variant T C <$> exprsConstRun D env es
  | .record R _ fields => fieldsConstRun D env fields >>= D.recordOf R
  | _ => .error .stuck

def exprsConstRun (D : Decls) (env : Name → Except Fault Value) : List Expr → Except Fault (List Value)
  | [] => .ok []
  | e :: es => do
    let v ← e.constRun D env
    let vs ← exprsConstRun D env es
    pure (v :: vs)

def fieldsConstRun (D : Decls) (env : Name → Except Fault Value) :
    List (Name × Expr) → Except Fault (List (Name × Value))
  | [] => .ok []
  | (f, e) :: fields => do
    let v ← e.constRun D env
    let vs ← fieldsConstRun D env fields
    pure ((f, v) :: vs)

end

/-! ## Operations that have no value -/

/-- Whether a computation panics. -/
def panics {α : Type} : Except Fault α → Bool
  | .error (.panic _) => true
  | _ => false

mutual

/-- The part of a constant expression that is E0355, *constant that has no value*: the first in
evaluation order that would panic, of its integer operators, and of what is in an operand of one of
them, a unary `-` or the name of a constant (declarations.constant-arithmetic). `operand` tells
whether the expression is in such an operand. A unary `-` that is in none is no error, whatever it
gives (declarations.constant-evaluation). -/
def Expr.withoutValue? (D : Decls) (env : Name → Except Fault Value) (operand : Bool) : Expr → Option Expr
  | .var x => if operand && panics (env x) then some (.var x) else none
  | .op o es =>
    if o.isIntegerOperator then
      (exprsWithoutValue? D env true es).or
        (if panics (Expr.constRun D env (.op o es)) then some (.op o es) else none)
    else
      (exprsWithoutValue? D env operand es).or
        (if operand && panics (Expr.constRun D env (.op o es)) then some (.op o es) else none)
  | .list _ es | .variant _ _ _ es => exprsWithoutValue? D env operand es
  | .record _ _ fields => fieldsWithoutValue? D env operand fields
  | _ => none

def exprsWithoutValue? (D : Decls) (env : Name → Except Fault Value) (operand : Bool) :
    List Expr → Option Expr
  | [] => none
  | e :: es => (e.withoutValue? D env operand).or (exprsWithoutValue? D env operand es)

def fieldsWithoutValue? (D : Decls) (env : Name → Except Fault Value) (operand : Bool) :
    List (Name × Expr) → Option Expr
  | [] => none
  | (_, e) :: fields => (e.withoutValue? D env operand).or (fieldsWithoutValue? D env operand fields)

end

section

variable {D : Decls} {env : Name → Except Fault Value}

/-- A computation whose panics are all of a kind that `P` holds of. -/
private def Only {α : Type} (P : PanicKind → Prop) (x : Except Fault α) : Prop :=
  ∀ k, x = .error (.panic k) → P k

private theorem Only.bind {α β : Type} {P : PanicKind → Prop} {x : Except Fault α}
    {f : α → Except Fault β} (hx : Only P x) (hf : ∀ a, x = .ok a → Only P (f a)) : Only P (x >>= f) := by
  cases x with
  | ok a => exact hf a rfl
  | error e => intro k hk; exact hx k (by cases hk; rfl)

private theorem Only.map {α β : Type} {P : PanicKind → Prop} {x : Except Fault α} (f : α → β)
    (hx : Only P x) : Only P (f <$> x) := by
  cases x with
  | ok a => intro k hk; cases hk
  | error e => intro k hk; exact hx k (by cases hk; rfl)

private theorem Only.of_not {α : Type} {P : PanicKind → Prop} {x : Except Fault α} (h : panics x = false) :
    Only P x := fun k hk => by subst hk; cases h

private theorem Only.recordOf {P : PanicKind → Prop} (R : Name) (fs : List (Name × Value)) :
    Only P (D.recordOf R fs) := by
  intro k hk
  unfold Decls.recordOf at hk
  split at hk
  · split at hk <;> cases hk
  · cases hk

private theorem compute_neg {k : IntTy} {ss : List Scalar} {p : PanicKind}
    (h : (Op.neg k).compute ss = .error (.panic p)) : p = .overflow := by
  match ss with
  | [.int a] =>
    simp only [Op.compute, IntTy.check] at h
    split at h
    · cases h
    · cases h; rfl
  | [] | [.float _] | [.bool _] | [.str _] => cases h
  | a :: b :: ss => cases a <;> cases b <;> cases ss <;> cases h

/-- An operation of a constant expression that is no integer operator has a value at any operands,
but for a unary `-` on an integer, which overflows where it has none. -/
private theorem Only.apply {P : PanicKind → Prop} {o : Op} {es : List Expr} (hc : Expr.IsConstant (.op o es))
    (ho : o.isIntegerOperator = false) (hneg : P .overflow) (vs : List Value) :
    Only P (o.apply vs) := by
  intro p hp
  cases hc with
  | operator h => rw [h] at ho; cases ho
  | tuple => cases hp
  | neg =>
    simp only [Op.apply, Op.applyScalars] at hp
    split at hp
    · rename_i ss _
      cases hs : (Op.neg _).compute ss with
      | ok => rw [hs] at hp; cases hp
      | error e => rw [hs] at hp; cases hp; exact compute_neg hs ▸ hneg
    · cases hp
  | str | float | fneg =>
    simp only [Op.apply, Op.applyScalars] at hp
    split at hp
    · rename_i ss _
      rcases ss with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | _⟩⟩ <;> cases hp
    · cases hp

private theorem of_or_none {α : Type} {a b : Option α} (h : a.or b = none) : a = none ∧ b = none := by
  cases a with
  | none => exact ⟨rfl, h⟩
  | some => cases h

mutual

/-- What is left to panic once no part is E0355: nothing in an operand, and elsewhere what `P` holds
of, which is the kind of a unary `-`, and the kinds of the constants named. -/
private theorem Expr.IsConstant.only {P : PanicKind → Prop} {operand : Bool} (hneg : operand = false → P .overflow)
    (henv : operand = false → ∀ x, Only P (env x)) : ∀ {e : Expr}, e.IsConstant →
    e.withoutValue? D env operand = none → Only P (e.constRun D env)
  | .int _, _, _ | .bool _, _, _ | .unit, _, _ => fun _ h => by cases h
  | .var x, _, h => by
    cases operand with
    | false => exact henv rfl x
    | true =>
      refine Only.of_not ?_
      cases hp : panics (env x) with
      | false => exact hp
      | true => simp [Expr.withoutValue?, hp] at h
  | .op o es, hc, h => by
    have hes : ExprsConstant es := by cases hc <;> first | assumption | exact .nil | exact .cons ‹_› .nil
    unfold Expr.withoutValue? at h
    split at h
    · refine Only.of_not ?_
      have := (of_or_none h).2
      cases hp : panics (Expr.constRun D env (.op o es)) with
      | false => rfl
      | true => simp [hp] at this
    · rename_i ho
      obtain ⟨h₁, h₂⟩ := of_or_none h
      cases operand with
      | true =>
        refine Only.of_not ?_
        cases hp : panics (Expr.constRun D env (.op o es)) with
        | false => rfl
        | true => simp [hp] at h₂
      | false =>
        unfold Expr.constRun
        exact (hes.only hneg henv h₁).bind fun vs _ => Only.apply hc (by simpa using ho) (hneg rfl) vs
  | .list _ es, hc, h => by
    have hes : ExprsConstant es := by cases hc; assumption
    exact (hes.only hneg henv h).map _
  | .variant _ _ _ es, hc, h => by
    have hes : ExprsConstant es := by cases hc; assumption
    exact (hes.only hneg henv h).map _
  | .record R _ fields, hc, h => by
    have hes : FieldsConstant fields := by cases hc; assumption
    unfold Expr.constRun
    exact (hes.only hneg henv h).bind fun fs _ => Only.recordOf R fs

private theorem ExprsConstant.only {P : PanicKind → Prop} {operand : Bool} (hneg : operand = false → P .overflow)
    (henv : operand = false → ∀ x, Only P (env x)) : ∀ {es : List Expr}, ExprsConstant es →
    exprsWithoutValue? D env operand es = none → Only P (exprsConstRun D env es)
  | [], _, _ => fun _ h => by cases h
  | e :: es, hc, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    obtain ⟨h₁, h₂⟩ := of_or_none h
    exact (he.only hneg henv h₁).bind fun _ _ => (hes.only hneg henv h₂).bind fun _ _ _ hk => by cases hk

private theorem FieldsConstant.only {P : PanicKind → Prop} {operand : Bool} (hneg : operand = false → P .overflow)
    (henv : operand = false → ∀ x, Only P (env x)) : ∀ {fields : List (Name × Expr)},
    FieldsConstant fields → fieldsWithoutValue? D env operand fields = none →
    Only P (fieldsConstRun D env fields)
  | [], _, _ => fun _ h => by cases h
  | (_, e) :: es, hc, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ FieldsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    obtain ⟨h₁, h₂⟩ := of_or_none h
    exact (he.only hneg henv h₁).bind fun _ _ => (hes.only hneg henv h₂).bind fun _ _ _ hk => by cases hk

end

/-- A constant expression with no E0355 can panic only by the overflow of a unary `-` that is in no
operand of an integer operator, its own or that of a constant it names
(declarations.constant-evaluation). -/
theorem Expr.IsConstant.panics_only {e : Expr} (hc : e.IsConstant)
    (henv : ∀ x k, env x = .error (.panic k) → k = .overflow) (h : e.withoutValue? D env false = none)
    {k : PanicKind} (hk : e.constRun D env = .error (.panic k)) : k = .overflow :=
  hc.only (P := (· = .overflow)) (fun _ => rfl) (fun _ => henv) h k hk

/-- An operand with no E0355 doesn't panic. -/
theorem ExprsConstant.no_panic {es : List Expr} (hc : ExprsConstant es)
    (h : exprsWithoutValue? D env true es = none) : panics (exprsConstRun D env es) = false := by
  have := hc.only (P := fun _ => False) (operand := true) (fun h => by cases h) (fun h => by cases h) h
  cases hr : exprsConstRun D env es with
  | ok => rfl
  | error e =>
    cases e with
    | panic k => exact (this k hr).elim
    | stuck => rfl

private theorem of_or_some {α : Type} {a b : Option α} {x : α} (h : a.or b = some x) :
    a = some x ∨ (a = none ∧ b = some x) := by
  cases a with
  | none => exact .inr ⟨rfl, h⟩
  | some => exact .inl h

/-- An operation of a constant's value whose operands have values, and which panics on them, or the
name of a constant whose own value panics. -/
inductive HasNoValue (D : Decls) (env : Name → Except Fault Value) : Expr → Prop
  | name {x : Name} {k : PanicKind} : env x = .error (.panic k) → HasNoValue D env (.var x)
  | operation {o : Op} {es : List Expr} {vs : List Value} {k : PanicKind} :
      exprsConstRun D env es = .ok vs → o.apply vs = .error (.panic k) → HasNoValue D env (.op o es)

private theorem panics_elim {α : Type} {x : Except Fault α} (h : panics x = true) : ∃ k, x = .error (.panic k) := by
  unfold panics at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- An operation panics by itself when none of its operands does. -/
private theorem HasNoValue.of_panics {o : Op} {es : List Expr} (h : panics (Expr.constRun D env (.op o es)) = true)
    (hes : panics (exprsConstRun D env es) = false) : HasNoValue D env (.op o es) := by
  obtain ⟨k, hk⟩ := panics_elim h
  unfold Expr.constRun at hk
  cases hr : exprsConstRun D env es with
  | ok vs => rw [hr] at hk; exact .operation hr hk
  | error e =>
    rw [hr] at hk hes
    cases hk
    cases hes

mutual

/-- **E0355 is at the operation that panics** (declarations.constant-arithmetic): the operands of
the operation that the check finds have values, and it has none at them. -/
theorem Expr.IsConstant.hasNoValue {operand : Bool} {o : Expr} : ∀ {e : Expr}, e.IsConstant →
    e.withoutValue? D env operand = some o → HasNoValue D env o
  | .int _, _, h | .bool _, _, h | .unit, _, h => by cases h
  | .var x, _, h => by
    unfold Expr.withoutValue? at h
    split at h
    · rename_i hp
      cases h
      obtain ⟨k, hk⟩ := panics_elim (Bool.and_eq_true .. ▸ hp).2
      exact .name hk
    · cases h
  | .op o' es, hc, h => by
    have hes : ExprsConstant es := by cases hc <;> first | assumption | exact .nil | exact .cons ‹_› .nil
    unfold Expr.withoutValue? at h
    split at h
    · rcases of_or_some h with h | ⟨h₁, h⟩
      · exact hes.hasNoValue h
      · split at h
        · cases h
          exact .of_panics ‹_› (hes.no_panic h₁)
        · cases h
    · rcases of_or_some h with h | ⟨h₁, h⟩
      · exact hes.hasNoValue h
      · split at h
        · rename_i hp
          cases h
          rw [Bool.and_eq_true] at hp
          exact .of_panics hp.2 (hes.no_panic (hp.1 ▸ h₁))
        · cases h
  | .list _ es, hc, h | .variant _ _ _ es, hc, h => by
    have hes : ExprsConstant es := by cases hc; assumption
    exact hes.hasNoValue h
  | .record R _ fields, hc, h => by
    have hes : FieldsConstant fields := by cases hc; assumption
    exact hes.hasNoValue h

theorem ExprsConstant.hasNoValue {operand : Bool} {o : Expr} : ∀ {es : List Expr}, ExprsConstant es →
    exprsWithoutValue? D env operand es = some o → HasNoValue D env o
  | [], _, h => by cases h
  | e :: es, hc, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ ExprsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    rcases of_or_some h with h | ⟨-, h⟩
    · exact he.hasNoValue h
    · exact hes.hasNoValue h

theorem FieldsConstant.hasNoValue {operand : Bool} {o : Expr} : ∀ {fields : List (Name × Expr)},
    FieldsConstant fields → fieldsWithoutValue? D env operand fields = some o → HasNoValue D env o
  | [], _, h => by cases h
  | (_, e) :: es, hc, h => by
    have ⟨he, hes⟩ : e.IsConstant ∧ FieldsConstant es := by cases hc; exact ⟨‹_›, ‹_›⟩
    rcases of_or_some h with h | ⟨-, h⟩
    · exact he.hasNoValue h
    · exact hes.hasNoValue h

end

end

/-! ## The constants of a program -/

/-- What the constant `C` computes to, among constants listed the latest first, each naming only
those after it. One that has an error of its own has no value, which makes no second error where
another names it (declarations.constant-arithmetic). -/
def constRunIn (D : Decls) : List ConstDecl → Name → Except Fault Value
  | [], _ => .error .stuck
  | c :: cs, C =>
    if c.name = C then
      if (c.value.withoutValue? D (constRunIn D cs) false).isSome then .error .stuck
      else c.value.constRun D (constRunIn D cs)
    else constRunIn D cs C

/-- What the constant `C` of a program computes to: its value, or the panic of its first use
(declarations.constant-evaluation). -/
def Decls.constRun (D : Decls) (C : Name) : Except Fault Value := constRunIn D D.consts.reverse C

/-- The E0355 errors of constants listed the latest first, each with the constant whose value it is in:
one at most for each constant (declarations.constant-arithmetic). -/
def constsWithoutValue (D : Decls) : List ConstDecl → List (Name × Expr)
  | [] => []
  | c :: cs =>
    ((c.value.withoutValue? D (constRunIn D cs) false).map (c.name, ·)).toList ++ constsWithoutValue D cs

/-- No constant of the program is E0355, *constant that has no value*, whether or not the program
uses it (declarations.constant-arithmetic). -/
def Decls.ConstsHaveValues (D : Decls) : Prop := constsWithoutValue D D.consts.reverse = []

instance (D : Decls) : Decidable D.ConstsHaveValues :=
  decidable_of_iff ((constsWithoutValue D D.consts.reverse).isEmpty = true) List.isEmpty_iff

end Stilt
