/-!
# A body that no error reaches

`run` runs a program that has errors, and replaces by a panic each body that has one or meets
the error type (program.bodies-with-errors, program.meeting-the-error-type). The other bodies run
as they are, so they must mean what they would in the program with its errors mended. This file
proves that a type checker which marks the bodies that meet the error type has this property:
a body that checks and isn't marked checks with the same type however the errors elsewhere are
mended (`mended_same`), and nothing it computes has the error type.

The error type fits every type, so that one error gives no second one. That is why the mark is
needed: a body that calls a function with an unknown return type checks, and the mended
program can reject it (`unmarked_breaks`).

The language has named types, pairs and records, functions of one parameter, constants, fields
and `let`. A record is built from one value of its fields' types together, a pair of them. What
makes a declaration's type have an error is outside the model: a signature holds the error type,
or it doesn't.
-/

namespace Stilt.Names.Meets

inductive Ty where
  | base (n : String)
  | pair (a b : Ty)
  | record (R : String)
  /-- The error type (errors.error-type). -/
  | error
  deriving DecidableEq, Repr

/-- Whether a type holds the error type. -/
def Ty.holds : Ty → Bool
  | .error => true
  | .pair a b => a.holds || b.holds
  | .base _ | .record _ => false

/-- Whether a value of the first type may stand where the second is expected. The error type
fits any, and any fits it. -/
def Ty.fits : Ty → Ty → Bool
  | .error, _ | _, .error => true
  | .pair a b, .pair c d => a.fits c && b.fits d
  | .base m, .base n => m == n
  | .record R, .record S => R == S
  | _, _ => false

inductive Expr where
  | var (x : String)
  | int
  | pair (a b : Expr)
  | call (f : String) (arg : Expr)
  | const (c : String)
  | field (e : Expr) (f : String)
  | build (R : String) (fields : Expr)
  | bind (x : String) (value body : Expr)
  deriving DecidableEq, Repr

/-- What the signatures of a program say: functions, constants, each field of a record, and all
of its fields together. -/
structure Decls where
  fns : String → Option (Ty × Ty)
  consts : String → Option Ty
  fields : String → String → Option Ty
  whole : String → Option Ty

abbrev Env := String → Option Ty

def Env.bind (env : Env) (x : String) (t : Ty) : Env := fun y => if y = x then some t else env y

/-- The type of an expression, or none when it has an error of its own: a name of nothing, an
argument that doesn't fit, a field that isn't there. -/
def check (D : Decls) (env : Env) : Expr → Option Ty
  | .var x => env x
  | .int => some (.base "i64")
  | .pair a b => (check D env a).bind fun t => (check D env b).map (.pair t)
  | .call f a => (D.fns f).bind fun s => (check D env a).bind fun t =>
      if t.fits s.1 then some s.2 else none
  | .const c => D.consts c
  | .field e f => (check D env e).bind fun
      | .record R => D.fields R f
      | .error => some .error
      | _ => none
  | .build R e => (D.whole R).bind fun s => (check D env e).bind fun t =>
      if t.fits s then some (.record R) else none
  | .bind x a b => (check D env a).bind fun t => check D (env.bind x t) b

/-- Whether an expression uses a declaration whose signature holds the error type: it calls a
function whose parameter or return type holds it, reads a constant or a field whose type does, or
builds a record one of whose fields does (program.meeting-the-error-type). -/
def meets (D : Decls) (env : Env) : Expr → Bool
  | .var _ | .int => false
  | .pair a b => meets D env a || meets D env b
  | .call f a => meets D env a || (D.fns f).any fun s => s.1.holds || s.2.holds
  | .const c => (D.consts c).any Ty.holds
  | .field e f => meets D env e || match check D env e with
      | some (.record R) => (D.fields R f).any Ty.holds
      | _ => false
  | .build R e => meets D env e || (D.whole R).any Ty.holds
  | .bind x a b => meets D env a || match check D env a with
      | some t => meets D (env.bind x t) b
      | none => false

/-- `D'` is a mending of `D`: it changes only the signatures that hold the error type, and may
add others. -/
structure Mends (D D' : Decls) : Prop where
  fns : ∀ f s, D.fns f = some s → s.1.holds = false → s.2.holds = false → D'.fns f = some s
  consts : ∀ c t, D.consts c = some t → t.holds = false → D'.consts c = some t
  fields : ∀ R f t, D.fields R f = some t → t.holds = false → D'.fields R f = some t
  whole : ∀ R t, D.whole R = some t → t.holds = false → D'.whole R = some t

/-- The parameters and locals in scope hold no error type. -/
def Env.Clean (env : Env) : Prop := ∀ x t, env x = some t → t.holds = false

theorem Env.Clean.bind {env : Env} (h : env.Clean) {t : Ty} (ht : t.holds = false) (x : String) :
    (env.bind x t).Clean := by
  intro y u hy
  unfold Env.bind at hy
  split at hy
  · cases hy; exact ht
  · exact h y u hy

/-- A body that checks and meets no error type has the same type in every mending of the
program, and that type holds no error: what `run` leaves to run is what the mended program would
run (program.meeting-the-error-type). So an error in a declaration takes from the program only
the bodies that use what it leaves unknown (program.errors-outside-bodies).

Missing from program.meeting-the-error-type: which names stand for nothing because of an error
elsewhere, impls, traits, rows and patterns.

Missing from program.errors-outside-bodies: headers, `use` declarations, and a method that an
impl lacks. -/
theorem mended_same {D D' : Decls} (m : Mends D D') {e : Expr} :
    ∀ {env : Env} {t : Ty}, env.Clean → check D env e = some t → meets D env e = false →
      check D' env e = some t ∧ t.holds = false := by
  induction e with
  | var x => exact fun hc h _ => ⟨h, hc x _ h⟩
  | int =>
      intro env t _ h _
      simp only [check, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | pair a b iha ihb =>
      intro env t hc h hm
      simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨u, ha, v, hb, rfl⟩ := h
      simp only [meets, Bool.or_eq_false_iff] at hm
      obtain ⟨ha', hu⟩ := iha hc ha hm.1
      obtain ⟨hb', hv⟩ := ihb hc hb hm.2
      exact ⟨by simp [check, ha', hb'], by simp [Ty.holds, hu, hv]⟩
  | call f a iha =>
      intro env t hc h hm
      simp only [check, Option.bind_eq_some_iff] at h
      obtain ⟨s, hf, u, ha, h⟩ := h
      simp only [meets, hf, Option.any_some, Bool.or_eq_false_iff] at hm
      obtain ⟨ha', _⟩ := iha hc ha hm.1
      split at h
      · next hfit =>
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨by simp [check, m.fns f s hf hm.2.1 hm.2.2, ha', hfit], hm.2.2⟩
      · cases h
  | const c =>
      intro env t _ h hm
      simp only [check] at h
      simp only [meets, h, Option.any_some] at hm
      exact ⟨m.consts c t h hm, hm⟩
  | field e f ih =>
      intro env t hc h hm
      simp only [check, Option.bind_eq_some_iff] at h
      obtain ⟨u, he, h⟩ := h
      simp only [meets, he, Bool.or_eq_false_iff] at hm
      obtain ⟨he', hu⟩ := ih hc he hm.1
      cases u with
      | record R =>
          simp only at h
          have hm2 := hm.2
          simp only [h, Option.any_some] at hm2
          exact ⟨by simp [check, he', m.fields R f t h hm2], hm2⟩
      | error => cases hu
      | base n => cases h
      | pair a b => cases h
  | build R e ih =>
      intro env t hc h hm
      simp only [check, Option.bind_eq_some_iff] at h
      obtain ⟨s, hs, u, he, h⟩ := h
      simp only [meets, hs, Option.any_some, Bool.or_eq_false_iff] at hm
      obtain ⟨he', _⟩ := ih hc he hm.1
      split at h
      · next hfit =>
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨by simp [check, m.whole R s hs hm.2, he', hfit], rfl⟩
      · cases h
  | bind x a b iha ihb =>
      intro env t hc h hm
      simp only [check, Option.bind_eq_some_iff] at h
      obtain ⟨u, ha, h⟩ := h
      simp only [meets, ha, Bool.or_eq_false_iff] at hm
      obtain ⟨ha', hu⟩ := iha hc ha hm.1
      obtain ⟨hb', ht⟩ := ihb (hc.bind hu x) h hm.2
      exact ⟨by simp [check, ha', hb'], ht⟩

/-- `total` has an unknown return type, and `print_i64` takes an integer. -/
def broken : Decls where
  fns f := if f = "total" then some (.base "i64", .error)
    else if f = "print_i64" then some (.base "i64", .base "unit") else none
  consts _ := none
  fields _ _ := none
  whole _ := none

/-- The same with `total` mended to return a string. -/
def repaired : Decls :=
  { broken with
    fns := fun f => if f = "total" then some (.base "i64", .base "str") else broken.fns f }

theorem repaired_mends : Mends broken repaired where
  fns f s h _ h2 := by
    by_cases hf : f = "total"
    · subst hf
      simp only [broken, ite_true, Option.some.injEq] at h
      subst h
      cases h2
    · simp only [repaired, hf, ite_false]; exact h
  consts _ _ h _ := by cases h
  fields _ _ _ h _ := by cases h
  whole _ _ h _ := by cases h

/-- `print_i64(total(1))` checks in the broken program, since the error type fits, and not in the
mended one. It is marked, so `run` doesn't run it. -/
theorem unmarked_breaks :
    let e : Expr := .call "print_i64" (.call "total" .int)
    check broken (fun _ => none) e = some (.base "unit") ∧
      check repaired (fun _ => none) e = none ∧ meets broken (fun _ => none) e = true := by
  decide

/-- A body that calls only `print_i64` isn't marked, whatever is wrong with `total`. -/
example : meets broken (fun _ => none) (.call "print_i64" .int) = false := by decide

/-- After `type Point = { x: i64, y: Nope }`, the paragraph's example: a function that reads the
`x` of a `Point` isn't marked, and one that reads its `y` or builds one is
(program.errors-outside-bodies). -/
example :
    let D : Decls := {
      fns := fun _ => none
      consts := fun _ => none
      fields := fun R f => if R = "Point" then
        if f = "x" then some (.base "i64") else if f = "y" then some .error else none else none
      whole := fun R => if R = "Point" then some (.pair (.base "i64") .error) else none }
    let env : Env := fun x => if x = "p" then some (.record "Point") else none
    meets D env (.field (.var "p") "x") = false ∧ meets D env (.field (.var "p") "y") = true ∧
      meets D env (.build "Point" (.pair .int .int)) = true ∧
      check D env (.build "Point" (.pair .int .int)) = some (.record "Point") := by decide

end Stilt.Names.Meets
