import Stilt.Names.Grants

/-!
# What a dependency's code can do to the world

A package's own code has what it names of other packages, and what the functions that its
caller gives it do is the caller's (packages.own-effects). A manifest grants or refuses that,
and `run` replaces each function whose own code has something ungranted by a panic, so that
"no command performs an effect that a manifest doesn't grant"
(packages.running-with-ungranted-effect). This file proves that sentence, for a small
language of functions that call one another.

A body is the calls it makes, in order, of a function named or of a function value that it
holds, a parameter or a captured one, and each call may pass named functions, closures and
the values it holds. A closure literal is a function of its package that captures values.
Natives of `std` do one thing to the world. A run gives what it did, in order, and whether
it was stopped: by the end of its fuel, or by the panic of a function with an error. The
language has no data, no branches and no traits: a call of a trait's method that names an
impl's is a call of a named function, and one through a bound is a call of a function value.
-/

namespace Stilt.Names.Effects

/-- What a call passes: a function named, with the values that it captures when it is a
closure, or a value that the body holds. -/
inductive Arg where
  | fn (f : Nat) (captured : List Nat)
  | held (i : Nat)
  deriving DecidableEq, Repr

/-- What a body calls: a function named, or a value that it holds. -/
inductive Call where
  | fn (f : Nat) (args : List Arg)
  | held (i : Nat) (args : List Arg)
  deriving DecidableEq, Repr

/-- A function: a native of `std`, with what it does to the world, or the code of a package,
`none` when it is code with an error, which panics when it is called
(program.bodies-with-errors). -/
inductive Fn where
  | native (does : Option Own)
  | code (package : String) (body : Option (List Call))
  deriving DecidableEq, Repr

/-- The functions of a program. -/
abbrev Program := Nat → Fn

/-- The package that a function is of. -/
def Fn.package : Fn → String
  | .native _ => "std"
  | .code p _ => p

/-- The function that a value is, with the values it captured. -/
inductive Val where
  | mk (f : Nat) (captured : List Val)

/-- The value that an argument gives. A value that the body doesn't hold, which no checked
body names, is none. -/
def Arg.val (held : List Val) : Arg → Option Val
  | .fn f captured => some (.mk f (captured.filterMap (held[·]?)))
  | .held i => held[i]?

/-- What a run did, and whether it was stopped. -/
abbrev Out := List Own × Bool

/-- One run and then another, which doesn't start once the first was stopped. -/
def Out.then (a : Out) (b : Out) : Out := if a.2 then a else (a.1 ++ b.1, b.2)

mutual

/-- A call of a value with arguments. -/
def call (P : Program) : Nat → Val → List Val → Out
  | 0, _, _ => ([], true)
  | n + 1, .mk f captured, args => match P f with
      | .native does => (does.toList, false)
      | .code _ none => ([], true)
      | .code _ (some body) => calls P n (captured ++ args) body

/-- The calls of a body, in order. -/
def calls (P : Program) : Nat → List Val → List Call → Out
  | _, _, [] => ([], false)
  | n, held, c :: body =>
      Out.then (match c with
        | .fn f args => call P n (.mk f []) (args.filterMap (·.val held))
        | .held i args => match held[i]? with
            | some v => call P n v (args.filterMap (·.val held))
            | none => ([], true))
        (calls P n held body)

end

/-! ## What code names -/

/-- The functions that an argument names. -/
def Arg.names : Arg → List Nat
  | .fn f _ => [f]
  | .held _ => []

/-- The functions that a call names. -/
def Call.names : Call → List Nat
  | .fn f args => f :: args.flatMap Arg.names
  | .held _ args => args.flatMap Arg.names

/-- The functions that a function's body names, called or as values
(packages.own-effects). -/
def Fn.names : Fn → List Nat
  | .code _ (some body) => body.flatMap Call.names
  | _ => []

/-- What a function can do through the functions it names, and those that they name
(facts.inference). A call through a function value adds nothing
(facts.calls-through-function-values). -/
inductive Does (P : Program) : Nat → Own → Prop
  | native {f o} : P f = .native (some o) → Does P f o
  | names {f g o} : g ∈ (P f).names → Does P g o → Does P f o

/-- What the own code of a function has: what the functions of other packages that it names
can do (packages.own-effects, facts.own-capabilities). -/
def OwnFn (P : Program) (f : Nat) (o : Own) : Prop :=
  ∃ g ∈ (P f).names, (P g).package ≠ (P f).package ∧ Does P g o

/-- What the own code of a package has: what that of one of its functions has. -/
def OwnPackage (P : Program) (p : String) (o : Own) : Prop :=
  ∃ f, (P f).package = p ∧ OwnFn P f o

/-- A value whose function and captured ones, all through, are in a set of functions. -/
inductive Val.In (F : Nat → Prop) : Val → Prop
  | mk {f captured} : F f → (∀ v ∈ captured, v.In F) → Val.In F (.mk f captured)

theorem Out.mem_then {a b : Out} {o : Own} (h : o ∈ (a.then b).1) : o ∈ a.1 ∨ o ∈ b.1 := by
  unfold Out.then at h
  split at h
  · exact .inl h
  · simpa using h

theorem vals_in {F : Nat → Prop} {held : List Val} (hh : ∀ v ∈ held, v.In F)
    {args : List Arg} (ha : ∀ g ∈ args.flatMap Arg.names, F g) :
    ∀ v ∈ args.filterMap (·.val held), v.In F := by
  intro v hv
  obtain ⟨a, ham, hav⟩ := List.mem_filterMap.mp hv
  cases a with
  | fn f captured =>
      simp only [Arg.val, Option.some.injEq] at hav
      subst hav
      refine .mk (ha f (List.mem_flatMap.mpr ⟨_, ham, by simp [Arg.names]⟩)) fun v hv => ?_
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hv
      exact hh v (List.mem_of_getElem? hi)
  | held i => exact hh v (List.mem_of_getElem? hav)

/-- A run does only what its functions name: when the values that start it are in a set of
functions that names nothing outside itself, everything it does is done by a native of the
set. -/
theorem run_in {P : Program} {F : Nat → Prop} (closed : ∀ f, F f → ∀ g ∈ (P f).names, F g) :
    ∀ n, (∀ v args, v.In F → (∀ a ∈ args, a.In F) → ∀ o ∈ (call P n v args).1,
        ∃ f, F f ∧ P f = .native (some o)) ∧
      ∀ held body, (∀ v ∈ held, v.In F) → (∀ g ∈ body.flatMap Call.names, F g) →
        ∀ o ∈ (calls P n held body).1, ∃ f, F f ∧ P f = .native (some o) := by
  intro n
  induction n with
  | zero =>
      have h0 : ∀ v args, (call P 0 v args).1 = [] := fun v args => by simp [call]
      refine ⟨fun v args _ _ o ho => by simp [h0] at ho, fun held body => ?_⟩
      induction body with
      | nil => intro _ _ o ho; simp [calls] at ho
      | cons c body ih =>
          intro hh hb o ho
          rw [calls.eq_def] at ho
          simp only at ho
          rcases Out.mem_then ho with ho | ho
          · cases c with
            | fn f args => simp [h0] at ho
            | held i args => cases hv : held[i]? <;> simp [hv, h0] at ho
          · exact ih hh (fun g hg => hb g (by simp [hg])) o ho
  | succ n ih =>
      have hcall : ∀ v args, v.In F → (∀ a ∈ args, a.In F) → ∀ o ∈ (call P (n + 1) v args).1,
          ∃ f, F f ∧ P f = .native (some o) := by
        rintro _ args (@⟨f, captured, hf, hc⟩) ha o ho
        rw [call] at ho
        cases hp : P f with
        | native does =>
            simp only [hp, Option.mem_toList] at ho
            exact ⟨f, hf, by rw [hp, ho]⟩
        | code p body =>
            cases body with
            | none => simp [hp] at ho
            | some body =>
                simp only [hp] at ho
                refine ih.2 _ body (fun v hv => ?_) (fun g hg => ?_) o ho
                · exact (List.mem_append.mp hv).elim (hc v) (ha v)
                · exact closed f hf g (by simpa [hp, Fn.names] using hg)
      refine ⟨hcall, fun held body => ?_⟩
      induction body with
      | nil => intro _ _ o ho; simp [calls] at ho
      | cons c body ihb =>
          intro hh hb o ho
          rw [calls.eq_def] at ho
          simp only at ho
          rcases Out.mem_then ho with ho | ho
          · cases c with
            | fn f args =>
                refine hcall _ _ (.mk (hb f (by simp [Call.names])) (by simp)) ?_ o ho
                exact vals_in hh fun g hg => hb g (by
                  simp only [List.flatMap_cons, List.mem_append]; left; simp only [Call.names]
                  exact List.mem_cons_of_mem _ hg)
            | held i args =>
                cases hv : held[i]? with
                | none => simp [hv] at ho
                | some v =>
                    simp only [hv] at ho
                    refine hcall _ _ (hh v (List.mem_of_getElem? hv)) ?_ o ho
                    exact vals_in hh fun g hg => hb g (by
                      simp only [List.flatMap_cons, List.mem_append]; left; exact hg)
          · exact ihb hh (fun g hg => hb g (by simp [hg])) o ho

/-! ## Running with an ungranted effect -/

/-- The `may` of each entry, in the manifests of a program, that names a package. The root
and `std` have no entry. -/
abbrev Entries := String → List (List Grant)

/-- Every manifest with an entry for the package grants it this. -/
def Entries.grant (E : Entries) (p : String) (o : Own) : Prop :=
  ∀ may ∈ E p, allowed may o = true

/-- What the check finds: the functions whose own code has what a manifest doesn't grant
their package. -/
def Finds (E : Entries) (P : Program) (bad : Nat → Bool) : Prop :=
  ∀ f, bad f = true ↔ ∃ o, OwnFn P f o ∧ ¬E.grant (P f).package o

/-- The program that `run` runs: each function found is code with an error
(packages.running-with-ungranted-effect). -/
def guarded (P : Program) (bad : Nat → Bool) : Program :=
  fun f => if bad f then .code (P f).package none else P f

/-- What a function does through a chain of names, each name of another package written in a
package whose every entry grants it. -/
inductive Granted (E : Entries) (P : Program) : Nat → Own → Prop
  | native {f o} : P f = .native (some o) → Granted E P f o
  | names {f g o} : g ∈ (P f).names →
      ((P g).package ≠ (P f).package → E.grant (P f).package o) →
      Granted E P g o → Granted E P f o

theorem Granted.does {E : Entries} {P : Program} {f : Nat} {o : Own}
    (h : Granted E P f o) : Does P f o := by
  induction h with
  | native h => exact .native h
  | names hg _ _ ih => exact .names hg ih

/-- The functions that a function reaches through names. -/
inductive Reaches (P : Program) (s : Nat) : Nat → Prop
  | start : Reaches P s s
  | step {f g} : Reaches P s f → g ∈ (P f).names → Reaches P s g

theorem guarded_names {P : Program} {bad : Nat → Bool} {f g : Nat}
    (h : g ∈ (guarded P bad f).names) : bad f = false ∧ g ∈ (P f).names := by
  unfold guarded at h
  split at h
  · simp [Fn.names] at h
  · next hb => exact ⟨by simpa using hb, h⟩

/-- No command performs an effect that a manifest doesn't grant. Whatever a run does, from
any function and for as long as it lasts, it does through a chain of names in which every
package that names another's function is granted it, by each manifest with an entry for it
(packages.running-with-ungranted-effect, packages.ungranted-effects). -/
theorem run_granted {E : Entries} {P : Program} {bad : Nat → Bool} (hb : Finds E P bad)
    (s n : Nat) {o : Own} (h : o ∈ (call (guarded P bad) n (.mk s []) []).1) :
    Granted E P s o := by
  obtain ⟨f, hr, hf⟩ := (run_in (F := Reaches (guarded P bad) s)
    (fun f hf g hg => .step hf hg) n).1 _ _ (.mk .start (by simp)) (by simp) o h
  have hp : P f = .native (some o) := by
    unfold guarded at hf
    split at hf
    · cases hf
    · exact hf
  suffices ∀ f, Reaches (guarded P bad) s f → Granted E P f o → Granted E P s o from
    this f hr (.native hp)
  intro f hr
  induction hr with
  | start => exact id
  | @step f g _ hg ih =>
      intro hgo
      obtain ⟨hbf, hg⟩ := guarded_names hg
      refine ih (.names hg (fun hne => ?_) hgo)
      refine Classical.byContradiction fun hno => ?_
      have := (hb f).mpr ⟨o, ⟨g, hg, hne, hgo.does⟩, hno⟩
      rw [hbf] at this
      cases this

/-- With no E0608, `run` replaces nothing. -/
theorem guarded_eq {E : Entries} {P : Program} {bad : Nat → Bool} (hb : Finds E P bad)
    (h : ∀ f o, OwnFn P f o → E.grant (P f).package o) : guarded P bad = P := by
  funext f
  have : bad f = false := by
    refine Bool.eq_false_iff.mpr fun e => ?_
    obtain ⟨o, ho, hn⟩ := (hb f).mp e
    exact hn (h f o ho)
  simp [guarded, this]

/-! ## Examples -/

/-- The root's `main` gives `print` to `d.each`, which calls it. `d.log` names `print`
itself, and `main` calls it too. -/
def sample : Program
  | 0 => .code "app" (some [.fn 1 [.fn 3 []], .fn 2 []])
  | 1 => .code "d" (some [.held 0 []])
  | 2 => .code "d" (some [.fn 3 []])
  | _ => .native (some (.cap .console))

/-- `d` needs no grant for `each`: what `print` does there is its caller's
(packages.own-effects). -/
example (o : Own) : ¬OwnFn sample 1 o := by
  rintro ⟨g, hg, _⟩
  simp [sample, Fn.names, Call.names] at hg

/-- It needs one for `log`. -/
example : OwnFn sample 2 (.cap .console) :=
  ⟨3, by simp [sample, Fn.names, Call.names], by simp [sample, Fn.package], .native rfl⟩

/-- Granted it, the program prints twice. -/
example : call sample 5 (.mk 0 []) [] = ([.cap .console, .cap .console], false) := by
  simp [sample, call, calls, Out.then, Arg.val]

/-- Granted nothing, `d.log` is code with an error: the run prints once, through the
function that the root gave, and stops where `main` calls `log`. -/
example : call (guarded sample (· == 2)) 5 (.mk 0 []) [] = ([.cap .console], true) := by
  simp [guarded, sample, call, calls, Out.then, Arg.val]

end Stilt.Names.Effects
