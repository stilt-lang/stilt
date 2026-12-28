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
it was stopped: by the end of its fuel, or by the panic of a function with an error.

A run also says who did each thing. Every value carries its **trail**: the function that
named it, the one that named that function, and so on, to the start. So what a native does
is the doing of the functions of its trail, and of no other. A function that only received
the value isn't on it: what the caller's function does is the caller's.

The language has no data, no branches and no traits: a call of a trait's method that names
an impl's is a call of a named function, and one through a bound is a call of a function
value.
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

/-- The function that a value is, its trail, the latest first, and the values it
captured. -/
inductive Val where
  | mk (f : Nat) (trail : List Nat) (captured : List Val)

/-- The value that an argument gives, in the body of the function at the head of `trail`. A
value that the body doesn't hold, which no checked body names, is none. -/
def Arg.val (trail : List Nat) (held : List Val) : Arg → Option Val
  | .fn f captured => some (.mk f trail (captured.filterMap (held[·]?)))
  | .held i => held[i]?

/-- What a run did, each thing with the trail of the native that did it, and whether the run
was stopped. -/
abbrev Out := List (List Nat × Own) × Bool

/-- One run and then another, which doesn't start once the first was stopped. -/
def Out.then (a : Out) (b : Out) : Out := if a.2 then a else (a.1 ++ b.1, b.2)

mutual

/-- A call of a value with arguments. -/
def call (P : Program) : Nat → Val → List Val → Out
  | 0, _, _ => ([], true)
  | n + 1, .mk f trail captured, args => match P f with
      | .native does => (does.toList.map (trail, ·), false)
      | .code _ none => ([], true)
      | .code _ (some body) => calls P n (f :: trail) (captured ++ args) body

/-- The calls of a body, in order, where `trail` starts with the function whose body it
is. -/
def calls (P : Program) : Nat → List Nat → List Val → List Call → Out
  | _, _, _, [] => ([], false)
  | n, trail, held, c :: body =>
      Out.then (match c with
        | .fn f args => call P n (.mk f trail []) (args.filterMap (·.val trail held))
        | .held i args => match held[i]? with
            | some v => call P n v (args.filterMap (·.val trail held))
            | none => ([], true))
        (calls P n trail held body)

end

/-- A run of a program from a function, as `run` starts `main`. -/
def runFrom (P : Program) (fuel start : Nat) : Out := call P fuel (.mk start [] []) []

/-! ## What code names -/

/-- The functions that an argument names. -/
def Arg.names : Arg → List Nat
  | .fn f _ => [f]
  | .held _ => []

/-- The functions that a call names. -/
def Call.names : Call → List Nat
  | .fn f args => f :: args.flatMap Arg.names
  | .held _ args => args.flatMap Arg.names

/-- The functions that a function's body names, called or as values. -/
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
can do (packages.own-effects, facts.own-capabilities).

Missing from packages.own-effects: `io` that a declared row holds and no native behind it
performs, and that test bodies, doc examples and properties don't count. -/
def OwnFn (P : Program) (f : Nat) (o : Own) : Prop :=
  ∃ g ∈ (P f).names, (P g).package ≠ (P f).package ∧ Does P g o

/-- A trail holds each function that named the next, the latest first. -/
inductive Trail (P : Program) : Nat → List Nat → Prop
  | start {f} : Trail P f []
  | named {f g trail} : f ∈ (P g).names → Trail P g trail → Trail P f (g :: trail)

/-- A value whose trail, and those of the values it captured, all through, are true. -/
inductive Val.Ok (P : Program) : Val → Prop
  | mk {f trail captured} : Trail P f trail → (∀ v ∈ captured, v.Ok P) →
      Val.Ok P (.mk f trail captured)

theorem Out.mem_then {a b : Out} {o : List Nat × Own} (h : o ∈ (a.then b).1) :
    o ∈ a.1 ∨ o ∈ b.1 := by
  unfold Out.then at h
  split at h
  · exact .inl h
  · simpa using h

/-- The arguments of a call carry true trails. -/
theorem vals_ok {P : Program} {f : Nat} {trail : List Nat} (hf : Trail P f trail)
    {held : List Val} (hh : ∀ v ∈ held, v.Ok P) {args : List Arg}
    (ha : ∀ g ∈ args.flatMap Arg.names, g ∈ (P f).names) :
    ∀ v ∈ args.filterMap (·.val (f :: trail) held), v.Ok P := by
  intro v hv
  obtain ⟨a, ham, hav⟩ := List.mem_filterMap.mp hv
  cases a with
  | fn g captured =>
      simp only [Arg.val, Option.some.injEq] at hav
      subst hav
      refine .mk (.named (ha g (List.mem_flatMap.mpr ⟨_, ham, by simp [Arg.names]⟩)) hf)
        fun v hv => ?_
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hv
      exact hh v (List.mem_of_getElem? hi)
  | held i => exact hh v (List.mem_of_getElem? hav)

/-- What an output says of who did it is true: a native did each thing, and its trail is the
chain of the functions that named it. -/
def Out.True (P : Program) (out : Out) : Prop :=
  ∀ t o, (t, o) ∈ out.1 → ∃ f, P f = .native (some o) ∧ Trail P f t

/-- The trails of a run are true. -/
theorem run_true (P : Program) : ∀ n,
    (∀ v args, v.Ok P → (∀ a ∈ args, a.Ok P) → (call P n v args).True P) ∧
      ∀ f trail held body, Trail P f trail → (∀ v ∈ held, v.Ok P) →
        (∀ g ∈ body.flatMap Call.names, g ∈ (P f).names) →
        (calls P n (f :: trail) held body).True P := by
  have step : ∀ n, (∀ v args, v.Ok P → (∀ a ∈ args, a.Ok P) → (call P n v args).True P) →
      ∀ f trail held body, Trail P f trail → (∀ v ∈ held, v.Ok P) →
        (∀ g ∈ body.flatMap Call.names, g ∈ (P f).names) →
        (calls P n (f :: trail) held body).True P := by
    intro n hcall f trail held body hf hh
    induction body with
    | nil => intro _ t o ho; rw [calls.eq_def] at ho; cases ho
    | cons c body ih =>
        intro hb t o ho
        rw [calls.eq_def] at ho
        rcases Out.mem_then ho with ho | ho
        · cases c with
          | fn g args =>
              refine hcall _ _ (.mk (.named (hb g (by simp [Call.names])) hf) (by simp)) ?_ t o ho
              exact vals_ok hf hh fun k hk => hb k (by
                simp only [List.flatMap_cons, List.mem_append]; left; simp only [Call.names]
                exact List.mem_cons_of_mem _ hk)
          | held i args =>
              cases hv : held[i]? with
              | none => simp only [hv] at ho; cases ho
              | some v =>
                  simp only [hv] at ho
                  refine hcall _ _ (hh v (List.mem_of_getElem? hv)) ?_ t o ho
                  exact vals_ok hf hh fun k hk => hb k (by
                    simp only [List.flatMap_cons, List.mem_append]; left; exact hk)
        · exact ih (fun g hg => hb g (by simp [hg])) t o ho
  intro n
  induction n with
  | zero =>
      have h : ∀ v args, v.Ok P → (∀ a ∈ args, a.Ok P) → (call P 0 v args).True P :=
        fun v args _ _ t o ho => by rw [call.eq_def] at ho; cases ho
      exact ⟨h, step 0 h⟩
  | succ n ih =>
      have h : ∀ v args, v.Ok P → (∀ a ∈ args, a.Ok P) → (call P (n + 1) v args).True P := by
        rintro _ args (@⟨f, trail, captured, hf, hc⟩) ha t o ho
        rw [call.eq_def] at ho
        cases hp : P f with
        | native does =>
            simp only [hp, List.mem_map, Option.mem_toList, Prod.mk.injEq] at ho
            obtain ⟨_, ho, rfl, rfl⟩ := ho
            exact ⟨f, by rw [hp, ho], hf⟩
        | code p body =>
            cases body with
            | none => simp only [hp] at ho; cases ho
            | some body =>
                simp only [hp] at ho
                refine ih.2 f trail _ body hf (fun v hv => ?_) (fun g hg => ?_) t o ho
                · exact (List.mem_append.mp hv).elim (hc v) (ha v)
                · simpa [hp, Fn.names] using hg
      exact ⟨h, step _ h⟩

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

/-- Every program and its manifests have such functions, though maybe none. -/
theorem finds_exists (E : Entries) (P : Program) : ∃ bad, Finds E P bad :=
  ⟨fun f => @decide _ (Classical.propDecidable (∃ o, OwnFn P f o ∧ ¬E.grant (P f).package o)),
    fun _ => by simp⟩

/-- The program that `run` runs: each function found is code with an error. -/
def guarded (P : Program) (bad : Nat → Bool) : Program :=
  fun f => if bad f then .code (P f).package none else P f

theorem guarded_names {P : Program} {bad : Nat → Bool} {f g : Nat}
    (h : g ∈ (guarded P bad f).names) : bad f = false ∧ g ∈ (P f).names := by
  unfold guarded at h
  split at h
  · simp [Fn.names] at h
  · next hb => exact ⟨by simpa using hb, h⟩

/-- Along a trail that the guarded program runs, each function's package is granted what the
trail ends in, and can do it. -/
theorem trail_granted {E : Entries} {P : Program} {bad : Nat → Bool} (hb : Finds E P bad)
    {o : Own} : ∀ {trail : List Nat} {f : Nat}, Trail (guarded P bad) f trail →
      Does P f o → E.grant (P f).package o → ∀ g ∈ trail, E.grant (P g).package o
  | [], _, _, _, _ => by simp
  | g :: trail, f, .named hn ht, hd, hg => by
      obtain ⟨hbg, hn⟩ := guarded_names hn
      have hgrant : E.grant (P g).package o := by
        by_cases he : (P f).package = (P g).package
        · exact he ▸ hg
        · refine Classical.byContradiction fun hno => ?_
          have := (hb g).mpr ⟨o, ⟨f, hn, he, hd⟩, hno⟩
          rw [hbg] at this
          cases this
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hgrant
      · exact trail_granted hb ht (.names hn hd) hgrant k hk

/-- No command performs an effect that a manifest doesn't grant. Whatever a run does, from
any function and for as long as it lasts, each function whose naming led to the native that
did it is of a package that every manifest with an entry for it grants it to
(packages.running-with-ungranted-effect). An effect that a manifest refuses a package is
never that package's doing, nor that of a function that it named.

Missing from packages.running-with-ungranted-effect: that the program then has an E0608, or
an E0607 for a fetched package's manifest. -/
theorem run_granted {E : Entries} (hstd : E "std" = []) {P : Program} {bad : Nat → Bool}
    (hb : Finds E P bad) {start n : Nat} {trail : List Nat} {o : Own}
    (h : (trail, o) ∈ (runFrom (guarded P bad) n start).1) :
    ∀ f ∈ trail, E.grant (P f).package o := by
  obtain ⟨f, hf, ht⟩ := (run_true (guarded P bad) n).1 _ _ (.mk .start (by simp)) (by simp)
    trail o h
  have hp : P f = .native (some o) := by
    unfold guarded at hf
    split at hf
    · cases hf
    · exact hf
  refine trail_granted hb ht (.native hp) ?_
  intro may hm
  rw [hp] at hm
  simp [Fn.package, hstd] at hm

/-- With no E0608, `run` replaces nothing (packages.ungranted-effects).

Missing from packages.ungranted-effects: the function and the call that the error names, and
the manifests whose entries are checked. -/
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

/-- An entry for `d` that grants nothing. -/
def refused : Entries := fun p => if p = "d" then [[]] else []

/-- `d` needs no grant for `each`: what `print` does there is its caller's
(packages.own-effects). -/
example (o : Own) : ¬OwnFn sample 1 o := by
  rintro ⟨g, hg, _⟩
  simp [sample, Fn.names, Call.names] at hg

/-- It needs one for `log`. -/
example : OwnFn sample 2 (.cap .console) :=
  ⟨3, by simp [sample, Fn.names, Call.names], by simp [sample, Fn.package], .native rfl⟩

/-- Run as it is, the program prints twice: once by `main`'s naming alone, though `d.each`
made the call, and once by that of `main` and `d.log`. -/
theorem sample_runs : runFrom sample 5 0 =
    ([([0], .cap .console), ([2, 0], .cap .console)], false) := by
  simp [runFrom, sample, call, calls, Out.then, Arg.val]

/-- So without the guard a run breaks the promise of `run_granted`, where `d` is granted
nothing: the second print is `d`'s doing. -/
example : ∃ t o, (t, o) ∈ (runFrom sample 5 0).1 ∧
    ∃ f ∈ t, ¬refused.grant (sample f).package o := by
  refine ⟨[2, 0], .cap .console, by simp [sample_runs], 2, by simp, fun h => ?_⟩
  simpa [allowed] using h [] (by simp [refused, sample, Fn.package])

/-- With it, `d.log` is code with an error: the run prints once, by `main`'s naming, and
stops where `main` calls `log`. -/
example : runFrom (guarded sample (· == 2)) 5 0 = ([([0], .cap .console)], true) := by
  simp [runFrom, guarded, sample, call, calls, Out.then, Arg.val]

end Stilt.Names.Effects
