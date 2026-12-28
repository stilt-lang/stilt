/-!
# An error hides what its body does

A body's implicit effects reach the bodies that call it, and a body with an error has none
(facts.bodies-with-errors). So an error in one body can change the diagnostics of another. This
module proves the direction: an error never adds an E0204 to another body
(`errors_only_hide`), and correcting one may (`hidden`).

It is why the claim of `Stilt.Recovery.TotalRecovery` is about mistakes of phase 1. Two mistakes
in different bodies, a type error in `a` and a panic that `b`'s limit forbids, give one diagnostic
until the first is corrected:

```stilt
fn a(xs: List<i64>) -> i64 { let n: i64 = "one"; xs[0] }
fn b(xs: List<i64>) -> i64 without panic { a(xs) }
```
-/

namespace Stilt.Recovery.Facts

abbrev Name := String

/-- A function: whether its own code may panic, the functions it calls, whether its body has an
error, and whether a `without panic` limits it. -/
structure Fn where
  name : Name
  panics : Bool
  calls : List Name
  broken : Bool
  limited : Bool

/-- **A function may panic**: its own code may, or a function that it calls may. A body with an
error has no implicit effects (facts.bodies-with-errors). -/
inductive MayPanic (p : List Fn) : Name → Prop
  | own {f} : f ∈ p → f.broken = false → f.panics = true → MayPanic p f.name
  | call {f g} : f ∈ p → f.broken = false → g ∈ f.calls → MayPanic p g → MayPanic p f.name

/-- E0204 is reported in a body: it has a limit that its implicit effects break. A body with an
error of phase 1 isn't analysed (errors.phases), and has no implicit effects. -/
def Reported (p : List Fn) (f : Fn) : Prop := f ∈ p ∧ f.limited = true ∧ MayPanic p f.name

/-- `q` is `p` with errors in some more bodies, whatever else those bodies are. -/
def Worse (q p : List Fn) : Prop := ∀ f ∈ q, f.broken = false → f ∈ p

theorem mayPanic_mono {p q : List Fn} (h : Worse q p) {n : Name} (hn : MayPanic q n) :
    MayPanic p n := by
  induction hn with
  | own hf hb hp => exact .own (h _ hf hb) hb hp
  | call hf hb hg _ ih => exact .call (h _ hf hb) hb hg ih

/-- **An error in one body never causes an E0204 in another**: what is reported of a body without
an error is reported once the errors are corrected. -/
theorem errors_only_hide {p q : List Fn} (h : Worse q p) {f : Fn} (hb : f.broken = false)
    (hf : Reported q f) : Reported p f :=
  ⟨h f hf.1 hb, hf.2.1, mayPanic_mono h hf.2.2⟩

/-- A body with an error is itself never reported. -/
theorem broken_not_reported {p : List Fn} (hn : ∀ f ∈ p, ∀ g ∈ p, f.name = g.name → f = g) {f : Fn}
    (hf : f ∈ p) (hb : f.broken = true) : ¬Reported p f := by
  rintro ⟨_, _, h⟩
  generalize he : f.name = n at h
  cases h with
  | own hg hb' _ => rw [hn f hf _ hg he, hb'] at hb; cases hb
  | call hg hb' _ _ => rw [hn f hf _ hg he, hb'] at hb; cases hb

/-- `a`, whose own code may panic, and `b`, which calls it and may not. -/
def program (broken : Bool) : List Fn :=
  [⟨"a", true, [], broken, false⟩, ⟨"b", false, ["a"], false, true⟩]

/-- **An error in `a` hides the mistake in `b`**, which is reported once `a` is corrected. So two
mistakes in two bodies may give one diagnostic. -/
theorem hidden : (¬∃ f, Reported (program true) f) ∧ ∃ f, Reported (program false) f := by
  constructor
  · rintro ⟨f, _, _, h⟩
    have key : ∀ n, ¬MayPanic (program true) n := by
      intro n hn
      induction hn with
      | own hf hb hp =>
        simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp_all
      | call _ _ _ _ ih => exact ih
    exact key _ h
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl,
      .call (f := ⟨"b", false, ["a"], false, true⟩) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
        List.mem_cons_self
        (.own (f := ⟨"a", true, [], false, false⟩) List.mem_cons_self rfl rfl)⟩

end Stilt.Recovery.Facts
