/-!
# The fix of a duplicate body

W0302 offers to replace the later of two bodies that are the same by a call of the first, with
the later's parameters in order (docs.duplicate-body-fix). This file proves that the fix changes
nothing that a program computes (`fixed_same`): an expression has a value after it exactly when
it had that value before, so the fix neither changes a result nor makes a call that ended run
for ever, nor the other way. The bodies may call each other, themselves, or any function.

The order of the arguments matters (`needs_order`), and so does that the bodies are the same
(`needs_same`). The language is of pure functions on integers: effects, `inout` parameters and
the `try` that marks the call are left out. `Stilt.Names.FixedFacts` has the facts that are
inferred of the functions, which are why the bodies must not name the later function.
-/

namespace Stilt.Names.Fixes

/-- An expression: a parameter by its number, a literal, an operator, a choice on whether a
value is zero, and a call of a function by its number. -/
inductive Expr where
  | param (i : Nat)
  | lit (k : Int)
  | sub (a b : Expr)
  | ifz (c a b : Expr)
  | call (f : Nat) (args : List Expr)

/-- A program: each function's number of parameters and its body. -/
abbrev Program := Nat → Nat × Expr

mutual

/-- `e` has the value `v` where the parameters are `env`. An expression that runs for ever, and a
parameter that isn't there, have none. -/
inductive Gives (P : Program) : List Int → Expr → Int → Prop
  | param {env i v} : env[i]? = some v → Gives P env (.param i) v
  | lit {env k} : Gives P env (.lit k) k
  | sub {env a b x y} : Gives P env a x → Gives P env b y → Gives P env (.sub a b) (x - y)
  | zero {env c a b v} : Gives P env c 0 → Gives P env a v → Gives P env (.ifz c a b) v
  | other {env c a b x v} : Gives P env c x → x ≠ 0 → Gives P env b v →
      Gives P env (.ifz c a b) v
  | call {env f args vs v} : GivesAll P env args vs → vs.length = (P f).1 →
      Gives P vs (P f).2 v → Gives P env (.call f args) v

inductive GivesAll (P : Program) : List Int → List Expr → List Int → Prop
  | nil {env} : GivesAll P env [] []
  | cons {env e es v vs} : Gives P env e v → GivesAll P env es vs →
      GivesAll P env (e :: es) (v :: vs)

end

/-- A function's parameters in order, from the `i`-th. -/
def params (i n : Nat) : List Expr := (List.range' i n).map .param

/-- The program after the fix: `later`'s body is `{ first(p₀, …, pₙ₋₁) }`. -/
def fixed (P : Program) (later first : Nat) : Program :=
  fun f => if f = later then ((P later).1, .call first (params 0 (P later).1)) else P f

theorem params_give (P : Program) (env : List Int) :
    ∀ (vs : List Int) (i : Nat), env.drop i = vs → GivesAll P env (params i vs.length) vs := by
  intro vs
  induction vs with
  | nil => intro i _; exact .nil
  | cons v vs ih =>
      intro i h
      have hv : env[i]? = some v := by
        have := congrArg (·[0]?) h
        simpa using this
      refine .cons (.param hv) (ih (i + 1) ?_)
      have := congrArg (·.drop 1) h
      simpa [Nat.add_comm] using this

/-- The parameters in order give the parameters' values. -/
theorem params_only {P : Program} {env : List Int} :
    ∀ {n i : Nat} {vs : List Int}, GivesAll P env (params i n) vs → i + n = env.length →
      vs = env.drop i := by
  intro n
  induction n with
  | zero =>
      intro i vs h hn
      cases h
      exact (List.drop_eq_nil_of_le (by omega)).symm
  | succ n ih =>
      intro i vs h hn
      simp only [params, List.range'_succ, List.map_cons] at h
      cases h with
      | cons hv hs =>
          cases hv with
          | param hv =>
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
              rw [ih hs (by omega), List.drop_eq_getElem_cons hi]

variable {P : Program} {later first : Nat}

/-- What had a value has it after the fix. -/
theorem after_fix (hne : first ≠ later) (same : P first = P later) {env : List Int} {e : Expr}
    {v : Int} (h : Gives P env e v) : Gives (fixed P later first) env e v := by
  refine Gives.rec (P := P)
    (motive_1 := fun env e v _ => Gives (fixed P later first) env e v)
    (motive_2 := fun env es vs _ => GivesAll (fixed P later first) env es vs)
    (fun h => .param h) .lit (fun _ _ => .sub) (fun _ _ => .zero)
    (fun _ hx _ ha hb => .other ha hx hb)
    ?_ .nil (fun _ _ => .cons) h
  intro env f args vs v _ hlen _ hargs hbody
  by_cases hf : f = later
  · subst hf
    refine .call hargs (by simpa [fixed] using hlen) ?_
    have hn : vs.length = (P f).1 := hlen
    simp only [fixed, ite_true]
    refine .call (vs := vs) ?_ ?_ ?_
    · have := params_give (fixed P f first) vs vs 0 rfl
      rwa [hn] at this
    · simp [fixed, hne, same, hn]
    · simpa [fixed, hne, same] using hbody
  · exact .call hargs (by simpa [fixed, hf] using hlen) (by simpa [fixed, hf] using hbody)

/-- What has a value after the fix had it. -/
theorem before_fix (hne : first ≠ later) (same : P first = P later) {env : List Int} {e : Expr}
    {v : Int} (h : Gives (fixed P later first) env e v) : Gives P env e v := by
  refine Gives.rec (P := fixed P later first)
    (motive_1 := fun env e v _ => Gives P env e v)
    (motive_2 := fun env es vs _ => GivesAll P env es vs)
    (fun h => .param h) .lit (fun _ _ => .sub) (fun _ _ => .zero)
    (fun _ hx _ ha hb => .other ha hx hb)
    ?_ .nil (fun _ _ => .cons) h
  intro env f args vs v _ hlen _ hargs hbody
  by_cases hf : f = later
  · subst hf
    have hn : vs.length = (P f).1 := by simpa [fixed] using hlen
    simp only [fixed, ite_true] at hbody
    cases hbody with
    | call hps _ hb =>
        have := params_only hps (by omega)
        simp only [List.drop_zero] at this
        subst this
        exact .call hargs hn (by rwa [same] at hb)
  · exact .call hargs (by simpa [fixed, hf] using hlen) (by simpa [fixed, hf] using hbody)

/-- The fix of W0302 changes no value that a program computes, and no expression that has none:
the later function is the call of the first (docs.duplicate-body-fix).

Missing from docs.duplicate-body-fix: that the call resolves, has a type and marks what it must,
and the effects of a row. -/
theorem fixed_same (hne : first ≠ later) (same : P first = P later) (env : List Int) (e : Expr)
    (v : Int) : Gives (fixed P later first) env e v ↔ Gives P env e v :=
  ⟨before_fix hne same, after_fix hne same⟩

/-- An expression has one value at most, so what the examples below give is all they give. -/
theorem Gives.one {env : List Int} {e : Expr} {v w : Int} (h : Gives P env e v)
    (h' : Gives P env e w) : v = w := by
  revert w
  refine Gives.rec (P := P)
    (motive_1 := fun env e v _ => ∀ {w}, Gives P env e w → v = w)
    (motive_2 := fun env es vs _ => ∀ {ws}, GivesAll P env es ws → vs = ws)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro env i v h w h'; cases h' with | param h' => exact Option.some.inj (h.symm.trans h')
  · intro env k w h'; cases h'; rfl
  · intro env a b x y _ _ iha ihb w h'
    cases h' with | sub ha hb => rw [iha ha, ihb hb]
  · intro env c a b v _ _ ihc iha w h'
    cases h' with
    | zero _ ha => exact iha ha
    | other hc hx _ => exact absurd (ihc hc).symm hx
  · intro env c a b x v _ hx _ ihc ihb w h'
    cases h' with
    | zero hc _ => exact absurd (ihc hc) hx
    | other _ _ hb => exact ihb hb
  · intro env f args vs v _ _ _ iha ihb w h'
    cases h' with | call ha _ hb => obtain rfl := iha ha; exact ihb hb
  · intro env ws h'; cases h'; rfl
  · intro env e es v vs _ _ ihe ihes ws h'
    cases h' with | cons he hes => rw [ihe he, ihes hes]

/-- Two functions `|a, b| a - b`. -/
def two : Program := fun _ => (2, .sub (.param 0) (.param 1))

theorem two_gives (P : Program) (f : Nat) (h : P f = two f) (x y : Int) {env : List Int}
    {args : List Expr} (ha : GivesAll P env args [x, y]) : Gives P env (.call f args) (x - y) := by
  refine .call ha (by rw [h]; rfl) ?_
  rw [h]
  exact .sub (.param rfl) (.param rfl)

/-- A call with the parameters in another order isn't the later function: `later(5, 3)` was 2,
and is -2. -/
theorem needs_order :
    let P' : Program := fun f => if f = 1 then (2, .call 0 [.param 1, .param 0]) else two f
    Gives two [] (.call 1 [.lit 5, .lit 3]) 2 ∧ Gives P' [] (.call 1 [.lit 5, .lit 3]) (-2) := by
  intro P'
  refine ⟨two_gives two 1 rfl 5 3 (.cons .lit (.cons .lit .nil)), ?_⟩
  refine .call (vs := [5, 3]) (.cons .lit (.cons .lit .nil)) rfl ?_
  exact two_gives P' 0 rfl 3 5 (.cons (.param rfl) (.cons (.param rfl) .nil))

/-- Nor is it when the bodies differ: with a first that gives its first parameter,
`later(5, 3)` is 5. -/
theorem needs_same :
    let P : Program := fun f => if f = 0 then (2, .param 0) else two f
    Gives P [] (.call 1 [.lit 5, .lit 3]) 2 ∧
      Gives (fixed P 1 0) [] (.call 1 [.lit 5, .lit 3]) 5 := by
  intro P
  refine ⟨two_gives P 1 rfl 5 3 (.cons .lit (.cons .lit .nil)), ?_⟩
  refine .call (vs := [5, 3]) (.cons .lit (.cons .lit .nil)) rfl ?_
  exact .call (vs := [5, 3]) (.cons (.param rfl) (.cons (.param rfl) .nil)) rfl (.param rfl)

end Stilt.Names.Fixes
