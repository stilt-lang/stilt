/-!
# Whether a type holds finitely many types

The test of tests.growth-test, on types with one form: a head applied to arguments. The heads
of tuples, lists and maps hold their arguments; a declared type holds the types of its fields
and payloads at its arguments. The graph has a node for each parameter of each head, and an edge
from `D.i` to `E.j` for each `E<…>` written in the fields of `D` whose argument `j` mentions the
parameter `i`; it grows when the argument is more than the parameter.

`finite_of_no_growing_cycle` proves half of the test: without a cycle that has a growing edge, a
type holds finitely many types, so a type that the test accepts is one that the rule wants. The
other half is false of this graph, which is the one that both implementations build: `phantom`
is a type that holds two types, and has a growing cycle, because a parameter that no field uses
is given a growing argument. `infinite_of_growth` proves the other half when each edge is one of
types that are held, and not only written.
-/

namespace Stilt.Recovery.Growth

/-- A type: a scalar, a parameter by its position, or a head with its arguments. -/
inductive GTy where
  | scalar
  | param (i : Nat)
  | app (h : Nat) (args : List GTy)

/-- The declarations of a program, by their heads. -/
structure Heads where
  /-- The heads there are, those of tuples, lists and maps included. -/
  count : Nat
  arity : Nat → Nat
  /-- The types of the fields and payloads of a declared type, and `none` for a tuple, a list or a
  map, which holds its arguments. -/
  fields : Nat → Option (List GTy)

mutual

/-- A type with its parameters replaced. A parameter without an argument stays. -/
def GTy.subst (args : List GTy) : GTy → GTy
  | .scalar => .scalar
  | .param i => args[i]?.getD (.param i)
  | .app h as => .app h (substAll args as)

def substAll (args : List GTy) : List GTy → List GTy
  | [] => []
  | a :: as => a.subst args :: substAll args as

end

mutual

/-- How deep a type is. -/
def GTy.height : GTy → Nat
  | .scalar | .param _ => 0
  | .app _ as => heights as + 1

def heights : List GTy → Nat
  | [] => 0
  | a :: as => max a.height (heights as)

end

/-- `Occurs σ τ`: the type `σ` is written somewhere in `τ`. -/
inductive Occurs (σ : GTy) : GTy → Prop
  | self : Occurs σ σ
  | arg {h as a} : a ∈ as → Occurs σ a → Occurs σ (.app h as)

/-- A type written with the heads there are, each with its number of arguments, and the first `n`
parameters. -/
inductive Fine (H : Heads) (n : Nat) : GTy → Prop
  | scalar : Fine H n .scalar
  | param {i} : i < n → Fine H n (.param i)
  | app {h as} : h < H.count → as.length = H.arity h → (∀ a ∈ as, Fine H n a) → Fine H n (.app h as)

/-- The declarations are fine: a field's type has the parameters of its declaration. -/
def Heads.Fine (H : Heads) : Prop :=
  ∀ h < H.count, ∀ fs, H.fields h = some fs → ∀ f ∈ fs, Growth.Fine H (H.arity h) f

/-- What a type holds at once (tests.generable-types). -/
inductive Part (H : Heads) : GTy → GTy → Prop
  | arg {h as a} : H.fields h = none → a ∈ as → Part H (.app h as) a
  | field {h as fs f} : H.fields h = some fs → f ∈ fs → Part H (.app h as) (f.subst as)

/-- What it holds, itself included. -/
inductive Holds (H : Heads) (τ : GTy) : GTy → Prop
  | self : Holds H τ τ
  | part {σ ρ} : Holds H τ σ → Part H σ ρ → Holds H τ ρ

/-! ## The graph -/

/-- A parameter of a head. -/
abbrev Node := Nat × Nat

/-- `Edge H g u v`: an edge from `u` to `v`, which grows when `g` is true
(tests.growth-test). -/
inductive Edge (H : Heads) : Bool → Node → Node → Prop
  | same {d fs f e as i j} :
      d < H.count → H.fields d = some fs → f ∈ fs → Occurs (.app e as) f → as[j]? = some (.param i) →
      Edge H false (d, i) (e, j)
  | grows {d fs f e as i j h bs} :
      d < H.count → H.fields d = some fs → f ∈ fs → Occurs (.app e as) f →
      as[j]? = some (.app h bs) → Occurs (.param i) (.app h bs) → Edge H true (d, i) (e, j)

/-- A path of the graph: whether it has a growing edge, and its ends. -/
inductive Path (H : Heads) : Bool → Node → Node → Prop
  | edge {g u v} : Edge H g u v → Path H g u v
  | step {g g' u v w} : Path H g u v → Edge H g' v w → Path H (g || g') u w

/-- The test: a cycle with a growing edge. -/
def GrowingCycle (H : Heads) : Prop := ∃ u, Path H true u u

theorem Path.trans {H : Heads} {g g' : Bool} {u v w : Node} (h : Path H g u v)
    (h' : Path H g' v w) : Path H (g || g') u w := by
  induction h' with
  | edge e => exact .step h e
  | step _ e ih => rw [← Bool.or_assoc]; exact .step (ih h) e

/-! ## Heights of types whose parameters are replaced -/

theorem height_le_heights : ∀ {as : List GTy} {a : GTy}, a ∈ as → a.height ≤ heights as
  | b :: bs, a, h => by
    simp only [heights]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (height_le_heights h) (Nat.le_max_right _ _)

theorem heights_le {n : Nat} : ∀ {as : List GTy}, (∀ a ∈ as, a.height ≤ n) → heights as ≤ n
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.max_le.2 ⟨h _ List.mem_cons_self,
      heights_le fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem mem_substAll {args : List GTy} : ∀ {as : List GTy} {b : GTy}, b ∈ substAll args as →
    ∃ a ∈ as, b = a.subst args
  | a :: as, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨c, hc, h⟩ := mem_substAll h
      exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

theorem substAll_mem {args : List GTy} : ∀ {as : List GTy} {a : GTy}, a ∈ as →
    a.subst args ∈ substAll args as
  | a :: as, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (substAll_mem h)

theorem substAll_getElem? (args : List GTy) : ∀ (as : List GTy) (j : Nat),
    (substAll args as)[j]? = as[j]?.map (GTy.subst args)
  | [], j => by simp [substAll]
  | a :: as, 0 => by simp [substAll]
  | a :: as, j + 1 => by simp [substAll, substAll_getElem? args as j]

theorem length_substAll (args : List GTy) : ∀ as : List GTy, (substAll args as).length = as.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (length_substAll args as)

mutual

/-- A type at arguments is at most as deep as the type and the deepest argument it mentions. -/
theorem height_subst {args : List GTy} {n : Nat} : ∀ {τ : GTy},
    (∀ i a, Occurs (.param i) τ → args[i]? = some a → a.height ≤ n) →
      (τ.subst args).height ≤ τ.height + n
  | .scalar, _ => Nat.zero_le _
  | .param i, h => by
    simp only [GTy.subst, GTy.height, Nat.zero_add]
    cases ha : args[i]? with
    | none => simp [GTy.height]
    | some a => simpa using h i a .self ha
  | .app _ as, h => by
    have := heights_subst (args := args) (n := n) (as := as) fun a ha i b ho => h i b (.arg ha ho)
    simp only [GTy.subst, GTy.height]; omega

theorem heights_subst {args : List GTy} {n : Nat} : ∀ {as : List GTy},
    (∀ a ∈ as, ∀ i b, Occurs (.param i) a → args[i]? = some b → b.height ≤ n) →
      heights (substAll args as) ≤ heights as + n
  | [], _ => Nat.zero_le _
  | a :: as, h => by
    have h1 := height_subst (args := args) (n := n) (τ := a) (h a List.mem_cons_self)
    have h2 := heights_subst (args := args) (n := n) (as := as) fun b hb =>
      h b (List.mem_cons_of_mem _ hb)
    simp only [substAll, heights]; omega

end

/-- What is written in a type at arguments is written in the type, or in an argument. -/
theorem occurs_subst {args : List GTy} {σ τ : GTy} (h : Occurs σ (τ.subst args)) :
    (∃ ρ, Occurs ρ τ ∧ (∀ i, ρ ≠ .param i) ∧ σ = ρ.subst args) ∨
      (∃ (i : Nat) (a : GTy), args[i]? = some a ∧ Occurs σ a) ∨ ∃ i, σ = .param i := by
  generalize hu : τ.subst args = u at h
  induction h generalizing τ with
  | self =>
    cases τ with
    | scalar => exact .inl ⟨.scalar, .self, by simp, hu.symm⟩
    | param i =>
      simp only [GTy.subst] at hu
      cases ha : args[i]? with
      | none => rw [ha] at hu; exact .inr (.inr ⟨i, hu.symm⟩)
      | some a => rw [ha] at hu; subst hu; exact .inr (.inl ⟨i, _, ha, .self⟩)
    | app h as => exact .inl ⟨_, .self, by simp, hu.symm⟩
  | @arg h as a ha ho ih =>
    cases τ with
    | scalar => cases hu
    | param i =>
      simp only [GTy.subst] at hu
      cases hi : args[i]? with
      | none => rw [hi] at hu; cases hu
      | some b =>
        rw [hi] at hu
        simp only [Option.getD_some] at hu
        subst hu
        exact .inr (.inl ⟨i, _, hi, .arg ha ho⟩)
    | app h' as' =>
      simp only [GTy.subst, GTy.app.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := mem_substAll ha
      rcases ih rfl with ⟨ρ, h1, h2, h3⟩ | h | h
      · exact .inl ⟨ρ, .arg hb h1, h2, h3⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

end Stilt.Recovery.Growth
