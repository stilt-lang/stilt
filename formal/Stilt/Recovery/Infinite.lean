import Stilt.Recovery.Bounded

/-!
# Types that hold infinitely many types, and one that the growth test refuses for nothing

`infinite_of_growth` proves the other half of tests.growth-test for edges between types that are
held: a cycle of them with a growing edge gives types without end. An edge of the test is
between types that are written, and `phantom_refused` shows that this makes a difference. In

```stilt
type Ph<T> = | U
type D<T> = | S | M(Ph<D<List<T>>>)
```

`D<i64>` holds two types, itself and `Ph<D<List<i64>>>`, since `Ph` holds none of its argument.
The test finds a growing edge from `D.T` to `D.T`, and refuses the type. Both implementations
do: `|d: D<i64>|` in a property is E0333.
-/

namespace Stilt.Recovery.Growth

/-- An edge between types that are held: `D<…>` holds `E<…>` whatever its arguments, and the
argument `j` of `E` mentions the parameter `i` of `D`, and is more than it when `g` is true. -/
structure HeldEdge (H : Heads) (g : Bool) (u v : Node) : Prop where
  source : u.2 < H.arity u.1
  held : ∃ as a, as.length = H.arity v.1 ∧ as[v.2]? = some a ∧ Occurs (.param u.2) a ∧
    (g = true → a ≠ .param u.2) ∧
    ∀ args, args.length = H.arity u.1 → Holds H (.app u.1 args) (.app v.1 (substAll args as))

inductive HeldPath (H : Heads) : Bool → Node → Node → Prop
  | edge {g u v} : HeldEdge H g u v → HeldPath H g u v
  | step {g g' u v w} : HeldPath H g u v → HeldEdge H g' v w → HeldPath H (g || g') u w

theorem Holds.trans {H : Heads} {τ σ ρ : GTy} (h : Holds H τ σ) (h' : Holds H σ ρ) : Holds H τ ρ := by
  induction h' with
  | self => exact h
  | part _ hp ih => exact .part ih hp

/-- An argument is no deeper than a type that mentions its parameter, at those arguments, and less
deep when the type is more than the parameter. -/
theorem subst_height {args : List GTy} {i : Nat} {x τ : GTy} (hx : args[i]? = some x)
    (h : Occurs (.param i) τ) : x.height ≤ (τ.subst args).height ∧
      (τ ≠ .param i → x.height < (τ.subst args).height) := by
  induction h with
  | self => simp [GTy.subst, hx]
  | arg ha _ ih =>
    have := height_le_heights (substAll_mem (args := args) ha)
    simp only [GTy.subst, GTy.height]
    exact ⟨by omega, fun _ => by omega⟩

/-- Along a path of held types, the argument grows by each growing edge. -/
theorem path_height {H : Heads} {g : Bool} {u v : Node} (h : HeldPath H g u v) {args : List GTy}
    (hl : args.length = H.arity u.1) {x : GTy} (hx : args[u.2]? = some x) :
    ∃ args' y, args'.length = H.arity v.1 ∧ args'[v.2]? = some y ∧
      Holds H (.app u.1 args) (.app v.1 args') ∧ x.height + (if g then 1 else 0) ≤ y.height := by
  have edge : ∀ {g u v}, HeldEdge H g u v → ∀ {args : List GTy}, args.length = H.arity u.1 →
      ∀ {x}, args[u.2]? = some x → ∃ args' y, args'.length = H.arity v.1 ∧ args'[v.2]? = some y ∧
        Holds H (.app u.1 args) (.app v.1 args') ∧ x.height + (if g then 1 else 0) ≤ y.height := by
    intro g u v he args hl x hx
    obtain ⟨as, a, h1, h2, h3, h4, h5⟩ := he.held
    refine ⟨substAll args as, a.subst args, by rw [length_substAll, h1], by
      rw [substAll_getElem?, h2]; rfl, h5 args hl, ?_⟩
    have := subst_height hx h3
    cases g with
    | false => simpa using this.1
    | true => exact (show x.height + 1 ≤ _ from this.2 (h4 rfl))
  induction h with
  | edge he => exact edge he hl hx
  | @step g g' u v w _ he ih =>
    obtain ⟨args', y, h1, h2, h3, h4⟩ := ih hl hx
    obtain ⟨args'', z, h5, h6, h7, h8⟩ := edge he h1 h2
    refine ⟨args'', z, h5, h6, h3.trans h7, ?_⟩
    cases g <;> cases g' <;> simp at h4 h8 ⊢ <;> omega

/-- **A growing cycle of held types gives types without end** (tests.growth-test): a type that
holds one of its types holds infinitely many. -/
theorem infinite_of_growth {H : Heads} {u : Node} (hu : HeldPath H true u u) {τ : GTy}
    {args : List GTy} (hl : args.length = H.arity u.1) (hi : u.2 < H.arity u.1)
    (hτ : Holds H τ (.app u.1 args)) : ¬∃ l : List GTy, ∀ σ, Holds H τ σ → σ ∈ l := by
  rintro ⟨l, hmem⟩
  have grow : ∀ n, ∃ args x, args.length = H.arity u.1 ∧ args[u.2]? = some x ∧
      Holds H τ (.app u.1 args) ∧ n ≤ x.height := by
    intro n
    induction n with
    | zero => exact ⟨args, args[u.2]'(by omega), hl, List.getElem?_eq_getElem _, hτ, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨args, x, h1, h2, h3, h4⟩ := ih
      obtain ⟨args', y, h5, h6, h7, h8⟩ := path_height hu h1 h2
      exact ⟨args', y, h5, h6, h3.trans h7, by simp at h8; omega⟩
  obtain ⟨args, x, _, hx, h, hn⟩ := grow (heights l)
  have h1 := height_le_heights (hmem _ h)
  have h2 := height_le_heights (List.mem_of_getElem? hx)
  simp only [GTy.height] at h1; omega

/-! ## Examples -/

/-- `type Grow<T> = | Stop | More(Grow<List<T>>)`, with `List` as the head 1. -/
def grow : Heads where
  count := 2
  arity _ := 1
  fields h := if h = 0 then some [.app 0 [.app 1 [.param 0]]] else none

/-- `Grow<i64>` holds infinitely many types. -/
theorem grow_infinite : ¬∃ l : List GTy, ∀ σ, Holds grow (.app 0 [.scalar]) σ → σ ∈ l := by
  refine infinite_of_growth (u := (0, 0)) (.edge ⟨by decide, [.app 1 [.param 0]], _, rfl, rfl,
    .arg List.mem_cons_self .self, by simp, fun args _ => ?_⟩) (args := [.scalar]) rfl (by decide)
    .self
  exact .part .self (.field (fs := [.app 0 [.app 1 [.param 0]]]) rfl List.mem_cons_self)

/-- `type Ph<T> = | U` and `type D<T> = | S | M(Ph<D<List<T>>>)`, with `Ph` as the head 0, `D` as 1
and `List` as 2. -/
def phantom : Heads where
  count := 3
  arity _ := 1
  fields h :=
    if h = 0 then some [] else if h = 1 then some [.app 0 [.app 1 [.app 2 [.param 0]]]] else none

/-- **The growth test refuses a type that holds two types**: "exactly when" in
tests.growth-test is true in one direction only, for the graph of the types that are written. -/
theorem phantom_refused : GrowingCycle phantom ∧
    ∀ σ, Holds phantom (.app 1 [.scalar]) σ →
      σ = .app 1 [.scalar] ∨ σ = .app 0 [.app 1 [.app 2 [.scalar]]] := by
  constructor
  · exact ⟨(1, 0), .edge (.grows (d := 1) (by decide) rfl List.mem_cons_self
      (.arg List.mem_cons_self .self) rfl (.arg List.mem_cons_self .self))⟩
  · intro σ h
    induction h with
    | self => exact .inl rfl
    | part _ hp ih =>
      rcases ih with rfl | rfl
      · cases hp with
        | arg h _ => simp [phantom] at h
        | field h hf =>
          simp only [phantom] at h
          cases h
          rw [List.mem_singleton.1 hf]
          exact .inr rfl
      · cases hp with
        | arg h _ => simp [phantom] at h
        | field h hf => simp only [phantom] at h; cases h; cases hf

end Stilt.Recovery.Growth
