import Stilt.Recovery.Exact
import Stilt.Staging.Walk

/-!
# The walk ends on every type

A type that grows, by the graph of tests.growth-test, fails when the walk goes from it into three
more types of its declaration, each held by the one before, and this is what makes the walk end.
`walk_ends_on_every_type` proves it, over the types and the declarations of `Stilt.Recovery.Growth`,
of which a type is a head applied to arguments: among declarations that don't grow, no cycle grows,
so `finite_of_no_growing_cycle` bounds what the walk meets between two that do, and it goes into
finitely many of those. A declaration with an impl of a guard for every argument holds nothing in
the graph, since the walk skips its types. `rejected_infinite`: the rule refuses only types that
hold infinitely many. A walk that a guard with a bound ends only past the third such type is refused
all the same (`late_refused`). `Stilt.Staging.TypeWalkEnds` states the three of the types and the
declarations of the calculus.
-/

namespace Stilt.Staging

open Recovery.Growth

/-- The declarations, those with an impl of a guard for every argument left without fields: the
walk skips their types (meta.types-without-shape). -/
def shut (H : Heads) (closed : Nat → Bool) : Heads where
  count := H.count
  arity := H.arity
  fields h := if closed h = true then some [] else H.fields h

theorem fine_shut {H : Heads} {closed : Nat → Bool} {n : Nat} {τ : GTy} (h : Fine H n τ) :
    Fine (shut H closed) n τ := by
  induction h with
  | scalar => exact .scalar
  | param hi => exact .param hi
  | app hc hl _ ih => exact .app hc hl ih

theorem shut_fine {H : Heads} {closed : Nat → Bool} (hH : H.Fine) : (shut H closed).Fine := by
  intro h hh fs hfs f hf
  simp only [shut] at hfs
  split at hfs
  · cases hfs; cases hf
  · exact fine_shut (hH h hh fs hfs f hf)

theorem unstill {H : Heads} {n : Nat} {τ : GTy} (h : Fine (still H) n τ) : Fine H n τ := by
  induction h with
  | scalar => exact .scalar
  | param hi => exact .param hi
  | app hc hl _ ih => exact .app hc hl ih

/-- A type's fields and payloads, or its arguments. -/
def children (H : Heads) (h : Nat) (as : List GTy) : List GTy :=
  ((H.fields h).map (substAll as)).getD as

/-- What a function that reflects on a type's parts goes into (meta.types-without-shape), from a
type and the declarations that grow above it, one for each of their types. Nothing, for a type that
fails: one of a head without a shape, as a function type's, or the fourth type of a declaration
that grows, each held by the one before. -/
noncomputable def shapeParts (H : Heads) (bare closed : Nat → Bool) :
    List Nat × GTy → Option (List (List Nat × GTy))
  | (_, .scalar) => some []
  | (_, .param _) => none
  | (p, .app h as) => open Classical in
    if bare h = true then none
    else if Grows (shut H closed) h then
      if p.count h < 3 then some ((children H h as).map (h :: p, ·)) else none
    else some ((children H h as).map (p, ·))

variable {H : Heads} {bare closed : Nat → Bool} {guarded : GTy → Bool}

theorem part_of_child (hc : ∀ h as, closed h = true → guarded (.app h as) = true) {h : Nat}
    {as : List GTy} {c : GTy} (hg : guarded (.app h as) = false) (hm : c ∈ children H h as) :
    Part (shut H closed) (.app h as) c := by
  have hf : (shut H closed).fields h = H.fields h :=
    ite_eq_right fun hcl => by rw [hc h as hcl] at hg; cases hg
  unfold children at hm
  cases hfs : H.fields h with
  | none => rw [hfs] at hm hf; exact .arg hf hm
  | some fs =>
    rw [hfs] at hm hf
    obtain ⟨f, hf', rfl⟩ := mem_substAll hm
    exact .field hf hf'

/-- What the walk reaches, the type holds. -/
theorem holds_of_reaches (hc : ∀ h as, closed h = true → guarded (.app h as) = true)
    {x y : List Nat × GTy} (h : Reaches (shapeParts H bare closed) (guarded ·.2) x y) :
    Holds (shut H closed) x.2 y.2 := by
  induction h with
  | refl => exact .self
  | @step x r y ps hg hS hp _ ih =>
    refine Holds.trans (.part .self ?_) ih
    obtain ⟨p, τ⟩ := x
    cases τ with
    | scalar => cases hS; cases hp
    | param => cases hS
    | app h as =>
      simp only [shapeParts] at hS
      split at hS
      · cases hS
      · split at hS
        · split at hS
          · cases hS
            obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hp
            exact part_of_child hc hg hm
          · cases hS
        · cases hS
          obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hp
          exact part_of_child hc hg hm

/-- The walk stays among types of declarations that don't grow, or goes into one that does, which
has fewer than three of its declaration above it. -/
theorem reaches_split (hc : ∀ h as, closed h = true → guarded (.app h as) = true) {τ : GTy}
    {x y : List Nat × GTy} (h : Reaches (shapeParts H bare closed) (guarded ·.2) x y)
    (hx : Holds (still (shut H closed)) τ x.2) :
    (y.1 = x.1 ∧ Holds (still (shut H closed)) τ y.2) ∨ ∃ h as c,
      Holds (still (shut H closed)) τ (.app h as) ∧ x.1.count h < 3 ∧ c ∈ children H h as ∧
        Part (shut H closed) (.app h as) c ∧
          Reaches (shapeParts H bare closed) (guarded ·.2) (h :: x.1, c) y := by
  induction h with
  | refl => exact .inl ⟨rfl, hx⟩
  | @step x r y ps hg hS hp hr ih =>
    obtain ⟨p, σ⟩ := x
    cases σ with
    | scalar => cases hS; cases hp
    | param => cases hS
    | app h as =>
      simp only [shapeParts] at hS
      split at hS
      · cases hS
      · split at hS
        · split at hS
          · rename_i hn
            cases hS
            obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hp
            exact .inr ⟨h, as, c, hx, hn, hm, part_of_child hc hg hm, hr⟩
          · cases hS
        · rename_i hn
          cases hS
          obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hp
          refine ih (.part hx ?_)
          have hf : (still (shut H closed)).fields h = (shut H closed).fields h := ite_eq_right hn
          cases part_of_child hc hg hm with
          | arg hfs ha => exact .arg (hf.trans hfs) ha
          | field hfs hf' => exact .field (hf.trans hfs) hf'

theorem sum_lt {f g : Nat → Nat} (hle : ∀ x, f x ≤ g x) {h : Nat} (hlt : f h < g h) :
    ∀ {l : List Nat}, h ∈ l → (l.map f).sum < (l.map g).sum
  | x :: l, hm => by
    have rest : ∀ l : List Nat, (l.map f).sum ≤ (l.map g).sum := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons x l ih =>
        have := hle x
        simp only [List.map_cons, List.sum_cons]
        omega
    have h₁ := hle x
    have h₂ := rest l
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · have := sum_lt hle hlt hm
      omega

/-- How many more types of declarations that grow the walk may go into. -/
def left (H : Heads) (p : List Nat) : Nat := ((List.range H.count).map fun h => 3 - p.count h).sum

theorem left_cons {p : List Nat} {h : Nat} (hh : h < H.count) (hp : p.count h < 3) :
    left H (h :: p) < left H p := by
  refine sum_lt (fun x => ?_) (h := h) ?_ (List.mem_range.2 hh)
  · rw [List.count_cons]; omega
  · rw [List.count_cons_self]; omega

theorem reaches_finite (hH : H.Fine) (hc : ∀ h as, closed h = true → guarded (.app h as) = true) :
    ∀ (n : Nat) (p : List Nat) (τ : GTy), left H p ≤ n → Fine (shut H closed) 0 τ →
      ∃ l : List (List Nat × GTy),
        ∀ y, Reaches (shapeParts H bare closed) (guarded ·.2) (p, τ) y → y ∈ l := by
  intro n
  induction n with
  | zero =>
    intro p τ hn hτ
    obtain ⟨l, hl⟩ := finite_of_no_growing_cycle (still_fine (shut_fine (closed := closed) hH))
      (still_no_growing_cycle _) (fine_still hτ)
    refine ⟨l.map (p, ·), fun y hy => ?_⟩
    rcases reaches_split hc hy .self with ⟨he, hh⟩ | ⟨h, as, c, hh, hp, -, -, -⟩
    · exact List.mem_map.2 ⟨y.2, hl _ hh, Prod.ext he.symm rfl⟩
    · dsimp only at hh hp
      cases hh.fine (still_fine (shut_fine hH)) (fine_still hτ) with
      | app hh _ _ => have := left_cons (H := H) hh hp; omega
  | succ n ih =>
    intro p τ hn hτ
    obtain ⟨l, hl⟩ := finite_of_no_growing_cycle (still_fine (shut_fine (closed := closed) hH))
      (still_no_growing_cycle _) (fine_still hτ)
    have next : ∀ x : Nat × GTy, ∃ m : List (List Nat × GTy), left H (x.1 :: p) ≤ n →
        Fine (shut H closed) 0 x.2 → ∀ y,
          Reaches (shapeParts H bare closed) (guarded ·.2) (x.1 :: p, x.2) y → y ∈ m := by
      intro x
      by_cases h₁ : left H (x.1 :: p) ≤ n
      · by_cases h₂ : Fine (shut H closed) 0 x.2
        · obtain ⟨m, hm⟩ := ih _ _ h₁ h₂
          exact ⟨m, fun _ _ => hm⟩
        · exact ⟨[], fun _ h => absurd h h₂⟩
      · exact ⟨[], fun h => absurd h h₁⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice next
    let below : GTy → List (List Nat × GTy)
      | .app h as => (children H h as).flatMap fun c => f (h, c)
      | _ => []
    refine ⟨l.map (p, ·) ++ l.flatMap below, fun y hy => ?_⟩
    rcases reaches_split hc hy .self with ⟨he, hh⟩ | ⟨h, as, c, hh, hp, hm, hpart, hr⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨y.2, hl _ hh, Prod.ext he.symm rfl⟩)
    · dsimp only at hh hp hr
      have hfine := unstill (hh.fine (still_fine (shut_fine hH)) (fine_still hτ))
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl _ hh, List.mem_flatMap.2 ⟨c, hm, ?_⟩⟩)
      refine hf (h, c) (show left H (h :: p) ≤ n from ?_) (Holds.fine (shut_fine hH) hfine (.part .self hpart)) y hr
      cases hfine with
      | app hh _ _ => have := left_cons (H := H) hh hp; omega

open Classical in
/-- **The walk ends on every type** (meta.types-without-shape). Any type may have an impl of a
guard, and the declarations in `closed` have one for every argument. The paragraph visits each type
once, and this walk visits it once for each list of types that grow above it, so it visits no
fewer. -/
theorem walk_ends_on_every_type (hH : H.Fine)
    (hc : ∀ h as, closed h = true → guarded (.app h as) = true) {τ : GTy} (hτ : Fine H 0 τ) :
    ∃ fuel, (walk (shapeParts H bare closed) (guarded ·.2) fuel [([], τ)] []).isSome = true := by
  obtain ⟨l, hl⟩ := reaches_finite (bare := bare) hH hc _ [] τ (Nat.le_refl _) (fine_shut hτ)
  exact walk_ends ⟨l, fun y hy => .inr (hl y hy)⟩

open Classical in
/-- **The rule on types that grow refuses only types without end** (meta.types-without-shape): when
the walk rejects a type of a head that has a shape, that type holds infinitely many types, also
when a declaration with an impl of a guard for every argument holds nothing. -/
theorem rejected_infinite (hH : H.Fine)
    (hc : ∀ h as, closed h = true → guarded (.app h as) = true) {fuel h : Nat} {τ : GTy}
    {p : List Nat} {as : List GTy} (hτ : Fine H 0 τ) (hb : bare h = false)
    (hw : walk (shapeParts H bare closed) (guarded ·.2) fuel [([], τ)] [] =
      some (some (p, .app h as))) :
    ¬∃ l : List GTy, ∀ σ, Holds (shut H closed) (.app h as) σ → σ ∈ l := by
  obtain ⟨⟨x, hx, hr⟩, -, hS⟩ := walk_rejects hw
  rw [List.mem_singleton] at hx
  subst hx
  have hg : Grows (shut H closed) h := by
    simp only [shapeParts, hb] at hS
    split at hS
    · contradiction
    · split at hS
      · assumption
      · cases hS
  have hfine := (holds_of_reaches hc hr).fine (shut_fine hH) (fine_shut hτ)
  exact fun hl => (finite_iff_none_grows (shut_fine hH) hfine).1 hl _ _ .self hg

end Stilt.Staging
