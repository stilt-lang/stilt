import Stilt.Staging.ExactWalk

/-!
# The exact rule, for impls with bounds

`Stilt.Staging.ExactWalk` asks for a class of each type, computed from its symbol and its
arguments' classes, that tells whether it has an impl of a guard. The class here is the traits
that a type has an impl of (`traitClass`), and `mem_class` proves that it is right.

`late_refused` and `late_accepted` are the program that separates the two rules: `Late<i64>` holds
`Wait<List<List<List<i64>>>>`, whose guard's impl asks for a bound that holds only there. The rule
of the Reference refuses it at the fourth `Late`, and the exact rule accepts it. `nested_refused`:
a type whose walk never ends is refused by the exact rule too.
-/

namespace Stilt.Staging

open Recovery.Growth

/-- An impl of a trait without parameters, for a type constructor at the impl's own parameters,
with the traits that each parameter is bounded by (traits.coherence, traits.bounds). -/
structure BoundedImpl where
  trait : Name
  head : Sym
  bounds : List (List Name)

/-- A type has an impl of a trait: the one for its constructor, whose bounds its arguments meet
(traits.implementing-trait). -/
inductive HasImpl (Is : List BoundedImpl) : Ty → Name → Prop
  | mk {τ : Ty} {i : BoundedImpl} : i ∈ Is → i.head = τ.sym →
      (∀ p ∈ i.bounds.zip τ.inner, ∀ B ∈ p.1, HasImpl Is p.2 B) → HasImpl Is τ i.trait

/-! ## The traits that a type implements are a class -/

/-- The lists that leave out elements of a list. -/
def subsets : List Name → List (List Name)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem filter_subsets (p : Name → Bool) : ∀ l : List Name, l.filter p ∈ subsets l
  | [] => List.mem_singleton.2 rfl
  | a :: l => by
    rw [List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, filter_subsets p l, rfl⟩)
    · exact List.mem_append_left _ (filter_subsets p l)

/-- A choice among the traits that the impls are of. -/
abbrev Traits (Is : List BoundedImpl) := { c : List Name // c ∈ subsets (Is.map (·.trait)) }

/-- Whether an impl is for a type of this symbol, whose arguments implement these traits. -/
def BoundedImpl.fits (i : BoundedImpl) (s : Sym) (cs : List (List Name)) : Bool :=
  i.head == s && (i.bounds.zip cs).all fun p => p.1.all (p.2.contains ·)

/-- The traits that a type implements, from its symbol and those that its arguments do. -/
def traitClass (Is : List BoundedImpl) : Classing (Traits Is) where
  all := (subsets (Is.map (·.trait))).attach
  complete := List.mem_attach _
  step s cs := ⟨(Is.map (·.trait)).filter fun B => Is.any fun i => i.trait == B && i.fits s (cs.map (·.1)),
    filter_subsets _ _⟩

variable {Is : List BoundedImpl} {Gs : List Name}

/-- **The class of a type is the traits that it has impls of.** -/
theorem mem_class (τ : Ty) (B : Name) : B ∈ ((traitClass Is).of τ).1 ↔ HasImpl Is τ B := by
  induction τ using Ty.byArgs generalizing B with
  | h τ ih =>
    have hbounds : ∀ i : BoundedImpl, i.fits τ.sym ((τ.inner.map (traitClass Is).of).map (·.1)) = true ↔
        i.head = τ.sym ∧ ∀ p ∈ i.bounds.zip τ.inner, ∀ B ∈ p.1, HasImpl Is p.2 B := by
      intro i
      simp only [BoundedImpl.fits, List.map_map, Bool.and_eq_true, beq_iff_eq, List.zip_map_right,
        List.all_map, List.all_eq_true, Function.comp, Prod.map, id, List.contains_iff_mem]
      refine and_congr_right fun _ => forall₂_congr fun p hp => forall₂_congr fun B _ => ?_
      exact ih p.2 (List.of_mem_zip hp).2 B
    rw [Classing.of, fold_none]
    change B ∈ List.filter _ _ ↔ _
    simp only [List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨-, i, hi, rfl, hf⟩
      obtain ⟨hh, hb⟩ := (hbounds i).1 hf
      exact .mk hi hh hb
    · rintro ⟨hi, hh, hb⟩
      exact ⟨List.mem_map_of_mem hi, _, hi, rfl, (hbounds _).2 ⟨hh, hb⟩⟩

/-- Whether the types of a label have an impl of a guard. -/
def guardLabel (Is : List BoundedImpl) (Gs : List Name) (l : Label (Traits Is)) : Bool :=
  Gs.any (((traitClass Is).step l.1 l.2).1.contains ·)

/-- Whether a type has an impl of a guard. -/
def guardedBy (Is : List BoundedImpl) (Gs : List Name) (τ : Ty) : Bool :=
  guardLabel Is Gs ((traitClass Is).label τ)

theorem guardedBy_iff (τ : Ty) : guardedBy Is Gs τ = true ↔ ∃ G ∈ Gs, HasImpl Is τ G := by
  have h : (traitClass Is).step τ.sym (τ.inner.map (traitClass Is).of) = (traitClass Is).of τ := by
    conv => rhs; rw [Classing.of, fold_none]
    rfl
  simp only [guardedBy, guardLabel, Classing.label, h, List.any_eq_true, List.contains_iff_mem, mem_class]

/-! ## The rule -/

/-- The exact walk from `τ`, with the impls of a program and the guards of a function. -/
noncomputable def _root_.Stilt.Decls.exactWalk (D : Decls) (Is : List BoundedImpl) (Gs : List Name) (τ : Ty) :
    Ty → Option (List Ty) :=
  exactParts (traitClass Is) D (guardLabel Is Gs) (τ.syms ++ D.syms)

/-- **The exact walk ends on every type**, whatever the impls and their bounds. -/
theorem exactWalk_ends (D : Decls) (τ : Ty) :
    ∃ fuel, (walk (D.exactWalk Is Gs τ) (guardedBy Is Gs) fuel [τ] []).isSome = true :=
  exact_ends (fun _ h => List.mem_append_right _ h) (fun _ => rfl) fun _ h => List.mem_append_left _ h

/-- **It accepts the types that the walk with no rule on growth accepts, and no other.** -/
theorem exactWalk_iff (D : Decls) (τ : Ty) :
    (∃ fuel, walk (D.exactWalk Is Gs τ) (guardedBy Is Gs) fuel [τ] [] = some none) ↔
      ∃ fuel, walk D.shapeParts (guardedBy Is Gs) fuel [τ] [] = some none :=
  exact_iff (fun _ h => List.mem_append_right _ h) (fun _ => rfl) fun _ h => List.mem_append_left _ h

/-! ## The program that separates the two rules -/

/-- `type Late<T> = | Here(T) | Later(Wait<T>)` and `type Wait<T> = { rest: Late<List<T>> }`. -/
def lateDecls : Decls :=
  ⟨[⟨"Wait", [("rest", .variant "Late" [.list (.param "T")])], ["T"], []⟩],
    [⟨"Late", [("Here", [.param "T"]), ("Later", [.record "Wait" [.param "T"]])], ["T"], []⟩], [], [], [], [], [], []⟩

/-- `P0` for `i64`, `P1`, `P2` and `P3` each for a list of the one before, and `ToJson` for
`Wait<T: P3>`. -/
def lateImpls : List BoundedImpl :=
  [⟨"P0", Ty.i64.sym, []⟩, ⟨"P1", .list, [["P0"]]⟩, ⟨"P2", .list, [["P1"]]⟩, ⟨"P3", .list, [["P2"]]⟩,
    ⟨"ToJson", .record "Wait" 1, [["P3"]]⟩]

/-- `Late<i64>`. -/
def late : Ty := .variant "Late" [.i64]

/-- **The exact rule accepts `Late<i64>`.** -/
theorem late_accepted :
    ∃ fuel, walk (lateDecls.exactWalk lateImpls ["ToJson"] late) (guardedBy lateImpls ["ToJson"]) fuel [late] [] =
      some none :=
  (exactWalk_iff _ _).2 ⟨20, by decide⟩

/-- The symbols of `Late<i64>` and of its declarations. -/
def lateSyms : List Sym := late.syms ++ lateDecls.syms

/-- The declarations as heads, with the graph of the Reference: no impl of the guard is for every
argument. -/
def lateHeads : Heads := shutHeads oneClass lateDecls (fun _ => false) lateSyms

/-- The heads of `Late` and `Wait`. -/
def lateHead : Nat := headOf oneClass lateSyms late
def waitHead : Nat := headOf oneClass lateSyms (.record "Wait" [.i64])
def listHead : Nat := headOf oneClass lateSyms (.list .i64)

theorem late_fields : lateHeads.fields lateHead = some [.param 0, .app waitHead [.param 0]] := by rfl
theorem wait_fields : lateHeads.fields waitHead = some [.app lateHead [.app listHead [.param 0]]] := by rfl

theorem late_edge : Edge lateHeads false (lateHead, 0) (waitHead, 0) :=
  .same (as := [.param 0]) (by decide) late_fields (by simp) .self rfl
theorem wait_edge : Edge lateHeads true (waitHead, 0) (lateHead, 0) :=
  .grows (as := [.app listHead [.param 0]]) (h := listHead) (bs := [.param 0]) (by decide) wait_fields
    (by simp) .self rfl (.arg (List.mem_singleton.2 rfl) .self)

theorem late_grows : Grows lateHeads lateHead := ⟨0, .step (.edge late_edge) wait_edge⟩
theorem wait_grows : Grows lateHeads waitHead := ⟨0, .step (.edge wait_edge) late_edge⟩

/-- The walk of the Reference from `Late<i64>`. -/
noncomputable def lateWalk : List Nat × Ty → Option (List (List Nat × Ty)) :=
  lateDecls.walkParts (fun _ => false) late

/-- `Late<…>` at `n` lists. -/
def lateAt (n : Nat) : Ty := .variant "Late" [lists n]
def waitAt (n : Nat) : Ty := .record "Wait" [lists n]

theorem lateWalk_late (p : List Nat) (n : Nat) : lateWalk (p, lateAt n) =
    if p.count lateHead < 3 then some [(lateHead :: p, lists n), (lateHead :: p, waitAt n)] else none := by
  have h : Grows (shutHeads oneClass lateDecls (fun _ => false) lateSyms) (headOf oneClass lateSyms (lateAt n)) :=
    late_grows
  change growParts oneClass lateDecls (fun _ => false) lateSyms (p, lateAt n) = _
  have hs : (lateAt n).shape lateDecls = some (.variants "Late" [("Here", [lists n]), ("Later", [waitAt n])]) := by
    rfl
  simp only [growParts, hs, Option.bind_some, ite_eq_left h]
  rfl

theorem lateWalk_wait (p : List Nat) (n : Nat) : lateWalk (p, waitAt n) =
    if p.count waitHead < 3 then some [(waitHead :: p, lateAt (n + 1))] else none := by
  have h : Grows (shutHeads oneClass lateDecls (fun _ => false) lateSyms) (headOf oneClass lateSyms (waitAt n)) :=
    wait_grows
  change growParts oneClass lateDecls (fun _ => false) lateSyms (p, waitAt n) = _
  have hs : (waitAt n).shape lateDecls = some (.record "Wait" [("rest", lateAt (n + 1))]) := by rfl
  simp only [growParts, hs, Option.bind_some, ite_eq_left h]
  rfl

open Classical in
/-- **The rule of the Reference refuses `Late<i64>`** (meta.types-without-shape), at the fourth
`Late`, although a walk without the rule ends one step later. -/
theorem late_refused : ∃ fuel x,
    walk lateWalk (guardedBy lateImpls ["ToJson"] ·.2) fuel [([], late)] [] = some (some x) := by
  obtain ⟨fuel, h⟩ := walk_ends_on_types lateDecls (closed := fun _ => false)
    (guarded := guardedBy lateImpls ["ToJson"]) (by simp) late
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  cases r with
  | some x => exact ⟨fuel, x, hr⟩
  | none =>
    exfalso
    have go : ∀ {p : List Nat} {n : Nat} {x : List Nat × Ty}, guardedBy lateImpls ["ToJson"] (lateAt n) = false →
        guardedBy lateImpls ["ToJson"] (waitAt n) = false → p.count lateHead < 3 →
        (lateHead :: p).count waitHead < 3 →
        Reaches lateWalk (guardedBy lateImpls ["ToJson"] ·.2) (waitHead :: lateHead :: p, lateAt (n + 1)) x →
        Reaches lateWalk (guardedBy lateImpls ["ToJson"] ·.2) (p, lateAt n) x := by
      intro p n x hl hw h₁ h₂ hx
      refine .step hl (by rw [lateWalk_late, ite_eq_left h₁]) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) ?_
      exact .step hw (by rw [lateWalk_wait, ite_eq_left h₂]) (List.mem_singleton.2 rfl) hx
    have hx := (walk_accepts hr).1 _ (go (p := []) (n := 0) (by decide) (by decide) (by decide) (by decide)
      (go (by decide) (by decide) (by decide) (by decide)
        (go (by decide) (by decide) (by decide) (by decide) .refl)))
    rcases hx with hx | hx
    · exact absurd hx (by decide)
    · change (lateWalk _).isSome = true at hx
      rw [lateWalk_late, ite_eq_right (by decide)] at hx
      cases hx

/-- **The exact rule refuses `Nested<i64>`**, whose walk never ends. -/
theorem nested_refused {D : Decls} (h : D.variant? "Nested" = some nestedDecl) :
    ∃ fuel σ, walk (D.exactWalk Is [] (.variant "Nested" [.i64])) (guardedBy Is []) fuel
      [.variant "Nested" [.i64]] [] = some (some σ) := by
  obtain ⟨fuel, he⟩ := exactWalk_ends (Is := Is) (Gs := []) D (.variant "Nested" [.i64])
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 he
  cases r with
  | some σ => exact ⟨fuel, σ, hr⟩
  | none =>
    obtain ⟨n, hn⟩ := (exactWalk_iff (Is := Is) (Gs := []) D _).1 ⟨fuel, hr⟩
    have hg : guardedBy Is [] = fun _ => false := funext fun _ => rfl
    rw [hg, nested_never_ends h n] at hn
    cases hn

end Stilt.Staging
