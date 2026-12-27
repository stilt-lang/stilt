import Stilt.Names.Scope

/-!
# Names that stay when a module gains an item

A package grows by adding items, and versions.change-needed asks only a new minor version
for one. This file gives the exact conditions under which an added item changes no name
that another module already wrote (`add_item_stable`): it must hide no child module of its
name (program.child-modules), and an added type, trait or effect must share no name with a
variant, a constant or another value of the module, whose members a path would then look
up in the type (declarations.name-lookup). Both are needed (`hidden_child_changes`,
`shadowed_value_changes`), and neither depends on whether the item is `pub`.

They differ in how a broken path fails. A function or a macro, the only items whose names
are lowercase as a module's are, turns a path it breaks into an error
(`added_function_never_silent`). A type can make a path mean another item, which checks:
`Stilt.Names.ScopeExamples` has the program.

`add_private_unseen` proves that the first problem goes away for private items if a path
looks only at the items that its module may name.
-/

namespace Stilt.Names

variable {α : Type}

/-- What `look` gives once the module `a` also declares `i`, last in its file. -/
def withItem (look : ModName → List (Item α)) (a : ModName) (i : Item α) :
    ModName → List (Item α) :=
  fun n => if n = a then look n ++ [i] else look n

/-- `i` hides no child module of `a`: there is no namespace of its name
(program.child-modules). -/
def HidesNone (isNs : ModName → Bool) (a : ModName) (i : Item α) : Prop :=
  isNs (a ++ [i.name]) = false

/-- `i` takes no value's members: an item of the type namespace has the name of no item of
the value namespace of its module (declarations.name-lookup). -/
def TakesNone (look : ModName → List (Item α)) (a : ModName) (i : Item α) : Prop :=
  i.space = .type → ∀ j ∈ look a, j.space = .value → j.name ≠ i.name

theorem named_append (is : List (Item α)) (i : Item α) (s : Space) (x : String) :
    named (is ++ [i]) s x =
      (named is s x).or (if i.name = x ∧ i.space = s then some i else none) := by
  unfold named
  rw [List.find?_append]
  congr 1
  by_cases h : i.name = x ∧ i.space = s
  · simp [h]
  · rw [ite_eq_right h, List.find?_cons_of_neg (by simpa using h)]; rfl

/-- What a name picks in a module is what it picks once the module has another item, when
that item takes no value's members. -/
theorem pick_append {is : List (Item α)} {i j : Item α} {s : Space} {rest : List String}
    {x : String} (ht : i.space = .type → ∀ k ∈ is, k.space = .value → k.name ≠ i.name)
    (h : pick is s rest x = some j) : pick (is ++ [i]) s rest x = some j := by
  unfold pick at h ⊢
  split at h
  · next hr => rw [ite_eq_left hr, named_append, h]; rfl
  · next hr =>
      rw [ite_eq_right hr, named_append, named_append]
      cases hT : named is .type x with
      | some k => rw [hT] at h; simpa using h
      | none =>
          rw [hT, Option.none_or] at h
          obtain ⟨hj, hx, hs⟩ := named_mem h
          rw [h, Option.none_or, ite_eq_right]
          · rfl
          · exact fun ⟨hn, hty⟩ => ht hty j hj hs (hx.trans hn.symm)

/-- An item of another module or of another name picks nothing new. -/
theorem withItem_none {look : ModName → List (Item α)} {a n : ModName} {i : Item α}
    {s : Space} {p : List String} {x : String} (ne : ¬(n = a ∧ i.name = x))
    (hp : pick (look n) s p x = none) (ha : (look n).any (·.name == x) = false) :
    pick (withItem look a i n) s p x = none ∧
      (withItem look a i n).any (·.name == x) = false := by
  unfold withItem
  split
  · next e =>
      have hx : i.name ≠ x := fun e' => ne ⟨e, e'⟩
      refine ⟨?_, by simpa [hx] using ha⟩
      unfold pick at hp ⊢
      split at hp
      · next hr => rw [ite_eq_left hr, named_append, hp]; simp [hx]
      · next hr =>
          rw [ite_eq_right hr, named_append, named_append]
          obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp hp
          rw [h1, h2]; simp [hx]
  · exact ⟨hp, ha⟩

/-- An item that takes no value's members leaves what a name picks. -/
theorem withItem_some {look : ModName → List (Item α)} {a n : ModName} {i j : Item α}
    (ht : TakesNone look a i) {s : Space} {p : List String} {x : String}
    (hp : pick (look n) s p x = some j) : pick (withItem look a i n) s p x = some j := by
  unfold withItem
  split
  · next e => subst e; exact pick_append ht hp
  · exact hp

/-- A path that names something from a namespace names it still once a module has another
item, when that item hides no child module and takes no value's members. -/
theorem walk_withItem {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me a : ModName} {s : Space} {i : Item α} (hc : HidesNone isNs a i)
    (ht : TakesNone look a i) :
    ∀ {p : List String} {n : ModName}, (walk look isNs me s n p).good = true →
      walk (withItem look a i) isNs me s n p = walk look isNs me s n p
  | [], _, _ => rfl
  | x :: p, n, h => by
      unfold walk at h ⊢
      cases hp : pick (look n) s p x with
      | some j => rw [withItem_some ht hp]
      | none =>
          rw [hp] at h
          cases ha : (look n).any (·.name == x) with
          | true => simp [ha, Meaning.good] at h
          | false =>
              cases hn : isNs (n ++ [x]) with
              | false => simp [ha, hn, Meaning.good] at h
              | true =>
                  have ne : ¬(n = a ∧ i.name = x) := fun ⟨e, e'⟩ => by
                    rw [e, ← e', hc] at hn; exact absurd hn (by simp)
                  obtain ⟨hp', ha'⟩ := withItem_none ne hp ha
                  simp only [ha, hn, ite_true, ite_false, Bool.false_eq_true] at h ⊢
                  simp only [hp', ha', ite_false, Bool.false_eq_true]
                  exact walk_withItem hc ht h

/-! ## Programs -/

/-- The program once its module `a` declares `i`, last in its file. -/
def Modules.addItem (P : Modules α) (a : ModName) (i : Item α) : Modules α :=
  P.map fun m => if m.name = a then { m with items := m.items ++ [i] } else m

theorem addItem_items (P : Modules α) (a : ModName) (i : Item α)
    (ha : ∃ m ∈ P, m.name = a) : (P.addItem a i).items = withItem P.items a i := by
  funext n
  have hf : (P.addItem a i).find? (·.name == n) =
      (P.find? (·.name == n)).map
        (fun m => if m.name = a then { m with items := m.items ++ [i] } else m) := by
    unfold Modules.addItem
    rw [List.find?_map]
    congr 2
    funext m
    simp only [Function.comp]
    split <;> rfl
  unfold Modules.items withItem
  rw [hf]
  cases h : P.find? (·.name == n) with
  | none =>
      have hne : n ≠ a := fun e => by
        obtain ⟨m, hm, hma⟩ := ha
        exact List.find?_eq_none.mp h m hm (by simp [hma, e])
      simp [hne, h]
  | some m =>
      have hm : m.name = n := by simpa using List.find?_some h
      by_cases e : n = a
      · subst e; simp [hm, h]
      · simp [hm, e, h]

theorem addItem_isNamespace (P : Modules α) (a : ModName) (i : Item α) :
    (P.addItem a i).isNamespace = P.isNamespace := by
  funext n
  unfold Modules.isNamespace Modules.addItem
  rw [List.any_map]
  congr 1
  funext m
  simp only [Function.comp]
  split <;> rfl

/-- Adding an item to a module changes no name that another module's code already names:
each path that names something in `m` names it still, when the item hides no child module
of its name (program.child-modules) and takes no value's members (declarations.name-lookup).
So the names of accepted programs stay when a module of `std` gains an item under these
conditions, since the prelude, which every module reads, never gains one
(versions.programs-kept). -/
theorem add_item_stable {P : Modules α} {m : Module α} {a : ModName} {i : Item α}
    (ha : ∃ m' ∈ P, m'.name = a) (hp : a ≠ prelude)
    (hc : HidesNone P.isNamespace a i) (ht : TakesNone P.items a i)
    {locals : List String} {s : Space} {p : List String}
    (h : (resolve P m locals s p).good = true) :
    resolve (P.addItem a i) m locals s p = resolve P m locals s p := by
  have hpre : (P.addItem a i).items prelude = P.items prelude := by
    rw [addItem_items P a i ha]; simp [withItem, Ne.symm hp]
  have htop : ∀ s x, top (P.addItem a i) m locals s x = top P m locals s x := by
    intro s x; simp only [top, hpre]
  cases p with
  | nil => rfl
  | cons x r =>
      have hfirst : first (P.addItem a i) m locals s r x = first P m locals s r x := by
        simp only [first, htop]
      simp only [resolve] at h ⊢
      rw [hfirst]
      split at h
      · rfl
      · rfl
      · next n e =>
          rw [addItem_items P a i ha, addItem_isNamespace]
          exact walk_withItem hc ht h
      · rfl

/-- `HidesNone` is needed: an item of the name of a child module changes what that name
means, whatever the item is and whether it is `pub` (program.child-modules). -/
theorem hidden_child_changes {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me a : ModName} {i : Item α} (hns : isNs (a ++ [i.name]) = true)
    (hnew : ∀ j ∈ look a, j.name ≠ i.name) :
    walk look isNs me i.space a [i.name] = .ns (a ++ [i.name]) ∧
      walk (withItem look a i) isNs me i.space a [i.name] = ofItem me a i [] := by
  have none_ : ∀ s, named (look a) s i.name = none := fun s =>
    List.find?_eq_none.mpr fun j hj => by simp [hnew j hj]
  constructor
  · have : (look a).any (·.name == i.name) = false := by
      simpa using fun j hj => hnew j hj
    simp [walk, pick, none_, this, hns]
  · simp [walk, pick, withItem, named_append, none_]

/-- `TakesNone` is needed: a type of the name of a constant or a variant takes the paths to
the members of its value, so `a.Origin.x`, a field of the constant `Origin`, becomes a
member of the type `Origin` (declarations.name-lookup). -/
theorem shadowed_value_changes {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me a : ModName} {s : Space} {i j : Item α} (hi : i.space = .type)
    (hj : named (look a) .value i.name = some j) (hnew : named (look a) .type i.name = none)
    (y : String) :
    walk look isNs me s a [i.name, y] = ofItem me a j [y] ∧
      walk (withItem look a i) isNs me s a [i.name, y] = ofItem me a i [y] := by
  constructor
  · simp [walk, pick, hnew, hj]
  · simp [walk, pick, withItem, named_append, hnew, hi]

/-- An added function or macro never makes a path that named an item name another one: the
path keeps its meaning, or is an error. A module's name is a lowercase identifier, as
theirs are and no other item's is, so no added item hides a child module without an
error (program.child-modules, versions.minor-changes-that-break). -/
theorem added_function_never_silent {look : ModName → List (Item α)}
    {isNs : ModName → Bool} {me a h : ModName} {s : Space} {i j : Item α}
    (hi : i.kind.hasMembers = false) :
    ∀ {p rest : List String} {n : ModName}, walk look isNs me s n p = .item h j rest →
      walk (withItem look a i) isNs me s n p = .item h j rest ∨
        (walk (withItem look a i) isNs me s n p).good = false
  | [], _, _, e => by simp [walk] at e
  | x :: p, rest, n, e => by
      have hv : i.space = .value := by
        revert hi; unfold Item.space; cases i.kind <;> simp [Kind.hasMembers, Kind.space]
      unfold walk at e ⊢
      cases hk : pick (look n) s p x with
      | some k =>
          rw [withItem_some (fun e => absurd (hv ▸ e) (by simp)) hk]
          rw [hk] at e; exact .inl e
      | none =>
          rw [hk] at e
          cases ha : (look n).any (·.name == x) with
          | true => simp [ha] at e
          | false =>
              cases hn : isNs (n ++ [x]) with
              | false => simp [ha, hn] at e
              | true =>
                  simp only [ha, hn, ite_true, ite_false, Bool.false_eq_true] at e
                  by_cases ne : n = a ∧ i.name = x
                  · right
                    cases p with
                    | nil => simp [walk] at e
                    | cons y p =>
                        have hk' : pick (withItem look a i n) s (y :: p) x = some i := by
                          unfold pick at hk ⊢
                          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at hk ⊢
                          obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp hk
                          simp [withItem, ne.1 ▸ h1, ne.1 ▸ h2, named_append, ne, hv]
                        rw [hk']
                        simp only [ofItem, hi]
                        split
                        · rfl
                        · simp [Meaning.good]
                  · obtain ⟨hp', ha'⟩ := withItem_none ne hk ha
                    simp only [hp', ha', ite_false, Bool.false_eq_true]
                    exact added_function_never_silent hi e

/-! ## Whole modules -/

/-- What a path from a namespace names stays when a program gains a module `b`, when no item
of `b` hides a namespace that was there. The items of another module win over `b`, as they
win over every child module (program.child-modules). -/
theorem add_module_stable {look : ModName → List (Item α)} {isNs isNs' : ModName → Bool}
    {me b : ModName} {s : Space} {is : List (Item α)} (hnew : look b = [])
    (hns : ∀ n, isNs n = true → isNs' n = true)
    (hc : ∀ i ∈ is, isNs (b ++ [i.name]) = false) :
    ∀ {p : List String} {n : ModName}, (walk look isNs me s n p).good = true →
      walk (fun n => if n = b then is else look n) isNs' me s n p =
        walk look isNs me s n p
  | [], _, _ => rfl
  | x :: p, n, h => by
      unfold walk at h ⊢
      by_cases e : n = b
      · subst e
        have hp : pick (look n) s p x = none := by simp [hnew, pick, named]
        rw [hp] at h ⊢
        cases hn : isNs (n ++ [x]) with
        | false => simp [hnew, hn, Meaning.good] at h
        | true =>
            have no : ∀ i ∈ is, i.name ≠ x := fun i hi e => by
              have := hc i hi; rw [e, hn] at this; exact absurd this (by simp)
            have none_ : ∀ s', named is s' x = none := fun s' =>
              List.find?_eq_none.mpr fun j hj => by simp [no j hj]
            have ha : is.any (·.name == x) = false := by simpa using fun j hj => no j hj
            have hp' : pick is s p x = none := by simp [pick, none_]
            simp only [hnew, List.any_nil, hn, ite_true, ite_false, Bool.false_eq_true]
              at h ⊢
            simp only [hp', ha, hns _ hn, ite_true, ite_false, Bool.false_eq_true]
            exact add_module_stable hnew hns hc h
      · simp only [e, ite_false]
        cases hp : pick (look n) s p x with
        | some j => rfl
        | none =>
            rw [hp] at h
            cases ha : (look n).any (·.name == x) with
            | true => simp [ha, Meaning.good] at h
            | false =>
                cases hn : isNs (n ++ [x]) with
                | false => simp [ha, hn, Meaning.good] at h
                | true =>
                    simp only [ha, hn, ite_true, ite_false, Bool.false_eq_true] at h
                    simp only [hns _ hn, ite_true, ite_false, Bool.false_eq_true]
                    exact add_module_stable hnew hns hc h

/-! ## Private items -/

/-- What the module `me` may name of each module: its own items, and the `pub` ones of the
others (program.visibility). -/
def seen (me : ModName) (look : ModName → List (Item α)) : ModName → List (Item α) :=
  fun n => (look n).filter fun i => i.isPub || n == me

/-- If a path looked only at the items that its module may name, a private item that another
module gains would change no name, without any condition. The Reference's rule looks at every
item, so a private item hides a child module too (`hidden_child_changes`), though it is no
part of a package's API (versions.outside-api). -/
theorem add_private_unseen {look : ModName → List (Item α)} {me a : ModName} {i : Item α}
    (hi : i.isPub = false) (ha : a ≠ me) :
    seen me (withItem look a i) = seen me look := by
  funext n
  unfold seen withItem
  split
  · next e => subst e; simp [hi, ha]
  · rfl

end Stilt.Names
