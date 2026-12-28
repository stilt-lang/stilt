import Stilt.Names.Scope

/-!
# Names that stay when a module gains an item

A package grows by adding items, and versions.change-needed asks only a new minor version
for one. This file gives the exact conditions under which an added item changes no name
that another module already wrote (`add_item_stable`): it must hide no child module of its
name (program.child-modules), and an added type, trait or effect must share no name with a
variant, a constant or another value of the module, whose members a path would then look
up in the type (declarations.name-lookup). Both are needed of an item that the module which
wrote the name may name (`hidden_child_changes`, `shadowed_value_changes`). A private item of
another module needs neither, since a path passes over it: `Stilt.Names.Unseen` has the
theorem, which rests on `add_private_unseen`.

The two conditions differ in how a broken path fails. A function or a macro, the only items
whose names are lowercase as a module's are, turns a path it breaks into an error
(`added_function_never_silent`). A type can make a path mean another item, which checks:
`Stilt.Names.ScopeExamples` has the program.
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

theorem named_seen {is : List (Item α)} {q : Item α → Bool} {s : Space} {x : String}
    {i : Item α} (h : named is s x = some i) (hq : q i = true) :
    named (is.filter q) s x = some i := by
  unfold named at *
  induction is with
  | nil => cases h
  | cons a is ih =>
      cases ha : (a.name == x && a.space == s) with
      | true =>
          simp only [List.find?_cons, ha] at h
          cases h
          rw [List.filter_cons_of_pos hq]
          simp only [List.find?_cons, ha]
      | false =>
          simp only [List.find?_cons, ha] at h
          rw [List.filter_cons]
          split
          · simp only [List.find?_cons, ha]; exact ih h
          · exact ih h

theorem named_unseen {is : List (Item α)} {q : Item α → Bool} {s : Space} {x : String}
    (h : named is s x = none) : named (is.filter q) s x = none :=
  List.find?_eq_none.mpr fun i hi => List.find?_eq_none.mp h i (List.mem_filter.mp hi).1

/-- Where a member follows, a name is read in both namespaces, so it picks something wherever
an item has it. -/
theorem pick_none {is : List (Item α)} {s : Space} {rest : List String} {x : String}
    (hr : rest ≠ []) : pick is s rest x = none ↔ ∀ i ∈ is, i.name ≠ x := by
  have he : rest.isEmpty = false := by simpa using hr
  unfold pick
  rw [ite_eq_right (by simp [he]), Option.or_eq_none_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi e
    have h1 := List.find?_eq_none.mp h1 i hi
    have h2 := List.find?_eq_none.mp h2 i hi
    cases hs : i.space <;> simp [e, hs] at h1 h2
  · intro h
    exact ⟨List.find?_eq_none.mpr fun i hi => by simp [h i hi],
      List.find?_eq_none.mpr fun i hi => by simp [h i hi]⟩

/-- An item of another name changes nothing of what a name picks. -/
theorem pick_append_none {is : List (Item α)} {i : Item α} {s : Space} {rest : List String}
    {x : String} (hx : i.name ≠ x) : pick (is ++ [i]) s rest x = pick is s rest x := by
  unfold pick
  simp [named_append, hx]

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

/-- What `me` may name once `a` declares `i` too: `i` as well, when `me` may name it. -/
theorem seen_withItem (me a : ModName) (look : ModName → List (Item α)) (i : Item α) :
    seen me (withItem look a i) =
      if (i.isPub || a == me) = true then withItem (seen me look) a i else seen me look := by
  funext n
  by_cases hn : n = a
  · subst hn
    cases hv : (i.isPub || n == me) with
    | true => simp only [seen, withItem, ite_true, List.filter_append]; simp [hv]
    | false =>
        simp only [seen, withItem, ite_true, List.filter_append, Bool.false_eq_true, ite_false]
        simp [hv]
  · split <;> simp [seen, withItem, hn]

/-- A private item that another module gains changes nothing of what `me` may name
(program.visibility, versions.outside-api). -/
theorem add_private_unseen {look : ModName → List (Item α)} {me a : ModName} {i : Item α}
    (hi : i.isPub = false) (ha : a ≠ me) :
    seen me (withItem look a i) = seen me look := by
  rw [seen_withItem, ite_eq_right (by simp [hi, ha])]

/-- What a name picks among what `me` may name, it picks once a module has another item that
takes no value's members. -/
theorem seen_some {look : ModName → List (Item α)} {me a n : ModName} {i j : Item α}
    (ht : TakesNone look a i) {s : Space} {p : List String} {x : String}
    (hp : pick (seen me look n) s p x = some j) :
    pick (seen me (withItem look a i) n) s p x = some j := by
  rw [seen_withItem]
  split
  · exact withItem_some (fun hs k hk => ht hs k (List.mem_filter.mp hk).1) hp
  · exact hp

/-- And it picks nothing new, when it isn't the item's name in the item's module. -/
theorem seen_none {look : ModName → List (Item α)} {me a n : ModName} {i : Item α}
    {s : Space} {p : List String} {x : String} (ne : ¬(n = a ∧ i.name = x))
    (hp : pick (seen me look n) s p x = none) :
    pick (seen me (withItem look a i) n) s p x = none := by
  rw [seen_withItem]
  split
  · unfold withItem
    split
    · next e => rw [pick_append_none fun e' => ne ⟨e, e'⟩]; exact hp
    · exact hp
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
      cases hp : pick (seen me look n) s p x with
      | some j => rw [seen_some ht hp]
      | none =>
          rw [hp] at h
          have ne : isNs (n ++ [x]) = true → ¬(n = a ∧ i.name = x) := fun hn ⟨e, e'⟩ => by
            rw [e, ← e', hc] at hn; exact absurd hn (by simp)
          dsimp only at h ⊢
          by_cases hr : p ≠ [] ∧ isNs (n ++ [x]) = true
          · rw [ite_eq_left hr] at h ⊢
            rw [seen_none (ne hr.2) hp]
            dsimp only
            rw [ite_eq_left hr]
            exact walk_withItem hc ht h
          · rw [ite_eq_right hr] at h
            cases hk : pick (look n) s p x with
            | some k => simp [hk, Meaning.good] at h
            | none =>
                cases ha : (look n).any (·.name == x) with
                | true => simp [hk, ha, Meaning.good] at h
                | false =>
                    cases hn : isNs (n ++ [x]) with
                    | false => simp [hk, ha, hn, Meaning.good] at h
                    | true =>
                        have he : p = [] := Decidable.byContradiction fun he => hr ⟨he, hn⟩
                        subst he
                        obtain ⟨hp', ha'⟩ := withItem_none (ne hn) hk ha
                        rw [seen_none (ne hn) hp]
                        simp [hp', ha']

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

/-- `HidesNone` is needed: an item that the module `me` may name, of the name of a child
module, takes the paths of `me` that went on into the child, and stops them where it has no
members (program.child-modules). -/
theorem hidden_child_changes {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me a : ModName} {s : Space} {i : Item α} (hns : isNs (a ++ [i.name]) = true)
    (hnew : ∀ j ∈ look a, j.name ≠ i.name) (hv : (i.isPub || a == me) = true)
    {y : String} {rest : List String} :
    walk look isNs me s a (i.name :: y :: rest) =
        walk look isNs me s (a ++ [i.name]) (y :: rest) ∧
      walk (withItem look a i) isNs me s a (i.name :: y :: rest) =
        ofItem me a i (y :: rest) := by
  have hr : y :: rest ≠ [] := by simp
  have none_ : ∀ s', named (seen me look a) s' i.name = none := fun s' =>
    List.find?_eq_none.mpr fun j hj => by simp [hnew j (List.mem_filter.mp hj).1]
  constructor
  · have : pick (seen me look a) s (y :: rest) i.name = none :=
      (pick_none hr).mpr fun j hj => hnew j (List.mem_filter.mp hj).1
    conv => lhs; unfold walk
    rw [this]
    dsimp only
    rw [ite_eq_left ⟨hr, hns⟩]
  · have : pick (seen me (withItem look a i) a) s (y :: rest) i.name = some i := by
      rw [seen_withItem, ite_eq_left hv]
      cases hs : i.space <;> simp [pick, withItem, named_append, none_, hs]
    unfold walk
    rw [this]

/-- `TakesNone` is needed: a type of the name of a constant or a variant takes the paths to
the members of its value, so `a.Origin.x`, a field of the constant `Origin`, becomes a
member of the type `Origin` (declarations.name-lookup). -/
theorem shadowed_value_changes {look : ModName → List (Item α)} {isNs : ModName → Bool}
    {me a : ModName} {s : Space} {i j : Item α} (hi : i.space = .type)
    (hj : named (look a) .value i.name = some j) (hnew : named (look a) .type i.name = none)
    (hv : (i.isPub || a == me) = true) (hw : (j.isPub || a == me) = true) (y : String) :
    walk look isNs me s a [i.name, y] = ofItem me a j [y] ∧
      walk (withItem look a i) isNs me s a [i.name, y] = ofItem me a i [y] := by
  have h1 : named (seen me look a) .type i.name = none := named_unseen hnew
  have h2 : named (seen me look a) .value i.name = some j := named_seen hj hw
  constructor
  · have : pick (seen me look a) s [y] i.name = some j := by simp [pick, h1, h2]
    unfold walk
    rw [this]
  · have : pick (seen me (withItem look a i) a) s [y] i.name = some i := by
      rw [seen_withItem, ite_eq_left hv]
      simp [pick, withItem, named_append, h1, hi]
    unfold walk
    rw [this]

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
      have ht : TakesNone look a i := fun e => absurd (hv ▸ e) (by simp)
      unfold walk at e ⊢
      cases hk : pick (seen me look n) s p x with
      | some k => rw [seen_some ht hk]; rw [hk] at e; exact .inl e
      | none =>
          rw [hk] at e
          dsimp only at e
          by_cases hr : p ≠ [] ∧ isNs (n ++ [x]) = true
          · rw [ite_eq_left hr] at e
            cases hk' : pick (seen me (withItem look a i) n) s p x with
            | none =>
                dsimp only
                rw [ite_eq_left hr]
                exact added_function_never_silent hi e
            | some k =>
                right
                obtain ⟨hm, hx⟩ := pick_mem hk'
                have old := (pick_none hr.1).mp hk
                have : k = i := by
                  rw [seen_withItem] at hm
                  split at hm
                  · unfold withItem at hm
                    split at hm
                    · rcases List.mem_append.mp hm with hm | hm
                      · exact absurd hx (old k hm)
                      · simpa using hm
                    · exact absurd hx (old k hm)
                  · exact absurd hx (old k hm)
                dsimp only
                rw [this]
                simp only [ofItem, hi]
                split
                · rfl
                · simp [hr.1, Meaning.good]
          · rw [ite_eq_right hr] at e
            repeat' split at e
            all_goals cases e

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
        have hp : ∀ s, pick (seen me look n) s p x = none := by simp [seen, hnew, pick, named]
        have hq : pick ([] : List (Item α)) s p x = none := by simp [pick, named]
        rw [hp] at h ⊢
        by_cases hn : isNs (n ++ [x]) = true
        case neg => simp [hq, hnew, hn, Meaning.good] at h
        case pos =>
            have no : ∀ i ∈ is, i.name ≠ x := fun i hi e => by
              have := hc i hi; rw [e, hn] at this; exact absurd this (by simp)
            have none_ : ∀ q : Item α → Bool, ∀ s', named (is.filter q) s' x = none :=
              fun q s' => List.find?_eq_none.mpr fun j hj => by
                simp [no j (List.mem_filter.mp hj).1]
            have none' : ∀ s', named is s' x = none := fun s' =>
              List.find?_eq_none.mpr fun j hj => by simp [no j hj]
            have ha : is.any (·.name == x) = false := by simpa using fun j hj => no j hj
            have h1 : pick (seen me (fun m => if m = n then is else look m) n) s p x = none := by
              simp [seen, pick, none_]
            have h2 : pick is s p x = none := by simp [pick, none']
            rw [h1]
            dsimp only at h ⊢
            by_cases hr : p = []
            · subst hr; simp [hq, hnew, h2, ha, hn, hns _ hn]
            · have old : p ≠ [] ∧ isNs (n ++ [x]) = true := ⟨hr, hn⟩
              have new : p ≠ [] ∧ isNs' (n ++ [x]) = true := ⟨hr, hns _ hn⟩
              rw [ite_eq_left old] at h ⊢
              rw [ite_eq_left new]
              exact add_module_stable hnew hns hc h
      · have hs : seen me (fun m => if m = b then is else look m) n = seen me look n := by
          simp [seen, e]
        rw [hs]
        simp only [e, ite_false]
        cases hp : pick (seen me look n) s p x with
        | some j => rfl
        | none =>
            rw [hp] at h
            dsimp only at h ⊢
            by_cases hr : p ≠ [] ∧ isNs (n ++ [x]) = true
            · have new : p ≠ [] ∧ isNs' (n ++ [x]) = true := ⟨hr.1, hns _ hr.2⟩
              rw [ite_eq_left hr] at h ⊢
              rw [ite_eq_left new]
              exact add_module_stable hnew hns hc h
            · rw [ite_eq_right hr] at h ⊢
              cases hk : pick (look n) s p x with
              | some k => simp [hk, Meaning.good] at h
              | none =>
                  cases ha : (look n).any (·.name == x) with
                  | true => simp [hk, ha, Meaning.good] at h
                  | false =>
                      cases hn : isNs (n ++ [x]) with
                      | false => simp [hk, ha, hn, Meaning.good] at h
                      | true =>
                          have he : p = [] := Decidable.byContradiction fun he => hr ⟨he, hn⟩
                          subst he
                          simp [hns _ hn]

end Stilt.Names
