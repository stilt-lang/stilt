import Stilt.Names.Releases

/-!
# No version changes what a caller's code means

A version that needs no new major version may break a caller all the same: `compatible` has
conditions, and `Stilt.Names.Breaks` shows a version that fails each. This file proves what is left
without them (versions.minor-changes-that-break): each path, call and query of the caller means what
it did, or is an error (`same_meaning`). So a dependent fails at its check, and never runs something
else. That is why a type added beside a constant of its name, a method added beside a field and a
`shape` without `self` need a new major version: each would take a name silently
(versions.change-needed).
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S] [Signature S]

/-! ## What a gained function takes -/

/-- A `pub` function that a type gains from an inherent impl takes over nothing. -/
theorem gained_member {A B : Package S} (h : A.api.change B.api ≠ .major)
    {ty : ModName × String} {m : String} {i : Item (Decl S)} {s : S} {f : Facts}
    (hn : A.NoneSeen ty m) (hk : A.api.names ty = true)
    (hi : named (B.membersOf ty) .value m = some i) (hp : i.isPub = true)
    (hty : B.seesType ty = true) (hd : i.decl = .fn s f) :
    B.api.takenBy ty (m, Signature.takesSelf s) = false := by
  refine (Api.takes_functions (a := .member ty.1 ty.2 m) rfl).mp ((Api.keeps_iff.mp h).2.1 _) hk
    _ ?_ ?_
  · simp [Package.api, Package.entry, hty, hi, Package.entryOf, hp, hd, Entry.functions]
  · have : A.api.entry (.member ty.1 ty.2 m) = none := by
      simp only [Package.api, Package.entry]
      split
      · next hs =>
          cases hj : named (A.membersOf (ty.1, ty.2)) .value m with
          | none => rfl
          | some j =>
              have := hn j hj
              rw [show A.seesType ty = true from hs, Bool.and_true] at this
              simp [Package.entryOf, this]
      · rfl
    simp [this, Entry.functions]

/-- Nor does a function that it gains from an impl of a trait, a new impl or one that was there. -/
theorem gained_by_impl {A B : Package S} (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    {l : Impl S} (hl : l ∈ B.impls) (hk : A.api.names l.type = true) {m : String}
    (hm : m ∈ l.entry.methods.map (·.1))
    (hno : ∀ k ∈ A.impls, k.trait = l.trait → k.type = l.type →
      m ∉ k.entry.methods.map (·.1)) :
    B.api.takenBy l.type (m, !l.entry.plain.contains m) = false := by
  refine (Api.takes_functions (a := .impl l.trait l.type) rfl).mp ((Api.keeps_iff.mp h).2.1 _) hk
    _ ?_ ?_
  · rw [show B.api.entry (.impl l.trait l.type) = some (.impl l.entry) from hB.impl_entry hl]
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  · intro g hg he
    cases hA : A.api.entry (.impl l.trait l.type) with
    | none => rw [hA] at hg; simp [Entry.functions] at hg
    | some e =>
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hA
        have hkt := List.find?_some hk
        simp only [decide_eq_true_eq] at hkt
        rw [hA] at hg
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hg
        exact hno k (List.mem_of_find?_eq_some hk) hkt.1 hkt.2 (List.mem_map.mpr ⟨n, hn, he⟩)

/-! ## Calls -/

/-- **A call that runs something runs what it did** (traits.method-resolution), when no function of
the type clashes with an impl that the caller or another package writes for it, which is an error
there (traits.name-clashes). -/
theorem call_same {A B : Package S} (hA : A.Ok) (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    {own : List OwnImpl} {scope : List (ModName × String)} {ty : ModName × String} {m : String}
    (ho : ∀ o ∈ own, B.NoneSeen o.type o.method) {c c' : Callee}
    (hc : Calls A own scope ty m c) (hc' : Calls B own scope ty m c') : c' = c := by
  have forth : ∀ t, A.gives own scope ty m t → B.gives own scope ty m t := by
    rintro t ⟨hs, ⟨k, hk, ht, hty, hm⟩ | ho⟩
    · obtain ⟨l, hl, hlt, hly, hk'⟩ := impl_kept hA h hk
      obtain ⟨⟨m', f⟩, hf, rfl⟩ := List.mem_map.mp hm
      obtain ⟨g, hg, _⟩ := ImplEntry.methods_keep hk' (hB.implMethods l hl) hf
      exact ⟨hs, .inl ⟨l, hl, hlt.trans ht, hly.trans hty, List.mem_map.mpr ⟨_, hg, rfl⟩⟩⟩
    · exact ⟨hs, .inr ho⟩
  have seen : ∀ {i : Item (Decl S)}, B.NoneSeen ty m →
      named (B.membersOf ty) .value m = some i → i.isPub = true → B.seesType ty = true → False :=
    fun hn hi hp hs => by have := hn _ hi; simp [hp, hs] at this
  cases hc with
  | inherent hi hp hty _ _ =>
      obtain ⟨hty', j, hj, hjp, _⟩ := member_kept h hty hi hp
      cases hc' with
      | inherent => rfl
      | impl hn _ _ _ => exact (seen hn hj hjp hty').elim
      | field hn _ _ => exact (seen hn hj hjp hty').elim
  | @impl t _ hg _ _ =>
      have hg' := forth t hg
      have hn : B.NoneSeen ty m := by
        rcases hg'.2 with ⟨l, hl, _, hly, hm⟩ | hm
        · exact hly ▸ hB.apart l hl m hm
        · exact ho _ hm
      cases hc' with
      | inherent hi hp hty _ _ => exact (seen hn hi hp hty).elim
      | impl _ _ hone _ => rw [hone t hg']
      | field _ hno _ => exact (hno t hg').elim
  | field hn hno hm =>
      have hk := callable_named hm
      have hm' : m ∈ B.api.callable ty := callable_kept h hk ▸ hm
      cases hc' with
      | inherent hi hp hty hd hs =>
          have := gained_member h hn hk hi hp hty hd
          simp [Api.takenBy, hs, hm'] at this
      | @impl t _ hg _ hself =>
          obtain ⟨hs, ⟨l, hl, hlt, hly, hlm⟩ | hg⟩ := hg
          · have := gained_by_impl hB h hl (hly ▸ hk) hlm fun k hk' hkt hky hkm =>
              hno t ⟨hs, .inl ⟨k, hk', hkt.trans hlt, hky.trans hly, hkm⟩⟩
            rw [hself l hl hlt hly, hly] at this
            simp [Api.takenBy, hm'] at this
          · exact (hno t ⟨hs, .inr hg⟩).elim
      | field => rfl

/-! ## Paths -/

omit [DecidableEq S] in
/-- An item with members hides no child module, since a module's name is lowercase
(program.module-names). -/
theorem no_members {A B : Package S} (hA : A.Ok) (hB : B.Ok) {n : ModName} {k : Item (Decl S)}
    (hk : k ∈ B.modules.items n) (hn : A.modules.isNamespace (n ++ [k.name]) = true) :
    k.kind.hasMembers = false := by
  cases hm : k.kind.hasMembers with
  | false => rfl
  | true =>
      obtain ⟨m, hmA, hp⟩ := List.any_eq_true.mp hn
      have := List.all_eq_true.mp (hA.segments m hmA).2 k.name
        ((List.isPrefixOf_iff_prefix.mp hp).subset (by simp))
      rw [hB.cased n k hk hm] at this
      cases this

/-- **A path that names an item names the one that it did** (declarations.name-lookup,
program.child-modules): the item of the same name and kind, in the same module, with the same names
after it. -/
theorem path_same {A B : Package S} (hA : A.Ok) (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    {s : Space} {home home' : ModName} {i j : Item (Decl S)} {rest rest' : List String}
    (hp : i.isPub = true) : ∀ {p : List String} {n : ModName},
      walk A.modules.items A.modules.isNamespace outside s n p = .item home i rest →
      walk B.modules.items B.modules.isNamespace outside s n p = .item home' j rest' →
      home' = home ∧ j.name = i.name ∧ j.kind = i.kind ∧ rest' = rest
  | [], _, e, _ => by simp [walk] at e
  | x :: p, n, e, e' => by
      unfold walk at e e'
      cases hk : pick (seen outside A.modules.items n) s p x with
      | some k =>
          rw [hk] at e
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e
          obtain ⟨s', l, hiA, hiB, hpick, _, hkind, _⟩ := pick_kept hA hB h hk hp fun hr => by
            simp only [ofItem, hp] at e
            split at e
            · simp at e
            · split at e
              · simp at e
              · next hw => simpa [hr] using hw
          rw [hpick] at e'
          obtain ⟨rfl, rfl, rfl⟩ := ofItem_item e'
          exact ⟨rfl, (named_mem hiB).2.1.trans (named_mem hiA).2.1.symm, hkind, rfl⟩
      | none =>
          rw [hk] at e
          dsimp only at e
          split at e
          · next hr =>
              cases hb : pick (seen outside B.modules.items n) s p x with
              | none =>
                  rw [hb] at e'
                  dsimp only at e'
                  rw [ite_eq_left ⟨hr.1, namespace_kept h hr.2⟩] at e'
                  exact path_same hA hB h hp e e'
              | some k =>
                  rw [hb] at e'
                  obtain ⟨hks, hkx⟩ := pick_mem hb
                  have := no_members hA hB (List.mem_filter.mp hks).1 (hkx ▸ hr.2)
                  simp only [ofItem, this] at e'
                  split at e'
                  · cases e'
                  · rw [ite_eq_left ⟨hr.1, trivial⟩] at e'; cases e'
          · repeat' split at e
            all_goals cases e

/-! ## The caller -/

/-- Whether `T.m()` names a function of the type `T`, one without `self`, its own or a trait's
(traits.functions-without-self). -/
def Package.Plain (Q : Package S) (ty : ModName × String) (m : String) : Prop :=
  (∃ i s f, named (Q.membersOf ty) .value m = some i ∧ i.isPub = true ∧ Q.seesType ty = true ∧
    i.decl = .fn s f ∧ Signature.takesSelf s = false) ∨
  ∃ k ∈ Q.impls, k.type = ty ∧ k.entry.plain.contains m = true

/-- `T.shape()` or `T.name()` of `std.meta` names no function that a version adds: the type gains
none without `self`. One with `self` lacks an argument there, which is an error
(meta.shape-and-name). -/
theorem query_same {A B : Package S} (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    {own : List OwnImpl} {ty : ModName × String} {m : String} (hq : Queries A own ty m) :
    ¬B.Plain ty m := by
  have taken : B.api.takenBy ty (m, false) = true := by
    rcases hq.query with rfl | rfl <;> rfl
  rintro (⟨i, s, f, hi, hp, hty, hd, hs⟩ | ⟨l, hl, rfl, hm⟩)
  · have := gained_member h hq.inherent hq.known hi hp hty hd
    rw [hs, taken] at this
    cases this
  · have := gained_by_impl hB h hl hq.known (hB.plain l hl m (by simpa using hm))
      fun k hk _ hky => hq.impls k hk hky
    rw [hm, Bool.not_true, taken] at this
    cases this

/-- **What needs no new major version leaves a caller's names and calls their meaning**
(versions.minor-changes-that-break): against such a version, each path of a caller that names an
item names the one that it did, each call that runs something runs what it did, and no query of
`std.meta` becomes a call of a function. So where the caller doesn't check, that is an error, and
what checks runs as it did. `ho` is that no impl of the caller's clashes with a function of the
version, which is an error too (E0308, traits.name-clashes).

Missing from versions.minor-changes-that-break: what `b.name!` names, and a written impl that
replaces a structural one. The second does change what a caller's code does, without an error:
`==` and a splice then run the impl. -/
theorem same_meaning {A B : Package S} (hA : A.Ok) (hB : B.Ok)
    (h : A.api.change B.api ≠ .major) {c : Caller S} (hc : c.Checks A)
    (ho : ∀ o ∈ c.own, B.NoneSeen o.type o.method) :
    (∀ u ∈ c.paths, ∀ home j rest, walk B.modules.items B.modules.isNamespace outside u.space
        u.start u.path = .item home j rest →
      home = u.home ∧ j.name = u.name ∧ j.kind = u.kind ∧ rest = u.rest) ∧
    (∀ u ∈ c.calls, ∀ r, Calls B c.own u.scope u.type u.method r → r = u.callee) ∧
      ∀ u ∈ c.queries, ¬B.Plain u.1 u.2 := by
  refine ⟨fun u hu home j rest hw => ?_, fun u hu r hr => call_same hA hB h ho (hc.calls u hu).1 hr,
    fun u hu => query_same hB h (hc.queries u hu)⟩
  obtain ⟨i, hi, hp, hn, hk, _⟩ := hc.paths u hu
  obtain ⟨h1, h2, h3, h4⟩ := path_same hA hB h hp hi hw
  exact ⟨h1, h2.trans hn, h3.trans hk, h4⟩

end Stilt.Names
