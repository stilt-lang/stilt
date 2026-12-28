import Stilt.Names.Compatible

/-!
# Method calls and whole callers across a compatible version

The second half of the proof that a version which needs no new major version breaks no
caller (versions.change-needed): the calls of methods, whose callee is found by the name and
the receiver's type and not by a path, and then the caller as a whole (`compatible`).
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S] [Signature S]

omit [Signature S] in
/-- The methods of an impl, kept from one version to the next. -/
theorem ImplEntry.methods_keep {i j : ImplEntry S} (h : i.change j ≠ .major)
    (hj : j.methods.Pairwise fun a b => ¬(a.1 = b.1)) {m : String} {f : Facts}
    (hf : (m, f) ∈ i.methods) :
    ∃ g, (m, g) ∈ j.methods ∧ f.change g ≠ .major ∧ (∀ g', (m, g') ∈ j.methods → g' = g) ∧
      i.plain.contains m = j.plain.contains m := by
  obtain ⟨⟨m', g⟩, hn, hs, hc⟩ := (ImplEntry.keeps_iff.mp h).2 _ hf
  have hm : m' = m := by simpa using List.find?_some hn
  subst hm
  refine ⟨g, List.mem_of_find?_eq_some hn, hc, fun g' hg' => ?_, hs⟩
  have := eq_of_pairwise (R := fun a b : String × Facts => a.1 = b.1) (fun _ _ e => e.symm)
    hj hg' (List.mem_of_find?_eq_some hn) rfl
  exact congrArg Prod.snd this

/-- A version leaves alone the calls of `m` on the type `ty`: it adds no `pub` function of that
name to the type's inherent impls, and no impl for the type of a trait in `scope` gives one
that gave none (traits.method-resolution). -/
structure Unmoved (A B : Package S) (scope : List (ModName × String))
    (ty : ModName × String) (m : String) : Prop where
  inherent : A.NoneSeen ty m → B.NoneSeen ty m
  impl : ∀ k ∈ B.impls, k.trait ∈ scope → k.type = ty → m ∈ k.entry.methods.map (·.1) →
    ∃ l ∈ A.impls, l.trait = k.trait ∧ l.type = k.type ∧ m ∈ l.entry.methods.map (·.1)

/-- The proofs that the limits of calls rely on, kept in the members and the impls that both
versions have (versions.lost-proofs). -/
structure CallProofsKept (A B : Package S) : Prop where
  members : ∀ ty x i j, named (A.membersOf ty) .value x = some i →
    named (B.membersOf ty) .value x = some j → i.decl.ProofsKept j.decl
  impls : ∀ k ∈ A.impls, ∀ l ∈ B.impls, k.trait = l.trait → k.type = l.type →
    ∀ m f g, (m, f) ∈ k.entry.methods → (m, g) ∈ l.entry.methods → f.ProofsKept g

/-- A `pub` member of a type that other packages see is one in the next version. -/
theorem member_kept {A B : Package S} (h : A.api.change B.api ≠ .major)
    {ty : ModName × String} {x : String} {i : Item (Decl S)} (hty : A.seesType ty = true)
    (hi : named (A.membersOf ty) .value x = some i) (hp : i.isPub = true) :
    B.seesType ty = true ∧ ∃ j, named (B.membersOf ty) .value x = some j ∧ j.isPub = true ∧
      i.decl.change j.decl ≠ .major := by
  have he : A.api.entry (.member ty.1 ty.2 x) = some (.item i.kind i.decl) := by
    simp [Package.api, Package.entry, hty, hi, Package.entryOf, hp]
  obtain ⟨e', he', hc⟩ := (Api.keeps_iff.mp h).1 _ _ he
  simp only [Package.api, Package.entry] at he'
  split at he'
  · next hb =>
      refine ⟨hb, ?_⟩
      obtain ⟨j, hj, hje⟩ := Option.bind_eq_some_iff.mp he'
      unfold Package.entryOf at hje
      split at hje
      · next hjp =>
          simp only [Option.some.injEq] at hje
          subst hje
          rw [ne_eq, Entry.change, Change.max_eq_major, not_or] at hc
          exact ⟨j, hj, hjp, hc.2⟩
      · simp at hje
  · simp at he'

/-- An impl of a version is one of the next, with the same methods. -/
theorem impl_kept {A B : Package S} (hA : A.Ok) (h : A.api.change B.api ≠ .major)
    {k : Impl S} (hk : k ∈ A.impls) :
    ∃ l ∈ B.impls, l.trait = k.trait ∧ l.type = k.type ∧ k.entry.change l.entry ≠ .major := by
  have he : A.api.entry (.impl k.trait k.type) = some (.impl k.entry) := hA.impl_entry hk
  obtain ⟨e', he', hc⟩ := (Api.keeps_iff.mp h).1 _ _ he
  simp only [Package.api, Package.entry] at he'
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he'
  have := List.find?_some hl
  simp only [decide_eq_true_eq] at this
  exact ⟨l, List.mem_of_find?_eq_some hl, this.1, this.2, hc⟩

omit [DecidableEq S] in
/-- A checked package has one impl of a trait for a type. -/
theorem Package.Ok.one {B : Package S} (hB : B.Ok) {k l : Impl S} (hk : k ∈ B.impls)
    (hl : l ∈ B.impls) (ht : k.trait = l.trait) (hy : k.type = l.type) : k = l :=
  eq_of_pairwise (R := fun a b : Impl S => a.trait = b.trait ∧ a.type = b.type)
    (fun _ _ e => ⟨e.1.symm, e.2.symm⟩) hB.coherent hk hl ⟨ht, hy⟩

/-- The traits that give a call its method are the same in both versions. -/
theorem gives_kept {A B : Package S} (hA : A.Ok) (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    {own : List OwnImpl} {scope : List (ModName × String)} {ty : ModName × String}
    {m : String} (hu : Unmoved A B scope ty m) (t : ModName × String) :
    A.gives own scope ty m t ↔ B.gives own scope ty m t := by
  unfold Package.gives
  refine and_congr_right fun hs => or_congr_left ⟨?_, ?_⟩
  · rintro ⟨k, hk, ht, hty, hm⟩
    obtain ⟨l, hl, hlt, hly, hc⟩ := impl_kept hA h hk
    obtain ⟨⟨m', f⟩, hf, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, _⟩ := ImplEntry.methods_keep hc (hB.implMethods l hl) hf
    exact ⟨l, hl, hlt.trans ht, hly.trans hty, List.mem_map.mpr ⟨_, hg, rfl⟩⟩
  · rintro ⟨l, hl, ht, hty, hm⟩
    obtain ⟨k, hk, hkt, hky, hkm⟩ := hu.impl l hl (ht ▸ hs) hty hm
    exact ⟨k, hk, hkt.trans ht, hky.trans hty, hkm⟩

/-- The fields of a type that a call can call are those that the version before had: the fields of a
type don't change. -/
theorem callable_kept {A B : Api S} (h : A.change B ≠ .major) {ty : ModName × String}
    (hn : A.names ty = true) : B.callable ty = A.callable ty := by
  unfold Api.names at hn
  unfold Api.callable
  cases ho : Signature.others S ty with
  | some _ => rfl
  | none =>
      rw [ho, Option.isSome_none, Bool.false_or] at hn
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hn
      obtain ⟨e', he', hc⟩ := (Api.keeps_iff.mp h).1 _ _ he
      simp only [he, he']
      cases e <;> cases e' <;> try exact absurd rfl hc
      · rfl
      · rw [ne_eq, Entry.change, Change.max_eq_major, not_or] at hc
        rcases Decl.keeps_iff.mp hc.2 with ⟨_, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩ |
          ⟨_, rfl, rfl⟩ <;> rfl
      · rfl

omit [DecidableEq S] in
/-- A type with a field that a call can call is one that the code can name. -/
theorem callable_named {A : Api S} {ty : ModName × String} {m : String}
    (h : m ∈ A.callable ty) : A.names ty = true := by
  unfold Api.callable at h
  unfold Api.names
  cases ho : Signature.others S ty with
  | some _ => rfl
  | none =>
      rw [ho] at h
      cases he : A.entry (.item ty.1 .type ty.2) with
      | none => simp [he] at h
      | some _ => rfl

/-- A call runs in the next version what it ran in this one. -/
theorem calls_kept {A B : Package S} (hA : A.Ok) (hB : B.Ok)
    (h : A.api.change B.api ≠ .major) {own : List OwnImpl}
    {scope : List (ModName × String)} {ty : ModName × String} {m : String}
    (hu : Unmoved A B scope ty m) {c : Callee}
    (hc : Calls A own scope ty m c) : Calls B own scope ty m c := by
  have hg := gives_kept hA hB h (own := own) hu
  cases hc with
  | inherent hi hp hty hd hs =>
      obtain ⟨hty', j, hj, hjp, hc⟩ := member_kept h hty hi hp
      rcases Decl.keeps_iff.mp hc with ⟨s, f, g, hi', hj', _⟩ | ⟨_, _, _, hi', _⟩ | ⟨_, hi', _⟩
      · cases hd.symm.trans hi'
        exact .inherent hj hjp hty' hj' hs
      · cases hd.symm.trans hi'
      · cases hd.symm.trans hi'
  | impl hn ht hone hself =>
      refine .impl (hu.inherent hn) ((hg _).mp ht) (fun t' ht' => hone t' ((hg _).mpr ht')) ?_
      intro l hl hlt hly
      by_cases hm : m ∈ l.entry.methods.map (·.1)
      · obtain ⟨k, hk, hkt, hky, hkm⟩ := hu.impl l hl (hlt ▸ ht.1) hly hm
        obtain ⟨l', hl', hlt', hly', hc⟩ := impl_kept hA h hk
        have := hB.one hl' hl (hlt'.trans hkt) (hly'.trans hky)
        subst this
        obtain ⟨⟨m', f⟩, hf, rfl⟩ := List.mem_map.mp hkm
        obtain ⟨_, _, _, _, hs⟩ := ImplEntry.methods_keep hc (hB.implMethods l' hl') hf
        exact hs ▸ hself k hk (hkt.trans hlt) (hky.trans hly)
      · simpa using fun hp => hm (hB.plain l hl m hp)
  | field hn hno hm =>
      exact .field (hu.inherent hn) (fun t ht => hno t ((hg t).mpr ht))
        (callable_kept h (callable_named hm) ▸ hm)

theorem MethodUse.kept {A B : Package S} (hA : A.Ok) (hB : B.Ok)
    (h : A.api.change B.api ≠ .major) (hp : CallProofsKept A B) {own : List OwnImpl}
    {u : MethodUse S} (hu : Unmoved A B u.scope u.type u.method) (hc : u.Checks own A) :
    u.Checks own B := by
  obtain ⟨hcall, hneed⟩ := hc
  refine ⟨calls_kept hA hB h hu hcall, ?_⟩
  revert hcall hneed
  cases u.callee with
  | field => exact fun _ _ => trivial
  | inherent =>
      intro hcall hneed j hj
      cases hcall with
      | inherent hi hpub hty _ _ =>
          obtain ⟨_, j', hj', _, hc⟩ := member_kept h hty hi hpub
          rw [hj', Option.some.injEq] at hj
          subst hj
          have hm := hneed _ hi
          rcases Decl.keeps_iff.mp hc with ⟨s, f, g, hd, he, hfg⟩ | ⟨_, _, _, hd, _⟩ |
            ⟨s, hd, _⟩
          · have hpk := hp.members _ _ _ _ hi hj'
            rw [hd] at hm hpk
            rw [he] at hpk ⊢
            exact ⟨hm.1, Facts.within_keeps hfg hpk hm.2⟩
          · rw [hd] at hm; exact absurd hm (by simp [Decl.meets])
          · rw [hd] at hm; exact absurd hm (by simp [Decl.meets])
  | impl t =>
      intro hcall hneed l hl ht hty g hg
      cases hcall with
      | impl hn hgives _ _ =>
          obtain ⟨k, hk, hkt, hky, hkm⟩ := hu.impl l hl (ht ▸ hgives.1) hty
            (List.mem_map.mpr ⟨_, hg, rfl⟩)
          obtain ⟨l', hl', hlt', hly', hc⟩ := impl_kept hA h hk
          have := hB.one hl' hl (hlt'.trans hkt) (hly'.trans hky)
          subst this
          obtain ⟨⟨m', f⟩, hf, hm⟩ := List.mem_map.mp hkm
          simp only at hm
          subst hm
          obtain ⟨g', _, hfg, hone, _⟩ := ImplEntry.methods_keep hc (hB.implMethods l' hl') hf
          have hg' := hone g hg
          subst hg'
          exact Facts.within_keeps hfg (hp.impls k hk l' hl' hkt hky _ _ _ hf hg)
            (hneed k hk (hkt.trans ht) (hky.trans hty) f hf)

/-- A member that a caller names on a type is still there, and gives what it did. -/
theorem MemberUse.kept {A B : Package S} (hB : B.Ok) (h : A.api.change B.api ≠ .major)
    (hp : CallProofsKept A B) {u : MemberUse S} (hu : u.Checks A) : u.Checks B := by
  obtain ⟨hty, i, hi, hpub, hneed⟩ := hu
  obtain ⟨hty', j, hj, hjp, hc⟩ := member_kept h hty hi hpub
  exact ⟨hty', j, hj, hjp, Decl.meets_keeps hc (hp.members _ _ _ _ hi hj)
    (fun p ms he => absurd he (hB.noTraits _ j (named_mem hj).1 p ms)) hneed⟩

/-- A bound that an impl met, it meets still. -/
theorem ImplUse.kept {A B : Package S} (hA : A.Ok) (hB : B.Ok)
    (h : A.api.change B.api ≠ .major) (hp : CallProofsKept A B) {u : ImplUse S}
    (hu : u.Checks A) : u.Checks B := by
  obtain ⟨k, hk, ht, hy, hh, hr⟩ := hu
  obtain ⟨l, hl, hlt, hly, hc⟩ := impl_kept hA h hk
  refine ⟨l, hl, hlt.trans ht, hly.trans hy, (ImplEntry.keeps_iff.mp hc).1 ▸ hh, fun r hm => ?_⟩
  obtain ⟨f, hf, hw⟩ := hr r hm
  obtain ⟨g, hg, hfg, _⟩ := ImplEntry.methods_keep hc (hB.implMethods l hl) hf
  exact ⟨g, hg, Facts.within_keeps hfg (hp.impls k hk l hl hlt.symm hly.symm _ _ _ hf hg) hw⟩

/-- A type that the caller asks for its shape or its name gives the query its name still: it gains
no function of the query's name (meta.shape-and-name). -/
structure Unasked (A B : Package S) (ty : ModName × String) (m : String) : Prop where
  inherent : A.NoneSeen ty m → B.NoneSeen ty m
  impl : ∀ k ∈ B.impls, k.type = ty → m ∈ k.entry.methods.map (·.1) →
    ∃ l ∈ A.impls, l.type = k.type ∧ m ∈ l.entry.methods.map (·.1)

/-- A type that a caller can name, it can name still. -/
theorem names_kept {A B : Api S} (h : A.change B ≠ .major) {ty : ModName × String}
    (hn : A.names ty = true) : B.names ty = true := by
  unfold Api.names at *
  rw [Bool.or_eq_true] at *
  refine hn.imp_right fun hn => ?_
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨e', he', _⟩ := (Api.keeps_iff.mp h).1 _ _ he
  rw [he']
  rfl

/-- **A version that needs no new major version breaks no caller that it leaves alone**: code
that checked against `A` checks against `B`, and each of its paths and calls means what it did
(versions.change-needed). The conditions are the exceptions of
versions.minor-changes-that-break, and a lost proof (versions.lost-proofs): `B` hides no child
module, moves no call or query of the caller's, gives no type a `pub` function of the name of a
method that the caller implements for it, and keeps the proofs that limits rely on. None of them
is about what `B` keeps private, but for its proofs (versions.outside-api). A call of a field has a
condition only for a function without `self`: a method of the field's name needs a new major
version. -/
theorem compatible {A B : Package S} (hA : A.Ok) (hB : B.Ok)
    (h : A.api.change B.api ≠ .major) (hh : HidesNothing A B) (hp : ProofsKept A B)
    (hq : CallProofsKept A B) {c : Caller S}
    (hu : ∀ u ∈ c.calls, Unmoved A B u.scope u.type u.method)
    (ho : ∀ o ∈ c.own, A.NoneSeen o.type o.method → B.NoneSeen o.type o.method)
    (hs : ∀ u ∈ c.queries, Unasked A B u.1 u.2)
    (hc : c.Checks A) : c.Checks B := by
  obtain ⟨_, _, hown⟩ := Api.keeps_iff.mp h
  refine ⟨fun u hm => PathUse.kept hA h hh hp hB (hc.paths u hm),
    fun u hm => MemberUse.kept hB h hq (hc.members u hm),
    fun u hm => ImplUse.kept hA hB h hq (hc.bounds u hm),
    fun u hm => MethodUse.kept hA hB h hq (hu u hm) (hc.calls u hm),
    fun o hm => ho o hm (hc.own o hm), fun u hm => ?_, fun m hm => ?_,
    ungranted_nil.mpr fun o hm => ungranted_nil.mp hc.grants o (hown o hm)⟩
  · have hq := hc.queries u hm
    refine ⟨hq.query, names_kept h hq.known, (hs u hm).inherent hq.inherent, ?_, hq.own⟩
    intro l hl hty hn
    obtain ⟨k, hk, hkt, hkm⟩ := (hs u hm).impl l hl hty hn
    exact hq.impls k hk (hkt.trans hty) hkm
  obtain ⟨hmA, ht⟩ := hc.imports m hm
  have he : A.api.entry (.module m) = some (.module (A.tier m)) := by
    simp only [Package.api, Package.entry]; rw [ite_eq_left hmA]
  obtain ⟨e', he', hk⟩ := (Api.keeps_iff.mp h).1 _ _ he
  simp only [Package.api, Package.entry] at he'
  split at he'
  · next hmB =>
      simp only [Option.some.injEq] at he'
      subst he'
      rw [ne_eq, Entry.change, Change.max_eq_major, not_or, breaks_major] at hk
      have hle : B.tier m ≤ A.tier m := by simpa using hk.1
      exact ⟨hmB, Nat.le_trans hle ht⟩
  · simp at he'

end Stilt.Names
