import Stilt.Names.CompatibleCalls
import Stilt.Names.Selection

/-!
# Versions one after another

A version's number is checked against the version before it only (versions.checked-versions),
while a selection serves a manifest that asks for version A with version B, however far
apart (versions.compatible-selections). This file proves what joins the two: "needs no new
major version" is a preorder on APIs (`Api.keeps_refl`, `Api.keeps_trans`), so in a
repository whose every version passed the first check, two versions with one major number
pass the second (`history_keeps`, in `Stilt.Names.History`).
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S]

/-! ## A preorder -/

theorem Facts.change_self (f : Facts) : f.change f = .patch := by
  simp [Facts.change, Change.all_eq_patch, beyond]

/-- An item whose trait, if it is one, declares each method once. -/
def Decl.Once : Decl S → Prop
  | .trait ms => ms.Pairwise fun a b => ¬(a.name = b.name)
  | _ => True

theorem find_self {β : Type} {f : β → String} {l : List β}
    (h : l.Pairwise fun a b => ¬(f a = f b)) {a : β} (ha : a ∈ l) :
    l.find? (fun b => decide (f b = f a)) = some a := by
  cases hf : l.find? (fun b => decide (f b = f a)) with
  | none => exact absurd (List.find?_eq_none.mp hf a ha) (by simp)
  | some b =>
      have hb : f b = f a := by simpa using List.find?_some hf
      rw [eq_of_pairwise (R := fun a b : β => f a = f b) (fun _ _ e => e.symm) h
        (List.mem_of_find?_eq_some hf) ha hb]

theorem Decl.change_self {d : Decl S} (h : d.Once) : d.change d = .patch := by
  cases d with
  | fn s f => simp [Decl.change, Change.max_eq_patch, Facts.change_self]
  | shape s => simp [Decl.change]
  | trait ms =>
      simp only [Decl.change, methodsChange, Change.max_eq_patch, Change.all_eq_patch,
        List.mem_map, breaks_patch, beyond_false]
      refine ⟨?_, fun _ h => h⟩
      rintro c ⟨m, hm, rfl⟩
      rw [find_self h hm]
      cases hd : m.default <;>
        simp [Method.change, hd, Change.max_eq_patch, Facts.change_self]

theorem ImplEntry.change_self {i : ImplEntry S}
    (h : i.methods.Pairwise fun a b => ¬(a.1 = b.1)) : i.change i = .patch := by
  simp only [ImplEntry.change, Change.max_eq_patch, Change.all_eq_patch, List.mem_map,
    breaks_patch, adds_patch, beyond_false]
  refine ⟨by simp, ?_, fun _ h => h⟩
  rintro c ⟨m, hm, rfl⟩
  rw [find_self h hm]
  exact Facts.change_self _

/-- An entry that names no method twice. -/
def Entry.Once : Entry S → Prop
  | .module _ => True
  | .item _ d => d.Once
  | .impl i => i.methods.Pairwise fun a b => ¬(a.1 = b.1)

theorem Entry.change_self {e : Entry S} (h : e.Once) : e.change e = .patch := by
  cases e with
  | module t =>
      simp only [Entry.change, Change.max_eq_patch, breaks_patch, adds_patch]
      exact ⟨by simp [show t ≤ t from Nat.le_refl _], by simp⟩
  | item k d => simp [Entry.change, Change.max_eq_patch, Decl.change_self h]
  | impl i => exact ImplEntry.change_self h

/-- Two versions with one API need nothing between them, so a new patch version is enough
(versions.change-needed). -/
theorem Api.same_patch {A B : Api S} (h : ∀ a, B.entry a = A.entry a) (hi : B.io = A.io)
    (hu : B.unsafeCode = A.unsafeCode) (ho : ∀ a e, A.entry a = some e → e.Once) :
    A.change B = .patch := by
  unfold Api.change
  rw [Change.all_eq_patch]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rintro c ((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | rfl | rfl | rfl | rfl)
  · rw [h]
    cases ha : A.entry a with
    | none => rfl
    | some e => exact Entry.change_self (ho a e ha)
  · rw [h]; cases A.entry a <;> rfl
  · rw [hi]; cases A.io <;> rfl
  · rw [hu]; cases A.unsafeCode <;> rfl
  · rw [hi]; cases A.io <;> rfl
  · rw [hu]; cases A.unsafeCode <;> rfl

omit [DecidableEq S] in
/-- A checked package's entries name no method twice. -/
theorem Package.Ok.once {Q : Package S} (h : Q.Ok) {a : Addr} {e : Entry S}
    (he : Q.api.entry a = some e) : e.Once := by
  have item : ∀ {i : Item (Decl S)}, Package.entryOf i = some e →
      (∀ ms, i.decl = .trait ms → ms.Pairwise fun a b => ¬(a.name = b.name)) → e.Once := by
    intro i hi hm
    unfold Package.entryOf at hi
    split at hi
    · simp only [Option.some.injEq] at hi
      subst hi
      cases hd : i.decl with
      | trait ms => exact hm ms hd
      | _ => trivial
    · cases hi
  cases a with
  | module m =>
      simp only [Package.api, Package.entry] at he
      split at he
      · cases he; trivial
      · cases he
  | item m s x =>
      obtain ⟨i, hi, he⟩ := Option.bind_eq_some_iff.mp he
      exact item he (h.methods _ i (named_mem hi).1)
  | member m t x =>
      simp only [Package.api, Package.entry] at he
      split at he
      · obtain ⟨i, hi, he⟩ := Option.bind_eq_some_iff.mp he
        exact item he fun ms hd => absurd hd (h.noTraits _ i (named_mem hi).1 ms)
      · cases he
  | impl t ty =>
      obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.mp he
      subst he
      exact h.implMethods k (List.mem_of_find?_eq_some hk)

theorem Api.keeps_refl {Q : Package S} (h : Q.Ok) : Q.api.change Q.api ≠ .major := by
  rw [Api.same_patch (fun _ => rfl) rfl rfl fun _ _ => h.once]
  simp

theorem Facts.keeps_trans {f g h : Facts} (a : f.change g ≠ .major)
    (b : g.change h ≠ .major) : f.change h ≠ .major := by
  rw [Facts.keeps_iff] at *
  exact ⟨fun x hx => a.1 x (b.1 x hx), fun x hx => a.2 x (b.2 x hx)⟩

theorem Method.keeps_trans {l m n : Method S} (a : l.change m ≠ .major)
    (b : m.change n ≠ .major) : l.change n ≠ .major := by
  rw [Method.keeps_iff] at *
  refine ⟨a.1.trans b.1, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := a.2 f hf
  obtain ⟨h, hh, hgh⟩ := b.2 g hg
  exact ⟨h, hh, Facts.keeps_trans hfg hgh⟩

theorem methodsKeep_trans {ls ms ns : List (Method S)}
    (a : methodsChange ls ms ≠ .major) (b : methodsChange ms ns ≠ .major) :
    methodsChange ls ns ≠ .major := by
  rw [methodsKeep_iff] at *
  refine ⟨fun l hl => ?_, fun n hn => ?_⟩
  · obtain ⟨m, hm, hlm⟩ := a.1 l hl
    obtain ⟨n, hn, hmn⟩ := b.1 m (List.mem_of_find?_eq_some hm)
    have he : m.name = l.name := by simpa using List.find?_some hm
    exact ⟨n, he ▸ hn, Method.keeps_trans hlm hmn⟩
  · obtain ⟨m, hm, he⟩ := b.2 n hn
    obtain ⟨l, hl, he'⟩ := a.2 m hm
    exact ⟨l, hl, he'.trans he⟩

theorem Decl.keeps_trans {c d e : Decl S} (a : c.change d ≠ .major)
    (b : d.change e ≠ .major) : c.change e ≠ .major := by
  rcases Decl.keeps_iff.mp a with ⟨s, f, g, rfl, rfl, h⟩ | ⟨ls, ms, rfl, rfl, h⟩ |
    ⟨s, rfl, rfl⟩ <;>
  rcases Decl.keeps_iff.mp b with ⟨t, g', k, e1, rfl, h'⟩ | ⟨ms', ns, e1, rfl, h'⟩ |
    ⟨t, e1, rfl⟩ <;> cases e1
  · exact Decl.keeps_iff.mpr (.inl ⟨s, f, k, rfl, rfl, Facts.keeps_trans h h'⟩)
  · exact Decl.keeps_iff.mpr (.inr (.inl ⟨ls, ns, rfl, rfl, methodsKeep_trans h h'⟩))
  · exact Decl.keeps_iff.mpr (.inr (.inr ⟨s, rfl, rfl⟩))

theorem ImplEntry.keeps_trans {i j k : ImplEntry S} (a : i.change j ≠ .major)
    (b : j.change k ≠ .major) : i.change k ≠ .major := by
  rw [ImplEntry.keeps_iff] at *
  refine ⟨a.1.trans b.1, fun m hm => ?_⟩
  obtain ⟨n, hn, hmn⟩ := a.2 m hm
  obtain ⟨o, ho, hno⟩ := b.2 n (List.mem_of_find?_eq_some hn)
  have he : n.1 = m.1 := by simpa using List.find?_some hn
  exact ⟨o, he ▸ ho, Facts.keeps_trans hmn hno⟩

theorem Entry.keeps_trans {c d e : Entry S} (a : c.change d ≠ .major)
    (b : d.change e ≠ .major) : c.change e ≠ .major := by
  cases c <;> cases d <;> try exact absurd rfl a
  all_goals cases e <;> try exact absurd rfl b
  · simp only [Entry.change, ne_eq, Change.max_eq_major, breaks_major, adds_major, or_false,
      decide_eq_true_eq, Decidable.not_not] at *
    exact Nat.le_trans b a
  · simp only [Entry.change, ne_eq, Change.max_eq_major, breaks_major, not_or,
      decide_eq_true_eq, Decidable.not_not] at *
    exact ⟨a.1.trans b.1, Decl.keeps_trans a.2 b.2⟩
  · exact ImplEntry.keeps_trans a b

/-- What needs no new major version twice needs none once. -/
theorem Api.keeps_trans {A B C : Api S} (h : A.change B ≠ .major) (h' : B.change C ≠ .major) :
    A.change C ≠ .major := by
  rw [Api.keeps_iff] at *
  refine ⟨fun a e he => ?_, h.2.1 ∘ h'.2.1, h.2.2 ∘ h'.2.2⟩
  obtain ⟨e', he', hc⟩ := h.1 a e he
  obtain ⟨e'', he'', hc'⟩ := h'.1 a e' he'
  exact ⟨e'', he'', Entry.keeps_trans hc hc'⟩

end Stilt.Names
