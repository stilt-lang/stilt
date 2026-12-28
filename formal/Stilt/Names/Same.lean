import Stilt.Names.Releases

/-!
# When two versions have one API

A new patch version is enough exactly when the API is the same (versions.change-needed). This file
says what the same is, and proves that the comparison finds it (`Api.patch_iff`): the same entries,
with the same signatures, limitable facts and stored calls. No other inferred fact is read, so a
version whose functions gain or lose one needs no new number (`Decl.unlisted_patch`,
versions.facts-in-api).
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S]

/-- The same limitable facts, and stored calls open for the same limits. What verification proves
and the facts that no caller inherits may differ. -/
def Facts.Alike (f g : Facts) : Prop :=
  (∀ x, x ∈ f.has ↔ x ∈ g.has) ∧ ∀ x, x ∈ f.stored ↔ x ∈ g.stored

/-- A default in both, with facts alike, or in neither. -/
def Alike.default : Option Facts → Option Facts → Prop
  | some f, some g => f.Alike g
  | none, none => True
  | _, _ => False

/-- The same function or constant of a trait. -/
def Method.Alike (m n : Method S) : Prop :=
  m.name = n.name ∧ m.sig = n.sig ∧ Alike.default m.default n.default

/-- The same item to another package. The order of a trait's functions counts for nothing. -/
def Decl.Alike : Decl S → Decl S → Prop
  | .fn s f, .fn t g => s = t ∧ f.Alike g
  | .trait p ms, .trait q ns =>
      p = q ∧ (∀ m ∈ ms, ∃ n ∈ ns, m.Alike n) ∧ ∀ n ∈ ns, ∃ m ∈ ms, m.Alike n
  | .shape s, .shape t => s = t
  | _, _ => False

/-- The same impl to another package. -/
def ImplEntry.Alike (i j : ImplEntry S) : Prop :=
  i.head = j.head ∧
    (∀ m ∈ i.methods, ∃ n ∈ j.methods, m.1 = n.1 ∧ i.plain.contains m.1 = j.plain.contains m.1 ∧
      m.2.Alike n.2) ∧
    ∀ n ∈ j.methods, ∃ m ∈ i.methods, m.1 = n.1

/-- The same entry. -/
def Entry.Alike : Entry S → Entry S → Prop
  | .module t, .module u => t = u
  | .item k d, .item l e => k = l ∧ d.Alike e
  | .impl i, .impl j => i.Alike j
  | _, _ => False

/-- **The same API** (versions.api, versions.facts-in-api): the same entries at the same addresses,
and own code that needs the same grants. -/
def Api.Alike (A B : Api S) : Prop :=
  (∀ a, match A.entry a, B.entry a with
    | some e, some e' => e.Alike e'
    | none, none => True
    | _, _ => False) ∧ ∀ o, o ∈ A.own ↔ o ∈ B.own

theorem Facts.patch_iff {f g : Facts} : f.change g = .patch ↔ f.Alike g := by
  simp only [Facts.change, Change.all_eq_patch, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, breaks_patch, adds_patch, beyond_false, Facts.Alike]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨fun x => ⟨h3 x, h1 x⟩, fun x => ⟨h4 x, h2 x⟩⟩,
    fun ⟨h1, h2⟩ => ⟨fun x => (h1 x).2, fun x => (h2 x).2, fun x => (h1 x).1, fun x => (h2 x).1⟩⟩

theorem Method.patch_iff {m n : Method S} (hn : m.name = n.name) :
    m.change n = .patch ↔ m.Alike n := by
  unfold Method.change Method.Alike Alike.default
  rw [Change.max_eq_patch, breaks_patch]
  cases m.default <;> cases n.default <;> simp [hn, Facts.patch_iff]

theorem Decl.patch_iff {d e : Decl S} (he : e.Once) : d.change e = .patch ↔ d.Alike e := by
  cases d <;> cases e <;> try simp [Decl.change, Decl.Alike]
  · rw [Change.max_eq_patch, breaks_patch, Facts.patch_iff]
    simp
  · next p ms q ns =>
    have find : ∀ n ∈ ns, ∀ x, x = n.name → ns.find? (·.name = x) = some n := by
      rintro n hn _ rfl
      exact find_self he hn
    rw [Change.max_eq_patch, breaks_patch, methodsChange, Change.max_eq_patch, breaks_patch,
      beyond_false, Change.all_eq_patch]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Bool.not_eq_false', decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨fun m hm => ?_, ?_⟩⟩
    · have one : ∀ m ∈ ms, ∃ n ∈ ns, m.Alike n := by
        intro m hm
        have := h1 m hm
        cases hf : ns.find? (·.name = m.name) with
        | none => simp [hf] at this
        | some n =>
            rw [hf] at this
            have hn : n.name = m.name := by simpa using List.find?_some hf
            exact ⟨n, List.mem_of_find?_eq_some hf, (Method.patch_iff hn.symm).mp this⟩
      refine ⟨one, fun n hn => ?_⟩
      obtain ⟨m, hm, hmn⟩ := h2 n hn
      obtain ⟨n', hn', ha⟩ := one m hm
      have h1 := find n hn _ rfl
      have h2 := find n' hn' _ (hmn.symm.trans ha.1)
      rw [h1, Option.some.injEq] at h2
      exact ⟨m, hm, h2 ▸ ha⟩
    · obtain ⟨n, hn, ha⟩ := h1 m hm
      rw [find n hn _ ha.1]
      exact (Method.patch_iff ha.1).mpr ha
    · intro n hn
      obtain ⟨m, hm, ha⟩ := h2 n hn
      exact ⟨m, hm, ha.1⟩

theorem ImplEntry.patch_iff {i j : ImplEntry S}
    (hj : j.methods.Pairwise fun a b => ¬(a.1 = b.1)) : i.change j = .patch ↔ i.Alike j := by
  unfold ImplEntry.change ImplEntry.Alike
  rw [Change.max_eq_patch, breaks_patch, Change.max_eq_patch, adds_patch, beyond_false,
    Change.all_eq_patch]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ne_eq, decide_not, Bool.not_eq_false', decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr ⟨fun h m hm => ?_, fun h m hm => ?_⟩ ⟨fun h n hn => ?_,
    fun h n hn => ?_⟩
  · have := h m hm
    cases hf : j.methods.find? (·.1 = m.1) with
    | none => simp [hf] at this
    | some n =>
        rw [hf] at this
        obtain ⟨h1, h2⟩ := Change.max_eq_patch.mp this
        have hn : n.1 = m.1 := by simpa using List.find?_some hf
        exact ⟨n, List.mem_of_find?_eq_some hf, hn.symm, by simpa using h1,
          Facts.patch_iff.mp h2⟩
  · obtain ⟨n, hn, he, hp, ha⟩ := h m hm
    have : j.methods.find? (·.1 = m.1) = some n := he ▸ find_self hj hn
    rw [this]
    exact Change.max_eq_patch.mpr ⟨by simpa using hp, Facts.patch_iff.mpr ha⟩
  · exact h n hn
  · exact h n hn

theorem Entry.patch_iff {e e' : Entry S} (h : e'.Once) : e.change e' = .patch ↔ e.Alike e' := by
  cases e <;> cases e' <;> try simp [Entry.change, Entry.Alike]
  · next t u =>
    rw [Change.max_eq_patch, breaks_patch, adds_patch]
    constructor
    · intro h
      have h := h.2
      rw [Bool.not_eq_false', decide_eq_true_eq] at h
      exact h.symm
    · rintro rfl
      exact ⟨by rw [decide_eq_true (show t ≤ t from Nat.le_refl _)]; rfl,
        by rw [decide_eq_true rfl]; rfl⟩
  · rw [Change.max_eq_patch, breaks_patch, Decl.patch_iff h]
    simp
  · exact ImplEntry.patch_iff h

omit [DecidableEq S] in
/-- The functions that an entry gives a type are, by their names, those of an entry alike. -/
theorem Entry.functions_alike [Signature S] {a : Addr} {e e' : Entry S} (h : e.Alike e')
    {f : String × Bool} (hf : f ∈ Entry.functions a (some e')) :
    ∃ g ∈ Entry.functions a (some e), g.1 = f.1 := by
  cases a with
  | member m t x =>
      cases e with
      | item k d =>
          cases e' with
          | item l d' =>
              cases d' with
              | fn t g =>
                  cases d with
                  | fn s f' =>
                      simp only [Entry.functions, List.mem_singleton] at hf ⊢
                      exact ⟨_, rfl, by rw [hf]⟩
                  | _ => exact h.2.elim
              | _ => simp [Entry.functions] at hf
          | _ => exact h.elim
      | _ => cases e' <;> first | exact h.elim | simp [Entry.functions] at hf
  | impl t ty =>
      cases e with
      | impl i =>
          cases e' with
          | impl j =>
              obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hf
              obtain ⟨m, hm, he⟩ := h.2.2 n hn
              exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, he⟩
          | _ => exact h.elim
      | _ => cases e' <;> first | exact h.elim | simp [Entry.functions] at hf
  | _ => simp [Entry.functions] at hf

/-- **A new patch version is enough exactly when the API is the same** (versions.change-needed): any
difference in what another package can use needs a new minor version at least, and nothing else
does. -/
theorem Api.patch_iff [Signature S] {A B : Api S} (hB : ∀ a e, B.entry a = some e → e.Once) :
    A.change B = .patch ↔ A.Alike B := by
  unfold Api.change Api.Alike
  rw [Change.all_eq_patch]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun o => ?_⟩
    · cases ha : A.entry a with
      | none =>
          cases hb : B.entry a with
          | none => trivial
          | some e =>
              have := h _ (.inl (.inl (.inr ⟨a, B.complete a e hb, rfl⟩)))
              simp [ha, hb] at this
      | some e =>
          have := h _ (.inl (.inl (.inl ⟨a, A.complete a e ha, rfl⟩)))
          cases hb : B.entry a with
          | none => simp [ha, hb] at this
          | some e' =>
              simp only [ha, hb] at this
              exact (Entry.patch_iff (hB a e' hb)).mp this
    · have h1 := h _ (.inr (.inl rfl))
      have h2 := h _ (.inr (.inr rfl))
      rw [breaks_patch, beyond_false] at h1
      rw [adds_patch, beyond_false] at h2
      exact ⟨h2 o, h1 o⟩
  · rintro ⟨h, ho⟩ c (((⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨a, _, rfl⟩) | rfl | rfl)
    · have := h a
      cases ha : A.entry a with
      | none => rfl
      | some e =>
          cases hb : B.entry a with
          | none => simp [ha, hb] at this
          | some e' =>
              simp only [ha, hb] at this
              exact (Entry.patch_iff (hB a e' hb)).mpr this
    · have := h a
      cases ha : A.entry a <;> cases hb : B.entry a <;> simp_all
    · rw [breaks_patch]
      have := h a
      cases ho' : a.owner with
      | some ty =>
          rw [Api.takes_functions ho']
          intro _ f hf hno
          cases hb : B.entry a with
          | none => rw [hb] at hf; cases a <;> simp [Entry.functions] at hf
          | some e' =>
              cases ha : A.entry a with
              | none => simp [ha, hb] at this
              | some e =>
                  simp only [ha, hb] at this
                  obtain ⟨g, hg, he⟩ := Entry.functions_alike this (hb ▸ hf)
                  exact absurd he (hno g (ha ▸ hg))
      | none =>
          cases a with
          | item m s x =>
              cases s with
              | value => rfl
              | type =>
                  simp only [Api.takes]
                  cases ha : A.entry (.item m .type x) <;>
                    cases hb : B.entry (.item m .type x) <;> simp_all
          | module m => rfl
          | _ => cases ho'
    · rw [breaks_patch, beyond_false]; exact fun o => (ho o).2
    · rw [adds_patch, beyond_false]; exact fun o => (ho o).1

/-- **No other inferred fact asks for a new version** (versions.facts-in-api): a function that
consumes another parameter, whose views read something else, that is newly exported to C, or whose
checks verification proves, in any combination, is the same to another package. -/
theorem Decl.unlisted_patch {s : S} {f : Facts} (proved : List Fact) (others : List Unlisted) :
    (Decl.fn s f).change (.fn s { f with proved, others }) = .patch :=
  (Decl.patch_iff (e := .fn s _) trivial).mpr ⟨rfl, fun _ => .rfl, fun _ => .rfl⟩

/-- A function that starts to consume its first parameter, one that gains `panic`, and one that
loses it. -/
example : (Decl.fn "fn(List<i64>)" {}).change (.fn "fn(List<i64>)" { others := [.consumes 0] })
      = .patch ∧
    (Decl.fn "fn()" {}).change (.fn "fn()" { has := [.panic] }) = .major ∧
    (Decl.fn "fn()" { has := [.panic] }).change (.fn "fn()" {}) = .minor := by decide

end Stilt.Names
