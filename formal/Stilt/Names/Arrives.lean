import Stilt.Names.Cycles

/-!
# The entry through which a package arrives

Some errors are about a package that the root's manifest doesn't name: a cycle among
dependencies, a fetched dependency with errors, a fetched package that can't be built. Each is
at the first entry of the root's manifest through which the package arrives
(packages.dependency-cycles, packages.dependencies-with-errors, packages.fetch-failures). This
file proves that such an entry is always there (`arrives_somewhere`), that a cycle has one
place, whichever of its packages is looked at (`cycle_one_place`), and that a root whose
manifest gives no E0609 has no cycle below it (`no_cycle`).
-/

namespace Stilt.Names.Arrives

open Relation (TransGen)

variable {P : Type}

/-- Whether the package `p` arrives through an entry that names `e`: it is `e`, or a package
that `e` needs, through any number of manifests. -/
def Through (needs : P → P → Prop) (e p : P) : Prop := e = p ∨ TransGen needs e p

/-- The packages of a program: the root, and what the root's entries bring. -/
def InProgram (needs : P → P → Prop) (root p : P) : Prop := p = root ∨ TransGen needs root p

/-- `e` is the first of the entries through which `p` arrives. -/
def First (needs : P → P → Prop) (entries : List P) (p e : P) : Prop :=
  ∃ before after, entries = before ++ e :: after ∧ Through needs e p ∧
    ∀ d ∈ before, ¬Through needs d p

/-- What the root needs is what its entries name. -/
def Entries (needs : P → P → Prop) (root : P) (entries : List P) : Prop :=
  ∀ p, needs root p ↔ p ∈ entries

theorem first_exists {needs : P → P → Prop} {p : P} {entries : List P}
    (h : ∃ e ∈ entries, Through needs e p) : ∃ e, First needs entries p e := by
  induction entries with
  | nil => simp at h
  | cons d entries ih =>
      by_cases hd : Through needs d p
      · exact ⟨d, [], entries, rfl, hd, by simp⟩
      · obtain ⟨e, he, ht⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd ht hd
        · obtain ⟨e, b, a, rfl, ht, hb⟩ := ih ⟨e, he, ht⟩
          refine ⟨e, d :: b, a, rfl, ht, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd
          · exact hb x hx

/-- The first entry is one: the error has one place. -/
theorem first_unique {needs : P → P → Prop} {p : P} {entries : List P} {d e : P}
    (h : First needs entries p d) (h' : First needs entries p e) : d = e := by
  obtain ⟨b, a, rfl, hd, hb⟩ := h
  obtain ⟨b', a', eq, he, hb'⟩ := h'
  rcases List.append_eq_append_iff.mp eq with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · cases m with
    | nil => simp only [List.nil_append, List.cons.injEq] at hm; exact hm.1
    | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm
        exact absurd (hm.1 ▸ hd) (hb' d (by simp [hm.1]))
  · cases m with
    | nil => simp only [List.nil_append, List.cons.injEq] at hm; exact hm.1.symm
    | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at hm
        exact absurd (hm.1 ▸ he) (hb e (by simp [hm.1]))

/-- Every package of the program but the root arrives through one first entry of the root's
manifest, so an error about it has its place, one alone (packages.dependencies-with-errors,
packages.fetch-failures).

Missing from packages.dependencies-with-errors: that a path dependency's diagnostics are the
program's own, that no warning is reported, and the error type.

Missing from packages.fetch-failures: what makes a dependency one that can't be had, and the
error at the entry's own key when its manifest is the root's or a path dependency's. -/
theorem arrives_somewhere {needs : P → P → Prop} {root p : P} {entries : List P}
    (he : Entries needs root entries) (h : TransGen needs root p) :
    ∃ e, First needs entries p e ∧ ∀ d, First needs entries p d → d = e := by
  obtain ⟨d, hd, hp⟩ := Cycles.first_step h
  obtain ⟨e, hf⟩ := first_exists (needs := needs) (p := p) ⟨d, (he d).mp hd, hp⟩
  exact ⟨e, hf, fun d hd => first_unique hd hf⟩

/-- Two packages that need each other arrive through the same entries, so the first entry is
the same: a cycle has one place, whichever of its packages a check comes to first
(packages.dependency-cycles). -/
theorem cycle_one_place {needs : P → P → Prop} {entries : List P} {p q e : P}
    (h : Cycles.Together needs p q) :
    First needs entries p e ↔ First needs entries q e := by
  have through : ∀ {p q : P}, Cycles.Together needs p q → ∀ d,
      Through needs d p → Through needs d q := by
    rintro p q ⟨hpq, _⟩ d (rfl | h)
    · exact .inr hpq
    · exact .inr (h.trans hpq)
  have both : ∀ d, Through needs d p ↔ Through needs d q :=
    fun d => ⟨through h d, through h.symm d⟩
  unfold First
  simp only [both]

/-- When no entry brings a package that needs itself, and the root doesn't, nothing in the
program does: looking from the root's entries finds every cycle (packages.dependency-cycles).

Missing from packages.dependency-cycles: that the versions selected are the ones whose
manifests count. -/
theorem no_cycle {needs : P → P → Prop} {root : P} {entries : List P}
    (he : Entries needs root entries)
    (h : ∀ p e, First needs entries p e → ¬TransGen needs p p) {p : P}
    (hp : InProgram needs root p) : ¬TransGen needs p p := by
  intro hc
  rcases hp with rfl | hp
  · obtain ⟨e, hf, _⟩ := arrives_somewhere he hc
    exact h _ e hf hc
  · obtain ⟨e, hf, _⟩ := arrives_somewhere he hp
    exact h _ e hf hc

/-- A cycle that the root is in has its place too: the root arrives through one of its own
entries. -/
theorem root_cycle {needs : P → P → Prop} {root : P} {entries : List P}
    (he : Entries needs root entries) (h : TransGen needs root root) :
    ∃ e, First needs entries root e := let ⟨e, hf, _⟩ := arrives_somewhere he h; ⟨e, hf⟩

/-- The root names `b` and then `c`, and `a` and `c` need each other through `b`'s `a`: the
cycle arrives through `b`, though `c` is an entry of its own. A place at the entry that names a
package of the cycle would be `c`. -/
example :
    let needs : String → String → Prop := fun m d =>
      (m, d) ∈ [("root", "b"), ("root", "c"), ("b", "a"), ("a", "c"), ("c", "a")]
    First needs ["b", "c"] "c" "b" := by
  refine ⟨[], ["c"], rfl, .inr ?_, by simp⟩
  exact .tail (.single (by decide : ("b", "a") ∈ _)) (by decide : ("a", "c") ∈ _)

/-! ## Packages of the program's own directories -/

/-- How an entry gives its package: by a path on this disk, or by a repository, a version and a
hash. -/
inductive Entry where
  | path | «from»
  deriving DecidableEq, Repr

/-- Only the root and its path dependencies may have path dependencies: every entry of a fetched
package gives a repository (packages.path-dependencies). -/
def Built (entry : P → Entry → P → Prop) (fetched : P → Prop) : Prop :=
  (∀ p q, entry p .from q → fetched q) ∧ ∀ p q, fetched p → ¬entry p .path q

/-- Whatever a fetched package brings is fetched too, so all of it is known by the hashes of
manifests, and none of it is read from the disk of who builds it (packages.path-dependencies). -/
theorem below_fetched {entry : P → Entry → P → Prop} {fetched : P → Prop}
    (ok : Built entry fetched) {p q : P} (hp : fetched p)
    (h : TransGen (fun a b => ∃ e, entry a e b) p q) : fetched q := by
  have step : ∀ {a b}, fetched a → (∃ e, entry a e b) → fetched b := by
    rintro a b ha ⟨e, h⟩
    cases e with
    | path => exact absurd h (ok.2 a b ha)
    | «from» => exact ok.1 a b h
  induction h with
  | single h => exact step hp h
  | tail _ h ih => exact step ih h

/-- So a package that isn't fetched is reached from the root by paths alone, and the directories
of a program are those that the root names, and those that they name
(packages.path-dependencies).

Missing from packages.path-dependencies: that a package given by a path has no version and no
hash. -/
theorem paths_from_root {entry : P → Entry → P → Prop} {fetched : P → Prop}
    (ok : Built entry fetched) {root p : P} (hp : ¬fetched p)
    (h : TransGen (fun a b => ∃ e, entry a e b) root p) :
    TransGen (fun a b => entry a .path b) root p := by
  have byPath : ∀ {a b}, ¬fetched b → (∃ e, entry a e b) → entry a .path b := by
    rintro a b hb ⟨e, h⟩
    cases e with
    | path => exact h
    | «from» => exact absurd (ok.1 a b h) hb
  induction h with
  | single h => exact .single (byPath hp h)
  | @tail b c h' h ih =>
      have hb : ¬fetched b := fun hf => hp (by
        obtain ⟨e, h⟩ := h
        cases e with
        | path => exact absurd h (ok.2 b c hf)
        | «from» => exact ok.1 b c h)
      exact (ih hb).tail (byPath hp h)

/-- If a fetched package could name a path, a program would read a directory that no manifest
of the program's own names. -/
example :
    let entry : String → Entry → String → Prop := fun a e b =>
      (a, e, b) ∈ [("root", .from, "lib"), ("lib", .path, "../secret")]
    TransGen (fun a b => ∃ e, entry a e b) "root" "../secret" ∧
      ¬∃ a, entry a .path "../secret" ∧ a ≠ "lib" := by
  intro entry
  have first : ∃ e, entry "root" e "lib" := ⟨.from, by simp [entry]⟩
  have second : ∃ e, entry "lib" e "../secret" := ⟨.path, by simp [entry]⟩
  refine ⟨.tail (.single first) second, ?_⟩
  rintro ⟨a, ha, hne⟩
  simp only [entry, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
    and_true, false_or, List.not_mem_nil, or_false] at ha
  exact hne ha

end Stilt.Names.Arrives
