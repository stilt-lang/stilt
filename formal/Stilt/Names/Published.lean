import Stilt.Names.History

/-!
# The versions of a repository, checked before a manifest holds one

A repository's tags are its versions, in any order, and some may have an error, checked as programs
of their own. A version is written into a manifest when it has none and its number changes as much
as its API has, from the highest lower version without errors (versions.checked-versions). This file
proves that:

- a repository whose versions pass has the history that `Stilt.Names.History` reasons on, the
  versions with errors passed over (`repository_history`), so no selection among them is E0605;
- a version refused has another to offer, which would be written (`offer_written`,
  `offer_exists`).
-/

namespace Stilt.Names

variable {S : Type} [DecidableEq S] [Signature S]

/-- A repository: its versions, the API of each, and which ones have an error. -/
structure Repository (S : Type) where
  versions : List Version
  api : Version → Api S
  bad : Version → Bool := fun _ => false

namespace Repository

instance (v w : Version) (c : Change) : Decidable (enough v w c) := by
  cases c <;> unfold enough <;> infer_instance

/-- A version that the repository has and that has no error. -/
def Sound (r : Repository S) (v : Version) : Prop := v ∈ r.versions ∧ r.bad v = false

/-- The version before: the highest lower one that has no error (versions.checked-versions). -/
def previous (r : Repository S) (x : Version) : Option Version :=
  Version.highest (r.versions.filter fun v => !r.bad v && decide (v ≤ x ∧ v ≠ x))

/-- Whether a version's number changes as much as its API does since the version before. The first
version without errors needs no check (versions.checked-versions). -/
def passes (r : Repository S) (x : Version) : Bool :=
  match r.previous x with
  | some w => decide (enough w x ((r.api w).change (r.api x)))
  | none => true

/-- The version that an error offers: the highest that has no error and passes. -/
def offer (r : Repository S) : Option Version :=
  Version.highest (r.versions.filter fun v => !r.bad v && r.passes v)

/-- What happens to a version that a manifest would hold (versions.checked-versions). -/
inductive Verdict where
  | written
  /-- E0607, a version that has an error. -/
  | errors (offer : Option Version)
  /-- E0604, a version that understates its change. -/
  | understates (offer : Option Version)
  deriving DecidableEq, Repr

/-- The check of a version before it is written into a manifest (versions.checked-versions). -/
def verdict (r : Repository S) (x : Version) : Verdict :=
  if r.bad x then .errors r.offer else if r.passes x then .written else .understates r.offer

omit [DecidableEq S] [Signature S] in
theorem previous_iff {r : Repository S} {x w : Version} : r.previous x = some w ↔
    (r.Sound w ∧ w ≤ x ∧ w ≠ x) ∧ ∀ u, r.Sound u → u ≤ x → u ≠ x → u ≤ w := by
  unfold previous Sound
  rw [Version.highest_iff]
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, fun u hu h h' => h4 u ⟨hu.1, hu.2, h, h'⟩⟩,
    fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, h2, h3⟩, fun u hu => h4 u ⟨hu.1, hu.2.1⟩ hu.2.2.1 hu.2.2.2⟩⟩

omit [DecidableEq S] [Signature S] in
theorem previous_none {r : Repository S} {x : Version} (h : r.previous x = none) {u : Version}
    (hu : r.Sound u) (hx : u ≤ x) : u = x := by
  refine Decidable.byContradiction fun hne => ?_
  have : r.versions.filter (fun v => !r.bad v && decide (v ≤ x ∧ v ≠ x)) ≠ [] :=
    List.ne_nil_of_mem (a := u) (List.mem_filter.mpr ⟨hu.1, by simp [hu.2, hx, hne]⟩)
  obtain ⟨w, hw⟩ := Version.highest_isSome this
  unfold previous at h
  rw [hw] at h
  cases h

/-- How many of the repository's versions are lower: what goes down from a version to the one
before. -/
def below (r : Repository S) (x : Version) : Nat :=
  (r.versions.filter fun v => decide (v ≤ x ∧ v ≠ x)).length

omit [DecidableEq S] [Signature S] in
theorem below_previous {r : Repository S} {x w : Version} (h : r.previous x = some w) :
    r.below w < r.below x := by
  obtain ⟨⟨hw, hle, hne⟩, _⟩ := previous_iff.mp h
  have sub : (r.versions.filter fun v => decide (v ≤ w ∧ v ≠ w)) =
      (r.versions.filter fun v => decide (v ≤ x ∧ v ≠ x)).filter
        fun v => decide (v ≤ w ∧ v ≠ w) := by
    rw [List.filter_filter]
    refine List.filter_congr fun v _ => ?_
    by_cases hv : v ≤ w ∧ v ≠ w
    · have : v ≤ x ∧ v ≠ x := ⟨Version.le_trans hv.1 hle, fun e =>
        hv.2 (Version.le_antisymm hv.1 (e ▸ hle))⟩
      simp [hv, this]
    · simp [hv]
  unfold below
  rw [sub]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨w, List.mem_filter.mpr ⟨hw.1, by simp [hle, hne]⟩, by simp⟩

/-- **From a version to a later one, a repository whose versions pass has a history**, each version
without errors checked against the one before it that has none (versions.checked-versions). -/
theorem repository_history {r : Repository S} {v : Version} (hv : r.Sound v) {w : Version}
    (hw : r.Sound w) (hvw : v ≤ w)
    (hp : ∀ x, r.Sound x → v ≤ x → x ≤ w → x ≠ v → r.passes x = true) : History r.api v w := by
  by_cases he : v = w
  · exact he ▸ .refl v
  cases hb : r.previous w with
  | none => exact absurd (previous_none hb hv hvw) he
  | some u =>
      obtain ⟨⟨hu, huw, _⟩, hmax⟩ := previous_iff.mp hb
      have := below_previous hb
      refine .step (repository_history hv hu (hmax v hv hvw he) fun x hx h1 h2 =>
        hp x hx h1 (Version.le_trans h2 huw)) ?_
      have := hp w hw hvw (Version.le_refl w) (Ne.symm he)
      simpa [passes, hb] using this
termination_by r.below w

/-- So two of its versions with one major number agree, whatever errors those between them have, and
no selection among them is E0605 (versions.compatible-selections). -/
theorem repository_keeps {r : Repository S} {v w : Version} (hv : r.Sound v) (hw : r.Sound w)
    (hvw : v ≤ w) (hm : v.major = w.major) (hr : (r.api v).change (r.api v) ≠ .major)
    (hp : ∀ x, r.Sound x → v ≤ x → x ≤ w → x ≠ v → r.passes x = true) :
    (r.api v).change (r.api w) ≠ .major :=
  history_keeps hr (repository_history hv hw hvw hp) hm

/-- **The version that an error offers would be written** (versions.checked-versions).

Missing from versions.checked-versions: the change that E0604 names, by its address. -/
theorem offer_written {r : Repository S} {y : Version} (h : r.offer = some y) :
    r.verdict y = .written := by
  have := (Version.highest_iff.mp h).1
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at this
  simp [verdict, this.2.1, this.2.2]

/-- Below any version without errors, or at it, one passes. -/
theorem some_passes (r : Repository S) {x : Version} (hx : r.Sound x) :
    ∃ y, r.Sound y ∧ r.passes y = true := by
  cases hb : r.previous x with
  | none => exact ⟨x, hx, by simp [passes, hb]⟩
  | some u =>
      have := below_previous hb
      exact some_passes r (previous_iff.mp hb).1.1
termination_by r.below x

/-- And there is one to offer for every version that understates its change (E0604), and for one
with an error (E0607) as soon as the repository has a version without. -/
theorem offer_exists {r : Repository S} {x : Version} (hx : r.Sound x) : ∃ y, r.offer = some y := by
  obtain ⟨y, hy, hp⟩ := some_passes r hx
  exact Version.highest_isSome
    (List.ne_nil_of_mem (a := y) (List.mem_filter.mpr ⟨hy.1, by simp [hy.2, hp]⟩))

/-! ## An example -/

/-- 1.0.0 has `area` and `len`. 1.1.0 has an error. 1.2.0 removes `area`, 2.0.0 is the same with its
number corrected, and 2.0.1 adds `size`. -/
private def shapes : Repository Sig where
  versions := [⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 2, 0⟩, ⟨1, 1, 0⟩, ⟨2, 0, 1⟩]
  bad v := v = ⟨1, 1, 0⟩
  api v :=
    if v ≤ ⟨1, 1, 0⟩ then (geo [pubFn "area" "fn() -> i64", pubFn "len" "fn() -> i64"]).api
    else if v ≤ ⟨2, 0, 0⟩ then (geo [pubFn "len" "fn() -> i64"]).api
    else (geo [pubFn "len" "fn() -> i64", pubFn "size" "fn() -> i64"]).api

/-- 1.2.0 is compared with 1.0.0, and removes a function: a new major version. 2.0.1 is compared
with 2.0.0, and adds one: a new minor version. Both are E0604, and offer 2.0.0. -/
example : shapes.previous ⟨1, 2, 0⟩ = some ⟨1, 0, 0⟩ ∧
    shapes.verdict ⟨1, 0, 0⟩ = .written ∧ shapes.verdict ⟨1, 1, 0⟩ = .errors (some ⟨2, 0, 0⟩) ∧
    shapes.verdict ⟨1, 2, 0⟩ = .understates (some ⟨2, 0, 0⟩) ∧
    shapes.verdict ⟨2, 0, 0⟩ = .written ∧
    shapes.verdict ⟨2, 0, 1⟩ = .understates (some ⟨2, 0, 0⟩) := by decide

end Repository

end Stilt.Names
