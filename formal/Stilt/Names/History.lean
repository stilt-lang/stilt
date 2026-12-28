import Stilt.Names.Releases

/-!
# The versions of a repository, and the ones that a program selects

`Stilt.Names.Releases` proves that a change which needs no new major version, twice, needs
none once. Here a repository's versions follow one another, each checked against the one
before it (versions.checked-versions), and a program selects one for several manifests
(versions.selection), which must need no new major version from any that they ask for
(versions.compatible-selections). `history_keeps` gives the second check from the first,
and `selected_checks` gives what the two are for: a package that checked against the
version it asks for checks against the version selected.
-/

namespace Stilt.Names

open Selection

variable {S : Type} [DecidableEq S] [Signature S]

/-- Whether a version's number changes enough from the version before it: the major number
for a change that needs a new major version, the major or the minor number for one that
needs a new minor version, and any part otherwise (versions.change-needed). -/
def enough (v w : Version) : Change → Prop
  | .major => v.major < w.major
  | .minor => v.major < w.major ∨ (v.major = w.major ∧ v.minor < w.minor)
  | .patch => v ≤ w ∧ v ≠ w

/-- A version that changes enough is a later one. -/
theorem enough_later {v w : Version} {c : Change} (h : enough v w c) : v ≤ w ∧ v ≠ w := by
  cases c with
  | patch => exact h
  | minor =>
      refine ⟨Version.le_iff.mpr ?_, ?_⟩
      · rcases h with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h, .inl h'⟩
      · rintro rfl; rcases h with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h
  | major =>
      refine ⟨Version.le_iff.mpr (.inl h), ?_⟩
      rintro rfl; exact Nat.lt_irrefl _ h

/-- A number that changes enough for more changes enough for less. -/
theorem enough_less {v w : Version} (h : enough v w .major) : enough v w .minor :=
  .inl h

/-- `w` comes after `v` in a repository, through versions that each passed the check
against the one before it. `Stilt.Names.Published` finds the one before in a repository, where
some versions have errors (versions.checked-versions). -/
inductive History (api : Version → Api S) : Version → Version → Prop
  | refl (v) : History api v v
  | step {v w x} : History api v w → enough w x ((api w).change (api x)) → History api v x

theorem History.major_le {api : Version → Api S} {v w : Version} (h : History api v w) :
    v.major ≤ w.major := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hn ih =>
      rcases Version.le_iff.mp (enough_later hn).1 with h | ⟨h, _⟩
      · exact Nat.le_trans ih (Nat.le_of_lt h)
      · exact Nat.le_trans ih (Nat.le_of_eq h)

/-- In a repository whose every version passed its check, two versions with one major number
agree: from the earlier to the later the API's change needs no new major version, so no
selection among them is E0605 (versions.compatible-selections). -/
theorem history_keeps {api : Version → Api S} {v w : Version}
    (hv : (api v).change (api v) ≠ .major) (h : History api v w)
    (hm : v.major = w.major) : (api v).change (api w) ≠ .major := by
  induction h with
  | refl => exact hv
  | @step w x hw hn ih =>
      have h1 := hw.major_le
      have h2 : w.major ≤ x.major := (History.step (.refl w) hn).major_le
      have hwx : w.major = x.major := Nat.le_antisymm h2 (hm ▸ h1)
      refine Api.keeps_trans (ih (hm.trans hwx.symm)) fun hc => ?_
      rw [hc] at hn
      exact absurd hn (by simp [enough, hwx])

/-- Whether a repository's selected version serves the manifests that ask for it: from each
version that they ask for, the change to it needs no new major version, and both have one
major number. Anything else is E0605 (versions.compatible-selections). -/
def Agree (api : Version → Api S) (asked : Version → Prop) (chosen : Version) : Prop :=
  ∀ v, asked v → v.major = chosen.major ∧ (api v).change (api chosen) ≠ .major

/-- A program without E0605 checks as its packages did one by one. A package that checked
against the version that its manifest asks for checks against the one selected, and names
and calls what it did, when the version selected leaves it alone in the ways of
`compatible` (versions.selection, versions.compatible-selections). -/
theorem selected_checks {published : List Ask} {asks : Ask → List Ask} {root : List Ask}
    {repo : String} {chosen asked : Version} {pkg : Version → Package S}
    (hs : selected published asks root repo = some chosen)
    (ha : Agree (fun v => (pkg v).api) (fun v => Asked published asks root ⟨repo, v⟩) chosen)
    (hr : Asked published asks root ⟨repo, asked⟩) (hok : ∀ v, (pkg v).Ok)
    {c : Caller S} (hh : HidesNothing (pkg asked) (pkg chosen))
    (hp : ProofsKept (pkg asked) (pkg chosen)) (hq : CallProofsKept (pkg asked) (pkg chosen))
    (hu : ∀ u ∈ c.calls, Unmoved (pkg asked) (pkg chosen) u.scope u.type u.method)
    (ho : ∀ o ∈ c.own, (pkg asked).NoneSeen o.type o.method →
      (pkg chosen).NoneSeen o.type o.method)
    (hs' : ∀ u ∈ c.queries, Unasked (pkg asked) (pkg chosen) u.1 u.2)
    (hc : c.Checks (pkg asked)) : asked ≤ chosen ∧ c.Checks (pkg chosen) :=
  ⟨(selected_iff.mp hs).2 _ hr,
    compatible (hok _) (hok _) (ha _ hr).2 hh hp hq hu ho hs' hc⟩

/-! ## A version that understates its change -/

/-- **A version whose major number understates its change is refused in both places**
(versions.checks-across-releases): written into a manifest it is E0604, and selected for a manifest
that asks for the version below it, E0605. Both read the two APIs and the two numbers, and nothing
of the release that wrote the version into a manifest.

Missing from versions.checks-across-releases: that every release computes the same API, and what
the two errors name. -/
theorem understated_refused {api : Version → Api S} {asked : Version → Prop} {v w : Version}
    (hm : v.major = w.major) (hc : (api v).change (api w) = .major) :
    ¬enough v w ((api v).change (api w)) ∧ (asked v → ¬Agree api asked w) := by
  refine ⟨fun h => ?_, fun ha h => (h v ha).2 hc⟩
  rw [hc] at h
  have h : v.major < w.major := h
  exact absurd hm (Nat.ne_of_lt h)

/-- A signature of the examples: its text, whether it takes `self`, and the fields of the type that
it stands for that a call can call. -/
structure Sig where
  text : String
  self : Bool := false
  calls : List String := []
  deriving DecidableEq, Repr

instance : Coe String Sig := ⟨fun text => { text }⟩

/-- Another package of the examples, `pool`, has a type `Job` with a field `run`. -/
instance : Signature Sig where
  takesSelf := Sig.self
  callable := Sig.calls
  others ty := if ty = (["pool"], "Job") then some ["run"] else none

/-- A package of one module `geo` with some items. -/
def geo (items : List (Item (Decl Sig))) : Package Sig :=
  { modules := [⟨["geo"], items, []⟩] }

/-- A `pub` function. -/
def pubFn (name : String) (sig : Sig) : Item (Decl Sig) := ⟨name, .fn, true, .fn sig {}⟩

/-- 1.0.0 has `area`, 1.1.0 removes it, and 1.2.0 adds `size` to 1.1.0. -/
def understated (v : Version) : Package Sig :=
  if v = ⟨1, 0, 0⟩ then geo [pubFn "area" "fn() -> i64", pubFn "len" "fn() -> i64"]
  else if v = ⟨1, 1, 0⟩ then geo [pubFn "len" "fn() -> i64"]
  else geo [pubFn "len" "fn() -> i64", pubFn "size" "fn() -> i64"]

/-- 1.1.0 understates its change, and is E0604 where a manifest would write it. 1.2.0 is
checked against 1.1.0 alone and passes. So a manifest can hold 1.2.0, and a program with
another that holds 1.0.0 needs the check of versions.compatible-selections, which finds that
`area` is gone: `history_keeps` needs every version to have passed, not only the two that
the manifests hold. -/
theorem understated_link :
    (understated ⟨1, 0, 0⟩).api.change (understated ⟨1, 1, 0⟩).api = .major ∧
      (understated ⟨1, 1, 0⟩).api.change (understated ⟨1, 2, 0⟩).api = .minor ∧
      (understated ⟨1, 0, 0⟩).api.change (understated ⟨1, 2, 0⟩).api = .major := by
  decide

example : enough ⟨1, 1, 0⟩ ⟨1, 2, 0⟩ .minor := .inr ⟨rfl, by decide⟩
example : ¬enough ⟨1, 0, 0⟩ ⟨1, 1, 0⟩ .major := by simp [enough]
/-- A new patch version is not enough for an added item. -/
example : ¬enough ⟨1, 1, 0⟩ ⟨1, 1, 1⟩ .minor := by simp [enough]

end Stilt.Names
