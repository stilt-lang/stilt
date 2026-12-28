import Stilt.Names.Numbers
import Stilt.Names.Sorted

/-!
# Dependencies by name

An entry's key is the name that the dependency's own manifest gives it, or the entry is
E0603 (packages.dependency-names), and two packages of one name are E0606
(packages.one-name-one-package). Together they make a dependency's name mean one package
through the whole program (`one_name`), which is what the names of modules rest on: the
modules of `csv` are `csv` and `csv.…` in every package that uses it.

The second part is the filling-in of an entry with its version and its hash
(packages.filling-in): what it writes, it never changes again.
-/

namespace Stilt.Names.Packages

/-- A manifest's entry: its key, and the package that it brings, by where that comes from:
a repository, whatever the version, or a directory. -/
structure Entry where
  key : String
  source : String
  deriving DecidableEq, Repr

/-- A program's packages, by their sources: the name that each one's own manifest gives it,
and its entries. -/
structure Program where
  name : String → Option String
  entries : String → List Entry
  root : List Entry

/-- An entry of a manifest of the program: the root's, or that of a package which arrives
through one. -/
inductive Program.Has (P : Program) : Entry → Prop
  | root {e} : e ∈ P.root → P.Has e
  | step {e f} : P.Has e → f ∈ P.entries e.source → P.Has f

/-- No entry is E0603: each key is the name that its package gives itself
(packages.dependency-names). -/
def Program.KeysOk (P : Program) : Prop := ∀ e, P.Has e → P.name e.source = some e.key

/-- No two packages of the program have one name: no E0606 (packages.one-name-one-package). -/
def Program.NamesOk (P : Program) : Prop :=
  ∀ e f, P.Has e → P.Has f → P.name e.source = P.name f.source → e.source = f.source

/-- One key brings one package, wherever in the program it is written, and one package has
one key: its name (packages.dependency-names, packages.one-name-one-package). -/
theorem one_name {P : Program} (hk : P.KeysOk) (hn : P.NamesOk) {e f : Entry} (he : P.Has e)
    (hf : P.Has f) : e.key = f.key ↔ e.source = f.source := by
  constructor
  · exact fun h => hn e f he hf (by rw [hk e he, hk f hf, h])
  · intro h
    have := (hk e he).symm.trans (h ▸ hk f hf)
    simpa using this

/-! ## Where E0606 is -/

/-- Two packages of one name among some, each by its name and its source. -/
def clash (ps : List (String × String)) : Bool :=
  ps.any fun p => ps.any fun q => p.1 = q.1 ∧ p.2 ≠ q.2

/-- The root's entry that E0606 is at, by its place, where `brings` gives the packages that
each entry brings, itself and those that arrive through it: the first that, with the
entries before it, brings two of one name (packages.one-name-one-package). -/
def clashAt (brings : List (List (String × String))) : Option Nat :=
  (List.range brings.length).find? fun n => clash (brings.take (n + 1)).flatten

theorem clash_iff {ps : List (String × String)} :
    clash ps = true ↔ ∃ p ∈ ps, ∃ q ∈ ps, p.1 = q.1 ∧ p.2 ≠ q.2 := by
  simp [clash]

/-- E0606 is reported exactly when two packages of the program have one name. -/
theorem clashAt_iff {brings : List (List (String × String))} :
    (∃ n, clashAt brings = some n) ↔ clash brings.flatten = true := by
  constructor
  · rintro ⟨n, h⟩
    have := List.find?_some h
    obtain ⟨p, hp, q, hq, e⟩ := clash_iff.mp this
    have sub : ∀ x ∈ (brings.take (n + 1)).flatten, x ∈ brings.flatten := fun x hx => by
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_take hl, hx⟩
    exact clash_iff.mpr ⟨p, sub p hp, q, sub q hq, e⟩
  · intro h
    cases hf : clashAt brings with
    | some n => exact ⟨n, rfl⟩
    | none =>
        have hne : brings ≠ [] := by rintro rfl; simp [clash] at h
        have hl : brings.length - 1 < brings.length := by
          have := List.length_pos_iff.mpr hne; omega
        have := List.find?_eq_none.mp hf (brings.length - 1) (List.mem_range.mpr hl)
        rw [Nat.sub_add_cancel (List.length_pos_iff.mpr hne), List.take_length] at this
        exact absurd h this

/-- And no entry before it brings two packages of one name with those before itself. -/
theorem clashAt_first {brings : List (List (String × String))} {n m : Nat}
    (h : clashAt brings = some n) (hm : m < n) :
    clash (brings.take (m + 1)).flatten = false := by
  obtain ⟨_, as, bs, hl, hno⟩ := List.find?_eq_some_iff_append.mp h
  have hlen : as.length = n := by
    have h1 : (List.range brings.length)[as.length]? = some n := by rw [hl]; simp
    have := List.getElem?_eq_some_iff.mp h1
    obtain ⟨_, h2⟩ := this
    simpa using h2
  have hmem : m ∈ as := by
    have h1 : (List.range brings.length)[m]? = as[m]? := by
      rw [hl]; exact List.getElem?_append_left (hlen ▸ hm)
    have hlt : m < brings.length := by
      have : as.length < (List.range brings.length).length := by rw [hl]; simp
      rw [List.length_range] at this
      omega
    rw [List.getElem?_range hlt] at h1
    exact List.mem_of_getElem? h1.symm
  simpa using hno m hmem

/-- The second entry brings another `text` than the first's. -/
example : clashAt [[("csv", "a/csv"), ("text", "a/text")], [("http", "b"), ("text", "c")],
    [("text", "d")]] = some 1 := by decide
example : clashAt [[("csv", "a/csv"), ("text", "a/text")], [("text", "a/text")]] = none := by
  decide

/-! ## Filling in -/

/-- An entry of a repository: its version and its hash, once they are written. -/
structure Pinned where
  repo : String
  version : Option Version := none
  hash : Option String := none
  deriving DecidableEq, Repr

/-- What a command writes into an entry, where `published` gives a repository's versions and
`hashOf` a version's content hash: the highest version when there is none, and the hash when
there is none (packages.filling-in). A repository with no version leaves the entry as it is.
The check of the version, which can refuse it, isn't here. -/
def fill (published : String → List Version) (hashOf : String → Version → String)
    (e : Pinned) : Pinned :=
  match e.version, e.hash with
  | some _, some _ => e
  | some v, none => { e with hash := some (hashOf e.repo v) }
  | none, _ => match Version.highest (published e.repo) with
      | some v => { e with version := some v, hash := some (hashOf e.repo v) }
      | none => e

/-- An entry with a version and a hash never changes, whatever is published since: no
command moves a dependency on its own (packages.filling-in).

Missing from packages.filling-in: the check of the version, which manifests are written, and
the edits that are refused. -/
theorem fill_full (published : String → List Version) (hashOf : String → Version → String)
    {e : Pinned} (hv : e.version.isSome) (hh : e.hash.isSome) :
    fill published hashOf e = e := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hh
  simp [fill, hv, hh]

/-- A version that the author wrote stays: only the hash is added. -/
theorem fill_version (published : String → List Version)
    (hashOf : String → Version → String) {e : Pinned} {v : Version} (hv : e.version = some v) :
    (fill published hashOf e).version = some v := by
  unfold fill
  cases e.hash <;> simp [hv]

/-- What one command filled in, the next leaves, though the repository published more in
between: the first command's versions are the program's until its author changes them. -/
theorem fill_once (published later : String → List Version)
    (hashOf : String → Version → String) (e : Pinned) (hp : published e.repo ≠ []) :
    fill later hashOf (fill published hashOf e) = fill published hashOf e := by
  obtain ⟨w, hw⟩ := Version.highest_isSome hp
  apply fill_full <;> unfold fill <;> cases hv : e.version <;> cases hh : e.hash <;>
    simp [hv, hh, hw]

end Stilt.Names.Packages
