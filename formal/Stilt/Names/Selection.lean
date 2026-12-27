import Stilt.Names.Numbers

/-!
# Selecting versions

A program's packages count at every version that a manifest of the program asks for,
transitively, and the selected version of a repository is the highest of them
(versions.selection). This file gives the walk over the manifests that finds these versions,
and proves that:

- it ends, on any manifests, those that ask for one another in a cycle included: `collect`
  is accepted by Lean only with the measure that shows it;
- it finds every version asked for, and nothing else (`mem_collect_iff`);
- so each repository has the version selected exactly when it is asked for, no manifest asks
  for a higher one, and there is one such version (`selected_iff`);
- the order in which manifests list their entries, and in which the walk follows them,
  changes nothing (`selected_order`);
- a version published upstream that no manifest asks for changes nothing
  (`selected_unpublished`), so only a change of a manifest changes a selection.

A repository's versions are finitely many, and a manifest's text is fixed by the version that
holds it, which its hash pins (packages.checked-content). `published` is the versions there
are, and `asks` the entries of each version's manifest. A path dependency has no version: its
entries count among the root's, so `root` holds the entries of the root's manifest and of
its path dependencies'.
-/

namespace Stilt.Names

/-- A version asked for: a repository and a version of it. -/
structure Ask where
  repo : String
  version : Version
  deriving DecidableEq, Repr

namespace Selection

/-- The versions that the manifests ask for, from the entries `todo` still to follow and
the versions `seen` already followed. A version that is not published can't be had, which
is E0601 (packages.fetch-failures), and leads no further. -/
def collect (published : List Ask) (asks : Ask → List Ask) (todo seen : List Ask) :
    List Ask :=
  match todo with
  | [] => seen
  | a :: todo =>
      if a ∈ published ∧ a ∉ seen then collect published asks (asks a ++ todo) (a :: seen)
      else collect published asks todo seen
termination_by ((published.filter (· ∉ seen)).length, todo.length)
decreasing_by
  · apply Prod.Lex.left
    rename_i h
    have e : published.filter (· ∉ a :: seen) =
        (published.filter (· ∉ seen)).filter (· ≠ a) := by
      rw [List.filter_filter]; congr 1; funext x; simp [not_or]
    rw [e]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨a, List.mem_filter.mpr ⟨h.1, by simpa using h.2⟩, by simp⟩
  · apply Prod.Lex.right; simp

/-- A version that some manifest of the program asks for: an entry of the root's, or one
of the manifest of a version asked for (versions.selection). -/
inductive Asked (published : List Ask) (asks : Ask → List Ask) (root : List Ask) : Ask → Prop
  | root {a} : a ∈ root → a ∈ published → Asked published asks root a
  | step {a b} : Asked published asks root a → b ∈ asks a → b ∈ published →
      Asked published asks root b

section

variable {published : List Ask} {asks : Ask → List Ask}

theorem collect_sound {root : List Ask} : ∀ (todo seen : List Ask),
    (∀ a ∈ todo, a ∈ published → Asked published asks root a) →
    (∀ a ∈ seen, Asked published asks root a) →
    ∀ a ∈ collect published asks todo seen, Asked published asks root a := by
  intro todo seen
  induction todo, seen using collect.induct published asks with
  | case1 seen => intro _ hs a ha; exact hs a (by simpa [collect] using ha)
  | case2 seen a todo h ih =>
      intro ht hs b hb
      rw [collect, ite_eq_left h] at hb
      have ha := ht a (by simp) h.1
      refine ih ?_ ?_ b hb
      · intro c hc hp
        rcases List.mem_append.mp hc with hc | hc
        · exact .step ha hc hp
        · exact ht c (by simp [hc]) hp
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · exact hs c hc
  | case3 seen a todo h ih =>
      intro ht hs b hb
      rw [collect, ite_eq_right h] at hb
      exact ih (fun c hc => ht c (by simp [hc])) hs b hb

/-- The walk keeps what it saw, follows what it had to, and leaves nothing unfollowed. -/
theorem collect_closed : ∀ (todo seen : List Ask),
    (∀ a ∈ seen, ∀ b ∈ asks a, b ∈ published → b ∈ seen ∨ b ∈ todo) →
    (∀ a ∈ seen, a ∈ collect published asks todo seen) ∧
    (∀ a ∈ todo, a ∈ published → a ∈ collect published asks todo seen) ∧
    (∀ a ∈ collect published asks todo seen, ∀ b ∈ asks a, b ∈ published →
      b ∈ collect published asks todo seen) := by
  intro todo seen
  induction todo, seen using collect.induct published asks with
  | case1 seen => intro h; simpa [collect] using h
  | case2 seen a todo h ih =>
      intro hs
      rw [collect, ite_eq_left h]
      obtain ⟨h1, h2, h3⟩ := ih (by
        intro c hc b hb hp
        rcases List.mem_cons.mp hc with rfl | hc
        · exact .inr (by simp [hb])
        · rcases hs c hc b hb hp with h | h
          · exact .inl (by simp [h])
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (by simp)
            · exact .inr (by simp [h]))
      refine ⟨fun c hc => h1 c (by simp [hc]), fun c hc hp => ?_, h3⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h1 c (by simp)
      · exact h2 c (by simp [hc]) hp
  | case3 seen a todo h ih =>
      intro hs
      rw [collect, ite_eq_right h]
      have hseen : a ∈ published → a ∈ seen := fun hp =>
        Classical.byContradiction fun hn => h ⟨hp, hn⟩
      obtain ⟨h1, h2, h3⟩ := ih (by
        intro c hc b hb hp
        rcases hs c hc b hb hp with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (hseen hp)
          · exact .inr h)
      refine ⟨h1, fun c hc hp => ?_, h3⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h1 c (hseen hp)
      · exact h2 c hc hp

/-- The walk finds the versions that the program's manifests ask for, and no other. -/
theorem mem_collect_iff {root : List Ask} {a : Ask} :
    a ∈ collect published asks root [] ↔ Asked published asks root a := by
  constructor
  · exact collect_sound root [] (fun a h hp => .root h hp) (by simp) a
  · intro h
    obtain ⟨_, h2, h3⟩ := collect_closed (published := published) (asks := asks) root []
      (by simp)
    induction h with
    | root h hp => exact h2 _ h hp
    | step _ hb hp ih => exact h3 _ ih _ hb hp

end

/-- The version selected of a repository: the highest of those that the walk finds. -/
def selected (published : List Ask) (asks : Ask → List Ask) (root : List Ask)
    (repo : String) : Option Version :=
  Version.highest (((collect published asks root []).filter (·.repo = repo)).map (·.version))

/-- The version selected is one that a manifest asks for, and no manifest asks for a higher
one: exactly that version, when the program asks for the repository at all
(versions.selection). -/
theorem selected_iff {published : List Ask} {asks : Ask → List Ask} {root : List Ask}
    {repo : String} {v : Version} :
    selected published asks root repo = some v ↔
      Asked published asks root ⟨repo, v⟩ ∧
        ∀ w, Asked published asks root ⟨repo, w⟩ → w ≤ v := by
  have mem : ∀ w, w ∈ ((collect published asks root []).filter (·.repo = repo)).map
      (·.version) ↔ Asked published asks root ⟨repo, w⟩ := by
    intro w
    rw [← mem_collect_iff]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨r, x⟩, ⟨h, rfl⟩, rfl⟩; exact h
    · exact fun h => ⟨⟨repo, w⟩, ⟨h, rfl⟩, rfl⟩
  unfold selected
  rw [Version.highest_iff, mem]
  exact and_congr_right fun _ => forall_congr' fun w => by rw [mem]

/-- Every repository that a manifest of the program asks for has a version selected. -/
theorem selected_exists {published : List Ask} {asks : Ask → List Ask} {root : List Ask}
    {a : Ask} (h : Asked published asks root a) :
    ∃ v, selected published asks root a.repo = some v ∧ a.version ≤ v := by
  have hne : ((collect published asks root []).filter (·.repo = a.repo)).map (·.version)
      ≠ [] := by
    refine List.ne_nil_of_mem (a := a.version) (List.mem_map.mpr ⟨a, ?_, rfl⟩)
    exact List.mem_filter.mpr ⟨mem_collect_iff.mpr h, by simp⟩
  obtain ⟨v, hv⟩ := Version.highest_isSome hne
  exact ⟨v, hv, (selected_iff.mp hv).2 _ h⟩

/-- Two selections agree when the versions asked for are the same. -/
theorem selected_congr {published published' : List Ask} {asks asks' : Ask → List Ask}
    {root root' : List Ask}
    (h : ∀ a, Asked published asks root a ↔ Asked published' asks' root' a) (repo : String) :
    selected published asks root repo = selected published' asks' root' repo := by
  apply Option.ext
  intro v
  rw [selected_iff, selected_iff, h]
  exact and_congr_right fun _ => forall_congr' fun w => by rw [h]

/-- Neither the order of the root's entries nor that of any other manifest's changes the
selection: only which entries there are does (versions.selection). -/
theorem selected_order {published : List Ask} {asks asks' : Ask → List Ask}
    {root root' : List Ask} (hr : ∀ a, a ∈ root ↔ a ∈ root')
    (ha : ∀ a b, b ∈ asks a ↔ b ∈ asks' a) (repo : String) :
    selected published asks root repo = selected published asks' root' repo := by
  refine selected_congr (fun a => ⟨fun h => ?_, fun h => ?_⟩) repo
  · induction h with
    | root h hp => exact .root ((hr _).mp h) hp
    | step _ hb hp ih => exact .step ih ((ha _ _).mp hb) hp
  · induction h with
    | root h hp => exact .root ((hr _).mpr h) hp
    | step _ hb hp ih => exact .step ih ((ha _ _).mpr hb) hp

/-- A version that a repository publishes and no manifest asks for changes no selection,
however high it is. So a program changes its versions only when a manifest changes
(versions.selection). -/
theorem selected_unpublished {published more : List Ask} {asks : Ask → List Ask}
    {root : List Ask} (hroot : ∀ a ∈ root, a ∈ published)
    (hasks : ∀ a ∈ published, ∀ b ∈ asks a, b ∈ published) (repo : String) :
    selected (published ++ more) asks root repo = selected published asks root repo := by
  refine selected_congr (fun a => ⟨fun h => ?_, fun h => ?_⟩) repo
  · have : Asked published asks root a ∧ a ∈ published := by
      induction h with
      | root h _ => exact ⟨.root h (hroot _ h), hroot _ h⟩
      | step _ hb _ ih =>
          have := hasks _ ih.2 _ hb
          exact ⟨.step ih.1 hb this, this⟩
    exact this.1
  · induction h with
    | root h hp => exact .root h (by simp [hp])
    | step _ hb hp ih => exact .step ih hb (by simp [hp])

/-- Asking for one more version lowers no selection: a dependency added to a manifest can
only raise the versions of the others. -/
theorem selected_monotone {published : List Ask} {asks : Ask → List Ask}
    {root more : List Ask} {repo : String} {v : Version}
    (h : selected published asks root repo = some v) :
    ∃ w, selected published asks (root ++ more) repo = some w ∧ v ≤ w := by
  have lift : ∀ a, Asked published asks root a → Asked published asks (root ++ more) a := by
    intro a ha
    induction ha with
    | root h hp => exact .root (by simp [h]) hp
    | step _ hb hp ih => exact .step ih hb hp
  exact selected_exists (lift _ (selected_iff.mp h).1)

/-! ## Examples -/

/-- Four repositories: `csv` 1.0.0 asks for `text` 1.1.0, and `http` 2.0.0 for `text` 1.2.0
and for `csv` itself, which asks for it back from 1.1.0. -/
def published : List Ask :=
  [⟨"csv", ⟨1, 0, 0⟩⟩, ⟨"csv", ⟨1, 1, 0⟩⟩, ⟨"http", ⟨2, 0, 0⟩⟩, ⟨"text", ⟨1, 0, 0⟩⟩,
    ⟨"text", ⟨1, 1, 0⟩⟩, ⟨"text", ⟨1, 2, 0⟩⟩, ⟨"text", ⟨1, 9, 0⟩⟩]

/-- What each version's manifest asks for. -/
def asks (a : Ask) : List Ask :=
  if a = ⟨"csv", ⟨1, 0, 0⟩⟩ then [⟨"text", ⟨1, 1, 0⟩⟩]
  else if a = ⟨"csv", ⟨1, 1, 0⟩⟩ then [⟨"http", ⟨2, 0, 0⟩⟩]
  else if a = ⟨"http", ⟨2, 0, 0⟩⟩ then [⟨"text", ⟨1, 2, 0⟩⟩, ⟨"csv", ⟨1, 0, 0⟩⟩]
  else []

/-- The highest version asked for, 1.2.0, and not the highest there is, 1.9.0. -/
example : selected published asks [⟨"text", ⟨1, 0, 0⟩⟩, ⟨"http", ⟨2, 0, 0⟩⟩] "text" =
    some ⟨1, 2, 0⟩ := by
  simp [selected, collect, published, asks, Version.highest, Version.max, Version.le_iff]

/-- A cycle of manifests ends the walk all the same. -/
example : selected published asks [⟨"csv", ⟨1, 1, 0⟩⟩] "csv" = some ⟨1, 1, 0⟩ := by
  simp [selected, collect, published, asks, Version.highest, Version.max, Version.le_iff]

/-- A repository that no manifest asks for has no version. -/
example : selected published asks [⟨"text", ⟨1, 0, 0⟩⟩] "csv" = none := by
  simp [selected, collect, published, asks, Version.highest]

end Selection

end Stilt.Names
