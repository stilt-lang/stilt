import Stilt.Library.Text

/-!
# The path functions of `std.fs`

`join`, `file_name`, `parent` and `extension` (std.fs-paths) on texts as lists of characters.
The natives they call are `starts_with` and `ends_with` of one character, and `rsplit_once` of
one, which splits a text at its last occurrence (std.str-search).
-/

namespace Stilt.Library.Paths

/-- `text.rsplit_once(c)`, for a separator of one character. -/
def rsplitOnce (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: text => match rsplitOnce c text with
    | some (head, tail) => some (x :: head, tail)
    | none => if x = c then some ([], text) else none

/-- It splits at the last occurrence, and gives nothing when there is none. -/
theorem rsplitOnce_none {c : Char} {text : List Char} : rsplitOnce c text = none ↔ c ∉ text := by
  induction text with
  | nil => simp [rsplitOnce]
  | cons x text ih =>
    unfold rsplitOnce
    cases h : rsplitOnce c text with
    | none =>
      have := ih.1 h
      by_cases hx : x = c
      · simp [hx]
      · simp [hx, this, Ne.symm hx]
    | some p =>
      have : c ∈ text := Decidable.byContradiction fun hc => by rw [ih.2 hc] at h; cases h
      simp [this]

theorem rsplitOnce_some {c : Char} {text head tail : List Char} :
    rsplitOnce c text = some (head, tail) ↔ text = head ++ c :: tail ∧ c ∉ tail := by
  induction text generalizing head tail with
  | nil => simp [rsplitOnce]
  | cons x text ih =>
    unfold rsplitOnce
    cases h : rsplitOnce c text with
    | none =>
      have hc := rsplitOnce_none.1 h
      constructor
      · intro he
        by_cases hx : x = c
        · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨by rw [hx]; rfl, hc⟩
        · simp [hx] at he
      · rintro ⟨he, ht⟩
        cases head with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [ite_eq_left he.1, he.2]
        | cons y head =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact absurd (by rw [he.2]; simp) hc
    | some p =>
      obtain ⟨head', tail'⟩ := p
      have h' := ih.1 h
      constructor
      · intro he
        cases he
        exact ⟨by rw [List.cons_append, ← h'.1], h'.2⟩
      · rintro ⟨he, ht⟩
        cases head with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          exact absurd (by rw [← he.2, h'.1]; simp) ht
        | cons y head =>
          simp only [List.cons_append, List.cons.injEq] at he
          have := (ih (head := head)).2 ⟨he.2, ht⟩
          rw [h] at this; cases this; rw [he.1]

/-- `fs.join(base, path)`. -/
def join (base path : List Char) : List Char :=
  if path.head? = some '/' ∨ base = [] then path
  else if base.getLast? = some '/' then base ++ path
  else base ++ '/' :: path

/-- `fs.file_name(path)`. -/
def fileName (path : List Char) : List Char :=
  match rsplitOnce '/' path with
  | some (_, name) => name
  | none => path

/-- `fs.parent(path)`. -/
def parent (path : List Char) : List Char :=
  match rsplitOnce '/' path with
  | none => []
  | some (head, _) =>
    if head.filter (· ≠ '/') = [] then head ++ ['/'] else Text.stripEnd '/' head

/-- `fs.extension(path)`. -/
def extension (path : List Char) : Option (List Char) :=
  match rsplitOnce '.' (fileName path) with
  | none => none
  | some (stem, ext) => if stem = [] then none else some ext

/-- Every path either has no `/`, or is a text, a `/` and a name without one, in one way. -/
theorem slash_cases (path : List Char) :
    '/' ∉ path ∨ ∃ head name, path = head ++ '/' :: name ∧ '/' ∉ name := by
  cases h : rsplitOnce '/' path with
  | none => exact .inl (rsplitOnce_none.1 h)
  | some p => exact .inr ⟨p.1, p.2, rsplitOnce_some.1 h⟩

/-- `file_name` is the text after the last `/`, `""` when the path ends with one, and the whole
path when it has none (std.fs-paths). -/
theorem fileName_spec :
    (∀ path, '/' ∉ path → fileName path = path) ∧
      (∀ head name, '/' ∉ name → fileName (head ++ '/' :: name) = name) ∧
      ∀ path, path.getLast? = some '/' → fileName path = [] := by
  have h2 : ∀ head name, '/' ∉ name → fileName (head ++ '/' :: name) = name := by
    intro head name h
    unfold fileName; rw [rsplitOnce_some.2 ⟨rfl, h⟩]
  refine ⟨fun path h => ?_, h2, fun path h => ?_⟩
  · unfold fileName; rw [rsplitOnce_none.2 h]
  · obtain ⟨head, rfl⟩ := List.getLast?_eq_some_iff.1 h
    exact h2 head [] (by simp)

/-- `parent` is `""` for a path without a `/`. Otherwise it is the text up to the last `/`
without the `/`s that end it, or that text when it is only `/`s (std.fs-paths). -/
theorem parent_spec :
    (∀ path, '/' ∉ path → parent path = []) ∧
      (∀ k name, '/' ∉ name →
        parent (List.replicate k '/' ++ '/' :: name) = List.replicate (k + 1) '/') ∧
      ∀ dir k name, dir ≠ [] → dir.getLast? ≠ some '/' → '/' ∉ name →
        parent (dir ++ List.replicate k '/' ++ '/' :: name) = dir := by
  refine ⟨fun path h => ?_, fun k name h => ?_, fun dir k name hd hl h => ?_⟩
  · unfold parent; rw [rsplitOnce_none.2 h]
  · unfold parent
    rw [rsplitOnce_some.2 ⟨rfl, h⟩]
    simp only []
    rw [ite_eq_left (by simp), List.replicate_succ']
  · unfold parent
    rw [rsplitOnce_some.2 ⟨rfl, h⟩]
    simp only []
    obtain ⟨c, hc⟩ : ∃ c, dir.getLast? = some c := by
      cases hg : dir.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hd
      | some c => exact ⟨c, rfl⟩
    have hcs : c ≠ '/' := fun h => hl (by rw [hc, h])
    have hm : c ∈ dir := List.mem_of_getLast? hc
    rw [ite_eq_right (fun h => by
      have := List.filter_eq_nil_iff.1 h c (List.mem_append_left _ hm)
      simp [hcs] at this)]
    obtain ⟨⟨n, hn⟩, he⟩ := Text.stripEnd_spec '/' (dir ++ List.replicate k '/')
    generalize Text.stripEnd '/' (dir ++ List.replicate k '/') = r at *
    clear h hm hc hcs
    induction k generalizing n with
    | zero =>
      cases n with
      | zero => simpa using hn.symm
      | succ n =>
        refine absurd ?_ hl
        rw [List.replicate_zero, List.append_nil] at hn
        rw [hn, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
    | succ k ih =>
      cases n with
      | zero =>
        refine absurd ?_ he
        rw [List.replicate_zero, List.append_nil] at hn
        rw [← hn, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
      | succ n =>
        rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc, ← List.append_assoc] at hn
        exact ih n (List.append_inj_left' hn rfl)

/-- `extension` is the text after the last `.` of the file name, unless the name has none or
that `.` is its first character (std.fs-paths). -/
theorem extension_spec :
    (∀ path, '.' ∉ fileName path → extension path = none) ∧
      (∀ path ext, fileName path = '.' :: ext → '.' ∉ ext → extension path = none) ∧
      ∀ path stem ext, fileName path = stem ++ '.' :: ext → stem ≠ [] → '.' ∉ ext →
        extension path = some ext := by
  refine ⟨fun path h => ?_, fun path ext h he => ?_, fun path stem ext h hs he => ?_⟩
  · unfold extension; rw [rsplitOnce_none.2 h]
  · unfold extension; rw [h, rsplitOnce_some.2 (show '.' :: ext = [] ++ '.' :: ext ∧ _ from ⟨rfl, he⟩)]; rfl
  · unfold extension; rw [rsplitOnce_some.2 ⟨h, he⟩]
    simp only []
    rw [ite_eq_right hs]

/-- What `join` gives has the file name of `path`, and an absolute `path` or an empty `base`
leaves `path` alone (std.fs-paths). -/
theorem join_spec (base path : List Char) :
    (path.head? = some '/' ∨ base = [] → join base path = path) ∧
      (path.head? ≠ some '/' → base ≠ [] → base.getLast? = some '/' → join base path = base ++ path) ∧
      (path.head? ≠ some '/' → base ≠ [] → base.getLast? ≠ some '/' →
        join base path = base ++ '/' :: path) ∧
      fileName (join base path) = fileName path := by
  have h1 : path.head? = some '/' ∨ base = [] → join base path = path := fun h => ite_eq_left h
  have h2 : path.head? ≠ some '/' → base ≠ [] → base.getLast? = some '/' →
      join base path = base ++ path := fun h h' h'' => by
    unfold join; rw [ite_eq_right (by simp [h, h']), ite_eq_left h'']
  have h3 : path.head? ≠ some '/' → base ≠ [] → base.getLast? ≠ some '/' →
      join base path = base ++ '/' :: path := fun h h' h'' => by
    unfold join; rw [ite_eq_right (by simp [h, h']), ite_eq_right h'']
  refine ⟨h1, h2, h3, ?_⟩
  have name : ∀ dir, fileName (dir ++ '/' :: path) = fileName path := by
    intro dir
    rcases slash_cases path with hp | ⟨head, tail, rfl, ht⟩
    · rw [fileName_spec.2.1 _ _ hp, fileName_spec.1 _ hp]
    · rw [fileName_spec.2.1 _ _ ht,
        show dir ++ '/' :: (head ++ '/' :: tail) = (dir ++ '/' :: head) ++ '/' :: tail by simp,
        fileName_spec.2.1 _ _ ht]
  by_cases h : path.head? = some '/' ∨ base = []
  · rw [h1 h]
  · have hp : path.head? ≠ some '/' := fun h' => h (.inl h')
    have hb : base ≠ [] := fun h' => h (.inr h')
    by_cases hl : base.getLast? = some '/'
    · obtain ⟨dir, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      rw [h2 hp hb hl, List.append_assoc]; exact name dir
    · rw [h3 hp hb hl]; exact name base

/-- The examples of the paragraph and of the source. -/
example : parent "a/b".toList = "a".toList ∧ parent "/a".toList = "/".toList ∧
    parent "b".toList = [] ∧ extension "a.tar.gz".toList = some "gz".toList ∧
    extension ".profile".toList = none ∧ join "a".toList "b.txt".toList = "a/b.txt".toList ∧
    join "a/".toList "b".toList = "a/b".toList ∧ join "a".toList "/etc".toList = "/etc".toList ∧
    fileName "a/".toList = [] := by decide

end Stilt.Library.Paths
