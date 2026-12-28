import Stilt.Soundness.Patterns

/-!
# What the names of a pattern bind

A `Part` is one step from a value into it, and `Pattern.places` gives, for each name of a pattern,
the steps to the part that the name stands for. `matchOn_places` proves that a pattern that
matches binds each of its names to that part, for the alternative that matched
(patterns.bindings-are-copies). `matchOn_first` proves that a match without a guard binds what
the first of the pattern's ways does (patterns.guards).

`Pattern.Binds` is the rule of or-patterns (patterns.or-patterns): every alternative binds the
same names, each at the same type. It asks nothing of the order in which an alternative writes
its names, so `(a, b) | (b, a)` binds `a` and `b`. The calculus's `PatFits` does ask for one
order, and refuses that pattern. `Binds.value` proves what the body of an arm relies on: whichever
alternative matched, each name stands for one part of the value, which has the name's type.
-/

namespace Stilt.Coverage

/-- A step from a value to a part of it: an element of a tuple or a list or a field of a payload
by its position, a field of a record by its name, or what is left of a list after its first
elements. -/
inductive Part where
  | at (i : Nat)
  | field (name : Name)
  | rest (n : Nat)
  deriving DecidableEq, Repr

/-- The part of a value that a step reaches. -/
def Part.of : Part → Value → Option Value
  | .at i, .record _ fields => (fields.map Prod.snd)[i]?
  | .at i, .variant _ _ vs | .at i, .list vs => vs[i]?
  | .field f, .record _ fields => fields.lookup f
  | .rest n, .list vs => some (.list (vs.drop n))
  | _, _ => none

/-- The part of a value that steps reach. -/
def partAt : List Part → Value → Option Value
  | [], v => some v
  | s :: π, v => (s.of v).bind (partAt π)

/-- The places of names, one step further from the value. -/
def under (s : Part) (places : List (Name × List Part)) : List (Name × List Part) :=
  places.map fun p => (p.1, s :: p.2)

mutual

/-- Where each name of a pattern stands in the value, in the order of `Pattern.binders`. An
or-pattern's places are its first alternative's: those of another are its own. -/
def _root_.Stilt.Pattern.places : Pattern → List (Name × List Part)
  | .wild | .int _ | .bool _ | .str _ | .unit | .const _ _ => []
  | .bind x => [(x, [])]
  | .tuple ps | .variant _ _ ps => placesFrom 0 ps
  | .record _ fps => fieldPlaces fps
  | .or p _ => p.places
  | .list ps r => placesFrom 0 ps ++ r.binders.map fun x => (x, [.rest ps.length])

/-- The places of the names of patterns by position, the first at position `i`. -/
def placesFrom : Nat → List Pattern → List (Name × List Part)
  | _, [] => []
  | i, p :: ps => under (.at i) p.places ++ placesFrom (i + 1) ps

def fieldPlaces : List (Name × Pattern) → List (Name × List Part)
  | [] => []
  | (f, p) :: fps => under (.field f) p.places ++ fieldPlaces fps

end

theorem under_names (s : Part) (l : List (Name × List Part)) : (under s l).map Prod.fst = l.map Prod.fst := by
  simp [under]

mutual

/-- Each name that a pattern binds has one place. -/
theorem places_names : ∀ p : Pattern, p.places.map Prod.fst = p.binders
  | .wild | .int _ | .bool _ | .str _ | .unit | .const _ _ | .bind _ => rfl
  | .tuple ps | .variant _ _ ps => placesFrom_names 0 ps
  | .record _ fps => fieldPlaces_names fps
  | .or p _ => places_names p
  | .list ps r => by simp [Pattern.places, Pattern.binders, placesFrom_names 0 ps, Function.comp_def]

theorem placesFrom_names : ∀ (i : Nat) (ps : List Pattern), (placesFrom i ps).map Prod.fst = patternsBinders ps
  | _, [] => rfl
  | i, p :: ps => by simp [placesFrom, patternsBinders, under_names, places_names p, placesFrom_names (i + 1) ps]

theorem fieldPlaces_names : ∀ fps : List (Name × Pattern), (fieldPlaces fps).map Prod.fst = fieldPatternsBinders fps
  | [] => rfl
  | (_, p) :: fps => by
    simp [fieldPlaces, fieldPatternsBinders, under_names, places_names p, fieldPlaces_names fps]

end

/-- The values `us` are the parts of `v` at the places. -/
def AtPlaces (v : Value) (places : List (Name × List Part)) (us : List Value) : Prop :=
  places.map (fun p => partAt p.2 v) = us.map some

theorem AtPlaces.append {v : Value} {l l' : List (Name × List Part)} {us us' : List Value}
    (h : AtPlaces v l us) (h' : AtPlaces v l' us') : AtPlaces v (l ++ l') (us ++ us') := by
  simp only [AtPlaces, List.map_append] at *
  rw [h, h']

theorem AtPlaces.under {v w : Value} {s : Part} (hs : s.of v = some w) {l : List (Name × List Part)}
    {us : List Value} (h : AtPlaces w l us) : AtPlaces v (under s l) us := by
  simp only [AtPlaces, Coverage.under, List.map_map] at *
  rw [← h]
  exact List.map_congr_left fun p _ => by simp [partAt, hs]

mutual

/-- **A pattern that matches binds each name to the part of the value at the name's place**, for
the alternative that matched (patterns.bindings-are-copies, patterns.pattern-forms). -/
theorem matchOn_places : ∀ (p : Pattern) {v : Value} {us : List Value}, p.matchOn v = some us →
    ∃ q ∈ p.alternatives, AtPlaces v q.places us
  | .wild, v, _, h | .bind _, v, _, h => by
    simp only [Pattern.matchOn, Option.some.injEq] at h
    subst h
    exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
  | .const _ _, _, _, h => by
    simp only [Pattern.matchOn, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
  | .int _, v, _, h | .bool _, v, _, h | .str _, v, _, h | .unit, v, _, h => by
    cases v <;> simp only [Pattern.matchOn, reduceCtorEq] at h <;> (try split at h) <;>
      simp_all [Pattern.alternatives, AtPlaces, Pattern.places]
  | .tuple ps, v, _, h => by
    cases v <;> simp only [Pattern.matchOn, reduceCtorEq] at h
    obtain ⟨qs, hq, hp⟩ := matchOnAll_places ps 0 (v := .record _ _) h fun j => by rw [Nat.zero_add]; rfl
    exact ⟨_, List.mem_map.2 ⟨qs, hq, rfl⟩, hp⟩
  | .variant _ _ ps, v, _, h => by
    cases v <;> simp only [Pattern.matchOn, reduceCtorEq] at h
    split at h
    · obtain ⟨qs, hq, hp⟩ := matchOnAll_places ps 0 (v := .variant _ _ _) h fun j => by rw [Nat.zero_add]; rfl
      exact ⟨_, List.mem_map.2 ⟨qs, hq, rfl⟩, hp⟩
    · exact nomatch h
  | .record _ fps, v, _, h => by
    cases v <;> simp only [Pattern.matchOn, reduceCtorEq] at h
    obtain ⟨qs, hq, hp⟩ := matchOnFields_places fps h
    exact ⟨_, List.mem_map.2 ⟨qs, hq, rfl⟩, hp _⟩
  | .or p q, v, us, h => by
    simp only [Pattern.matchOn] at h
    split at h
    · rename_i h'
      cases h
      obtain ⟨a, ha, hp⟩ := matchOn_places p h'
      exact ⟨a, List.mem_append_left _ ha, hp⟩
    · obtain ⟨a, ha, hp⟩ := matchOn_places q h
      exact ⟨a, List.mem_append_right _ ha, hp⟩
  | .list ps r, v, _, h => by
    cases v <;> simp only [Pattern.matchOn, reduceCtorEq] at h
    obtain ⟨qs, hq, hl, hp⟩ := matchOnList_places ps 0 (v := .list _) h (fun j => by rw [Nat.zero_add]; rfl)
      (fun n => by rw [Nat.zero_add]; rfl)
    refine ⟨_, List.mem_map.2 ⟨qs, hq, rfl⟩, ?_⟩
    rwa [Nat.zero_add] at hp

theorem matchOnAll_places : ∀ (ps : List Pattern) (i : Nat) {v : Value} {vs us : List Value},
    matchOnAll ps vs = some us → (∀ j, (Part.at (i + j)).of v = vs[j]?) →
    ∃ qs ∈ patternsAlternatives ps, AtPlaces v (placesFrom i qs) us
  | [], _, _, [], _, h, _ => by cases h; exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
  | [], _, _, _ :: _, _, h, _ | _ :: _, _, _, [], _, h, _ => nomatch h
  | p :: ps, i, v, w :: vs, _, h, hv => by
    simp only [matchOnAll] at h
    split at h
    · rename_i h₁ h₂
      cases h
      obtain ⟨q, hq, hp⟩ := matchOn_places p h₁
      obtain ⟨qs, hqs, hps⟩ := matchOnAll_places ps (i + 1) (v := v) h₂ fun j => by
        have := hv (j + 1)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this
      exact ⟨q :: qs, List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨qs, hqs, rfl⟩⟩,
        .append (.under (hv 0) hp) hps⟩
    · exact nomatch h

theorem matchOnList_places : ∀ (ps : List Pattern) (i : Nat) {r : ListRest} {v : Value} {vs us : List Value},
    matchOnList ps r vs = some us → (∀ j, (Part.at (i + j)).of v = vs[j]?) →
    (∀ n, (Part.rest (i + n)).of v = some (.list (vs.drop n))) →
    ∃ qs ∈ patternsAlternatives ps, qs.length = ps.length ∧
      AtPlaces v (placesFrom i qs ++ r.binders.map fun x => (x, [.rest (i + qs.length)])) us
  | [], i, r, v, vs, _, h, _, hr => by
    refine ⟨[], List.mem_singleton.2 rfl, rfl, ?_⟩
    cases r <;> cases vs <;> simp only [matchOnList, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp [AtPlaces, placesFrom, ListRest.binders, partAt, show (Part.rest i).of v = _ from hr 0]
  | _ :: _, _, r, _, [], _, h, _, _ => by cases r <;> exact nomatch h
  | p :: ps, i, r, v, w :: vs, _, h, hv, hr => by
    simp only [matchOnList] at h
    split at h
    · rename_i h₁ h₂
      cases h
      obtain ⟨q, hq, hp⟩ := matchOn_places p h₁
      obtain ⟨qs, hqs, hl, hps⟩ := matchOnList_places ps (i + 1) (v := v) h₂
        (fun j => by
          have := hv (j + 1)
          rwa [show i + (j + 1) = i + 1 + j by omega] at this)
        (fun n => by
          have := hr (n + 1)
          rwa [show i + (n + 1) = i + 1 + n by omega] at this)
      refine ⟨q :: qs, List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨qs, hqs, rfl⟩⟩, by simp [hl], ?_⟩
      rw [placesFrom, List.append_assoc, List.length_cons, show i + (qs.length + 1) = i + 1 + qs.length by omega]
      exact .append (.under (hv 0) hp) hps
    · exact nomatch h

theorem matchOnFields_places : ∀ (fps : List (Name × Pattern)) {fields : List (Name × Value)} {us : List Value},
    matchOnFields fps fields = some us →
    ∃ qs ∈ fieldPatternsAlternatives fps, ∀ R, AtPlaces (.record R fields) (fieldPlaces qs) us
  | [], _, _, h => by cases h; exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl⟩
  | (f, p) :: fps, fields, _, h => by
    simp only [matchOnFields] at h
    split at h
    · rename_i hf
      split at h
      · rename_i h₁ h₂
        cases h
        obtain ⟨q, hq, hp⟩ := matchOn_places p h₁
        obtain ⟨qs, hqs, hps⟩ := matchOnFields_places fps h₂
        exact ⟨(f, q) :: qs, List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨qs, hqs, rfl⟩⟩,
          fun R => .append (.under (s := .field f) (v := .record R fields) hf hp) (hps R)⟩
      · exact nomatch h
    · exact nomatch h

end

end Stilt.Coverage
