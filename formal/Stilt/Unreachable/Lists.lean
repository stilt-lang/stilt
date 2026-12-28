import Stilt.Exhaustive.Decide
import Stilt.Unreachable.Steps

/-!
# Lists for the arm under test

The steps of `Stilt.Unreachable.Steps` for lists. The algorithm takes the lengths up to `m` one by
one and the longer ones together, over their first `m` elements, so a pattern for exactly `n`
elements keeps what it matches only when `n` is at most `m`: the steps ask that no list pattern
at that place lists more (`Pattern.listed`).
-/

namespace Stilt

/-- What a list pattern matches: at least as many elements as it lists, no more when nothing
follows them, and each in its place. -/
private theorem matchOnList_inv : ∀ {ps : List Pattern} {r : ListRest} {vs : List Value},
    (matchOnList ps r vs).isSome = true → ps.length ≤ vs.length ∧
      (r = .exact → vs.length = ps.length) ∧ RowMatches ps (vs.take ps.length)
  | [], .exact, [], _ => ⟨Nat.le_refl _, fun _ => rfl, rfl⟩
  | [], .exact, _ :: _, h => by simp [matchOnList] at h
  | [], .any, _, _ | [], .bind _, _, _ =>
    ⟨Nat.zero_le _, fun h => (nomatch h), by rw [List.length_nil, List.take_zero]; rfl⟩
  | _ :: _, _, [], h => by simp [matchOnList] at h
  | p :: ps, r, v :: vs, h => by
    simp only [matchOnList] at h
    split at h
    · rename_i us us' hp hps
      obtain ⟨h₁, h₂, h₃⟩ := matchOnList_inv (ps := ps) (r := r) (vs := vs) (by simp [hps])
      refine ⟨Nat.succ_le_succ h₁, fun hr => congrArg Nat.succ (h₂ hr), ?_⟩
      rw [List.length_cons, List.take_succ_cons]
      exact rowMatches_cons.2 ⟨by simp [hp], h₃⟩
    · simp at h

/-- A list pattern's elements and a `_` for each value after them match the values. -/
private theorem rest_full {ps rest : List Pattern} {ws vs : List Value}
    (hp : patternsPlain ps = true) (hr : patternsPlain rest = true) (hl : ps.length ≤ ws.length)
    (h : RowMatches ps (ws.take ps.length)) (hm : RowMatches rest vs) :
    patternsPlain (ps ++ List.replicate (ws.length - ps.length) .wild ++ rest) = true ∧
      RowMatches (ps ++ List.replicate (ws.length - ps.length) .wild ++ rest) (ws ++ vs) := by
  refine ⟨by rw [patternsPlain_append, patternsPlain_append, hp, hr, patternsPlain_wilds]; rfl, ?_⟩
  refine (rowMatches_append _ _ (by simp; omega)).2 ⟨?_, hm⟩
  have hw := rowMatches_wilds (ws.drop ps.length)
  rw [List.length_drop] at hw
  have := (rowMatches_append _ _ (by simp; omega)).2 ⟨h, hw⟩
  rwa [List.take_append_drop] at this

/-- The rows for lists of `n` elements keep what a plain pattern matches of one. -/
theorem listRow_full (ws : List Value) :
    SpecFull (fun _ => True) (listRow ws.length false) (.list ws) ws
  | .wild, _, _, _, _, hr, _, hm | .bind _, _, _, _, _, hr, _, hm =>
    ⟨_, List.mem_singleton_self _, wilds_full hr hm⟩
  | .list ps .exact, rest, _, _, hp, hr, h, hm => by
    obtain ⟨hl, he, h'⟩ := matchOnList_inv (by simpa only [Pattern.matchOn] using h)
    have he := he rfl
    rw [← he, List.take_length] at h'
    exact ⟨ps ++ rest, by simp [listRow, he],
      parts_full (by simpa only [Pattern.plain] using hp) hr h' hm⟩
  | .list ps .any, rest, _, _, hp, hr, h, hm | .list ps (.bind _), rest, _, _, hp, hr, h, hm => by
    obtain ⟨hl, -, h'⟩ := matchOnList_inv (by simpa only [Pattern.matchOn] using h)
    exact ⟨_, by simp only [listRow, ite_eq_left hl]; exact List.mem_singleton_self _,
      rest_full (by simpa only [Pattern.plain] using hp) hr hl h' hm⟩
  | .or p q, rest, vs, _, hp, hr, h, hm =>
    or_full rfl (fun hp h => listRow_full ws p rest vs trivial hp hr h hm)
      (fun hp h => listRow_full ws q rest vs trivial hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .unit, _, _, _, _, _, h, _ | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ => by simp [Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

/-- The rows for lists longer than `m` keep what a plain pattern that lists at most `m` elements
matches of one. -/
theorem listRow_long_full (m : Nat) (ws : List Value) (hw : m < ws.length) :
    SpecFull (fun p => p.listed ≤ m) (listRow m true) (.list ws) (ws.take m)
  | .wild, _, _, _, _, hr, _, hm | .bind _, _, _, _, _, hr, _, hm => by
    have h := wilds_full (ws := ws.take m) hr hm
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hw)] at h
    exact ⟨_, List.mem_singleton_self _, h⟩
  | .list ps .exact, _, _, hg, _, _, h, _ => by
    obtain ⟨_, he, _⟩ := matchOnList_inv (by simpa only [Pattern.matchOn] using h)
    have he := he rfl
    simp only [Pattern.listed] at hg
    omega
  | .list ps .any, rest, _, hg, hp, hr, h, hm | .list ps (.bind _), rest, _, hg, hp, hr, h, hm => by
    obtain ⟨_, -, h'⟩ := matchOnList_inv (by simpa only [Pattern.matchOn] using h)
    simp only [Pattern.listed] at hg
    have hlen : (ws.take m).length = m := by rw [List.length_take]; omega
    have h'' : RowMatches ps ((ws.take m).take ps.length) := by
      rwa [List.take_take, Nat.min_eq_left hg]
    have := rest_full (by simpa only [Pattern.plain] using hp) hr (by omega) h'' hm
    rw [hlen] at this
    exact ⟨_, by simp only [listRow, ite_eq_left hg]; exact List.mem_singleton_self _, this⟩
  | .or p q, rest, vs, hg, hp, hr, h, hm => by
    simp only [Pattern.listed] at hg
    exact or_full rfl
      (fun hp h => listRow_long_full m ws hw p rest vs (by show p.listed ≤ m; omega) hp hr h hm)
      (fun hp h => listRow_long_full m ws hw q rest vs (by show q.listed ≤ m; omega) hp hr h hm) hp h
  | .int _, _, _, _, _, _, h, _ | .str _, _, _, _, _, _, h, _ | .bool _, _, _, _, _, _, h, _
  | .unit, _, _, _, _, _, h, _ | .tuple _, _, _, _, _, _, h, _ | .record _ _, _, _, _, _, _, h, _
  | .variant _ _ _, _, _, _, _, _, h, _ => by simp [Pattern.matchOn] at h
  | .const _ _, _, _, _, hp, _, _, _ => by simp [Pattern.plain] at hp

/-- No first pattern lists more elements than `firstListed` says. -/
theorem listed_le_firstListed {Q : Rows} {p : Pattern} {rest : List Pattern} (h : p :: rest ∈ Q) :
    p.listed ≤ firstListed Q := by
  have mono : ∀ (Q : Rows) (m : Nat), m ≤ Q.foldl
      (fun m row => match row with | p :: _ => max m p.listed | [] => m) m := by
    intro Q
    induction Q with
    | nil => exact fun m => Nat.le_refl m
    | cons row Q ih =>
      intro m
      cases row with
      | nil => exact ih m
      | cons q _ => exact Nat.le_trans (Nat.le_max_left m q.listed) (ih _)
  have : ∀ (Q : Rows) (m : Nat), p :: rest ∈ Q → p.listed ≤ Q.foldl
      (fun m row => match row with | p :: _ => max m p.listed | [] => m) m := by
    intro Q
    induction Q with
    | nil => exact fun _ h => nomatch h
    | cons row Q ih =>
      intro m h
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right m p.listed) (mono Q _)
      · exact ih _ h
  exact this Q 0 h

end Stilt
