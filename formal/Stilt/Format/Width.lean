import Stilt.Format.OneLine

/-!
# A construct that fits ends within 100 columns

`group_on_line` follows `render` through a group from its first token: when `layoutOf` puts it on
one line, its text has no line break, and its last token ends within 100 columns.
-/

namespace Stilt.Format

open Stilt.Lexical

/-- Opening groups changes nothing else of where the text is. -/
theorem openGroups_eq (outside : Bool) (is : List Item) (gs : List Group) : ∀ s : Pos,
    ∃ os, openGroups outside is gs s = { s with opened := os } := by
  induction gs with
  | nil => exact fun s => ⟨s.opened, rfl⟩
  | cons g gs ih =>
    intro s
    obtain ⟨os, h⟩ := ih { s with opened := ⟨layoutOf s outside g is, 0, g⟩ :: s.opened }
    exact ⟨os, h⟩

/-- The column where a token begins, when the line breaks before it and when it doesn't. -/
def startOf (s : Pos) (here : Bool) (i : Item) : Nat :=
  if here then 2 * s.levelOf i else s.col + i.space.toNat

/-- What stands before a token puts it at its column. -/
theorem gapOf_col {r : Role} {here : Bool} {s : Pos} {i : Item} :
    (gapOf (some r) here s i).2.col = startOf s here i
      ∧ (gapOf (some r) here s i).2.opened = s.opened := by
  unfold gapOf startOf
  cases here
  · cases i.space <;> simp
  · simp [Pos.broken]

theorem runWidth_cons {i : Item} {is : List Item} (h : i.token.mayGo = false) :
    runWidth (i :: is) = i.width + runWidth is := by simp [runWidth, h]

/-- **A construct goes on one line when the whole line fits in 100 columns**
(syntax.format.line-width). `i` is the first token of a group of `n + 1` tokens that `layoutOf` puts
on one line, which it does when nothing in the group makes a line break and the line fits. Then its
tokens follow each other on the line of the first, and the last ends within 100 columns, unless the
group is in one that is on one line, of which this holds.

Missing from syntax.format.line-width: that no line is longer when a break could make it shorter,
the closing bracket of a broken list, on a line of its own, and the comma after its last element,
which `render` writes where the line breaks after it, a chain of calls, and a call whose last
argument is a closure. -/
theorem group_on_line {last : Trivia} {r : Role} {s : Pos} {i : Item} {is : List Item} {g : Group}
    {gs : List Group} {n : Nat} (hg : i.groups = g :: gs) (ho : i.groups.any (·.owned) = false)
    (hs : g.size = n + 1) (hf : ∀ j ∈ i :: is.take n, j.Free) (hn : Nested (i :: is.take n))
    (hlen : n ≤ is.length) (hm : i.token.mayGo = false)
    (hl : ∀ j, (is.take n).getLast? = some j → j.token.mayGo = false)
    (h1 : layoutOf s (breaks s i is) g (i :: is) = .oneLine) :
    ∃ (gap : Text) (r' : Role) (t : Pos), render last (some r) s (i :: is)
        = gap ++ (i.token.text ++ onLine (is.take n)) ++ render last (some r') t (is.drop n)
      ∧ t.col = startOf s (breaks s i is) i + (i.token.text ++ onLine (is.take n)).length
      ∧ (s.opened.head?.any (·.layout = .oneLine) = false → t.col ≤ lineWidth) := by
  have hi := hf i (.head _)
  have hlt : (is.take n).length = n := by simp [hlen]
  have hrun : (i :: is).take g.size = i :: is.take n := by rw [hs]; rfl
  -- The groups that begin with the first token.
  have hopen : OnOne (n + 1) (openGroups (breaks s i is) (i :: is) i.groups s).opened := by
    rw [hg]
    unfold openGroups
    refine (OnOne.open (fun g' hg' j hj => ?_) ?_).1
    · have hle := hn.1 g' (hg ▸ .tail _ hg')
      rw [hlt] at hle
      have : (i :: is).take g'.size = (i :: is.take n).take g'.size := by
        rw [show i :: is.take n = (i :: is).take (n + 1) from rfl, List.take_take,
          Nat.min_eq_left hle]
      exact hf j (List.mem_of_mem_take (this ▸ hj))
    · exact ⟨[], ⟨_, 0, g⟩, s.opened, rfl, (fun _ h => nomatch h), h1, by simp [hs]⟩
  obtain ⟨os, he⟩ := openGroups_eq (breaks s i is) (i :: is) i.groups s
  rw [he] at hopen
  -- The first token, and the others.
  have hgap := gapOf_col (r := r) (here := breaks s i is) (s := { s with opened := os }) (i := i)
  have hr : render last (some r) s (i :: is)
      = (gapOf (some r) (breaks s i is) { s with opened := os } i).1 ++ i.token.text
        ++ render last (some i.token.role)
          ((((gapOf (some r) (breaks s i is) { s with opened := os } i).2.past
            (placed (gapOf (some r) (breaks s i is) { s with opened := os } i).2.inner
              i.token.text)).bracket i.token.role).advance.close) is := by
    rw [render.eq_2]
    simp only [he, ho, hm, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [written_one _ _ hi.2]
  generalize gapOf (some r) (breaks s i is) { s with opened := os } i = gap at hgap hr
  have hcol : (((gap.2.past (placed gap.2.inner i.token.text)).bracket
      i.token.role).advance.close).col
        = startOf s (breaks s i is) i + i.token.text.length := by
    simp only [Pos.close, Pos.advance, (past_opened ..).2]
    rw [past_col hi.2, hgap.1]
    rfl
  have ho' : g.owned = false := by
    simp only [hg, List.any_cons, Bool.or_eq_false_iff] at ho
    exact ho.1
  have width : s.opened.head?.any (·.layout = .oneLine) = false →
      startOf s (breaks s i is) i + (i.token.text ++ onLine (is.take n)).length ≤ lineWidth := by
    intro hh
    have := (layoutOf_fits h1).2 ho' hh
    rw [hrun, runWidth_cons hm, ← length_onLine, Item.width] at this
    rw [List.length_append]
    unfold startOf
    omega
  cases n with
  | zero =>
    refine ⟨gap.1, _, _, by simpa [onLine] using hr, by simpa [onLine] using hcol, fun hh => ?_⟩
    rw [hcol]
    simpa [onLine] using width hh
  | succ n =>
    have hopen' : OnOne (is.take (n + 1)).length
        (((gap.2.past (placed gap.2.inner i.token.text)).bracket
          i.token.role).advance.close).opened := by
      rw [hlt]
      refine OnOne.close ?_
      rw [(past_opened ..).1, hgap.2]
      exact hopen
    obtain ⟨r', t, hrr, hct⟩ := render_run (last := last) (rest := is.drop (n + 1))
      (is.take (n + 1)) i.token.role _ hopen' (fun j hj => hf j (.tail _ hj)) hn.2 hl
    rw [List.take_append_drop] at hrr
    refine ⟨gap.1, r', t, by rw [hr, hrr]; simp, ?_, fun hh => ?_⟩
    · rw [hct, hcol, List.length_append, Nat.add_assoc]
    · rw [hct, hcol, Nat.add_assoc, ← List.length_append]
      exact width hh

end Stilt.Format
