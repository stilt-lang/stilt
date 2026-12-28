import Stilt.Format.Width

/-!
# A construct that doesn't fit breaks at each of its gaps

`line_begins` says what a gap that breaks writes. `render_through` follows the open groups through a
run of tokens whose own groups end in it: after the run, the groups around it are open as before. So
each gap that belongs to a broken group breaks (`own_gap_breaks`), whatever stands before it in the
group and however that is laid out.
-/

namespace Stilt.Format

open Stilt.Lexical

/-! ## What a gap that breaks writes -/

theorem gapLines_ends (n : Nat) (opens closes : Bool) (ls : List Line) :
    gapLines n opens closes ls = [] ∨ ∃ a, gapLines n opens closes ls = a ++ ['\n'] := by
  have all : ∀ ls : List Line, (ls.flatMap fun
      | .blank => ['\n']
      | .comment w => indent n ++ w ++ ['\n']) = []
      ∨ ∃ a, (ls.flatMap fun
        | .blank => ['\n']
        | .comment w => indent n ++ w ++ ['\n']) = a ++ ['\n'] := by
    intro ls
    rcases List.eq_nil_or_concat ls with rfl | ⟨ls, l, rfl⟩
    · exact .inl rfl
    · refine .inr ?_
      rw [List.concat_eq_append, List.flatMap_append]
      cases l with
      | blank => exact ⟨_, rfl⟩
      | comment w =>
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨_, (List.append_assoc _ _ _).symm⟩
  exact all _

/-- **A token whose gap breaks begins a line**, after its indentation. -/
theorem line_begins {last : Trivia} {r : Role} {s : Pos} {i : Item} {is : List Item}
    (hb : i.brk = .always ∨ i.brk = .soft ∧ stays s.opened = false ∧ i.groups.any (·.owned) = false)
    (hm : i.token.mayGo = false) :
    ∃ a level rest, render last (some r) s (i :: is)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 i.token.text) ++ rest)) := by
  have ho : breaks s i is = true := by
    rcases hb with hb | hb
    · simp [breaks, hb]
    · simp [breaks, hb.1, hb.2.1]
  have hh : ∀ t : Pos, (if i.groups.any (·.owned) then breaks t i is else true) = true := by
    intro t
    rcases hb with hb | hb
    · simp [breaks, hb]
    · simp [hb.2.2]
  rw [render.eq_2]
  simp only [ho, hh, hm, Bool.false_and, Bool.false_eq_true, ite_false, gapOf, ite_true]
  generalize openGroups true (i :: is) i.groups s = s'
  unfold lineBreak
  simp only
  generalize hg : gapLines _ _ _ _ = g
  have := hg ▸ gapLines_ends ..
  rcases this with rfl | ⟨a, rfl⟩
  · exact ⟨_, s'.levelOf i, _, by simp [Pos.broken]; rfl⟩
  · exact ⟨ending i.token.trivia ++ '\n' :: a, s'.levelOf i, _, by simp [Pos.broken]; rfl⟩

/-! ## The groups around a run -/

/-- An open group, `n` tokens later. -/
def Opened.later (n : Nat) (o : Opened) : Opened := { o with before := o.before + n }

def Opened.ended (o : Opened) : Bool := o.group.size ≤ o.before

theorem Opened.later_zero (os : List Opened) : os.map (Opened.later 0) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [List.map_cons, ih]; rfl

theorem Opened.later_later (m n : Nat) (os : List Opened) :
    (os.map (Opened.later m)).map (Opened.later n) = os.map (Opened.later (m + n)) := by
  rw [List.map_map]
  congr 1
  funext o
  simp [Opened.later, Nat.add_assoc]

theorem openGroups_stack (outside : Bool) (is : List Item) (gs : List Group) : ∀ s : Pos,
    ∃ new, (openGroups outside is gs s).opened = new ++ s.opened
      ∧ ∀ o ∈ new, o.before = 0 ∧ o.group ∈ gs := by
  induction gs with
  | nil => exact fun s => ⟨[], rfl, fun _ h => nomatch h⟩
  | cons g gs ih =>
    intro s
    obtain ⟨new, he, hn⟩ := ih { s with opened := ⟨layoutOf s outside g is, 0, g⟩ :: s.opened }
    refine ⟨new ++ [⟨layoutOf s outside g is, 0, g⟩], ?_, fun o ho => ?_⟩
    · unfold openGroups
      rw [he, List.append_assoc]
      rfl
    · rcases List.mem_append.1 ho with ho | ho
      · exact ⟨(hn o ho).1, .tail _ (hn o ho).2⟩
      · rw [List.mem_singleton.1 ho]
        exact ⟨rfl, .head _⟩

theorem dropWhile_all {α : Type} {p : α → Bool} : ∀ {as : List α}, (∀ a ∈ as, p a = true) →
    as.dropWhile p = []
  | [], _ => rfl
  | a :: as, h => by
    rw [List.dropWhile_cons_of_pos (h a (.head _))]
    exact dropWhile_all fun b hb => h b (.tail _ hb)

/-- Groups that end are closed, down to the first that goes on. -/
theorem closed_stack {inner outer : List Opened}
    (ho : ∀ o, outer.head? = some o → o.ended = false) :
    (inner ++ outer).dropWhile Opened.ended = inner.dropWhile Opened.ended ++ outer := by
  have : outer.dropWhile Opened.ended = outer := by
    cases outer with
    | nil => rfl
    | cons o os => rw [List.dropWhile_cons_of_neg (by simp [ho o rfl])]
  rw [List.dropWhile_append, this]
  split
  · rename_i h
    rw [List.isEmpty_iff.1 h, List.nil_append]
  · rfl

/-- The groups open after a token. -/
theorem opened_after (s : Pos) (ls : List Text) (r : Role) :
    (((s.past ls).bracket r).advance.close).opened
      = (s.opened.map (Opened.later 1)).dropWhile Opened.ended := by
  simp only [Pos.close, Pos.advance, (past_opened ..).1]
  rfl

/-- After a run of tokens whose groups end in it, the groups around it are open as before, that many
tokens later. `inner` holds the groups that began before the run and end in it. -/
theorem render_through {last : Trivia} {rest : List Item} {outer : List Opened} :
    ∀ (run : List Item) (r : Role) (s : Pos) (inner : List Opened),
      s.opened = inner ++ outer → (∀ o ∈ inner, o.group.size ≤ o.before + run.length) →
      (∀ o, outer.head? = some o → o.before + run.length < o.group.size) → Nested run →
      (∀ i, run.getLast? = some i → i.token.mayGo = false) → (run = [] → inner = []) →
        ∃ (a : Text) (r' : Role) (t : Pos), render last (some r) s (run ++ rest)
            = a ++ render last (some r') t rest
          ∧ t.opened = outer.map (Opened.later run.length)
  | [], r, s, inner, hs, _, _, _, _, hi => by
    refine ⟨[], r, s, rfl, ?_⟩
    rw [hs, hi rfl, List.nil_append, List.length_nil, Opened.later_zero]
  | i :: run, r, s, inner, hs, hin, hout, hn, hl, _ => by
    have next : ∀ (u : Pos) (inner' : List Opened),
        u.opened = inner' ++ outer.map (Opened.later 1) →
        (∀ o ∈ inner', o.group.size ≤ o.before + run.length) → (run = [] → inner' = []) →
          ∃ (a : Text) (r' : Role) (t : Pos), render last (some i.token.role) u (run ++ rest)
              = a ++ render last (some r') t rest
            ∧ t.opened = outer.map (Opened.later (run.length + 1)) := by
      intro u inner' hu hin' hi'
      obtain ⟨a, r', t, he, ht⟩ := render_through (last := last) (rest := rest)
        (outer := outer.map (Opened.later 1)) run i.token.role u inner' hu hin' (by
          intro o ho
          rw [List.head?_map] at ho
          obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 ho
          have := hout o' ho'
          simp only [List.length_cons] at this
          simp only [Opened.later]
          omega) hn.2 (fun j hj => hl j (by
            cases run with
            | nil => cases hj
            | cons k ks => simpa using hj)) hi'
      exact ⟨a, r', t, he, by rw [ht, Opened.later_later, Nat.add_comm]⟩
    rw [List.cons_append, render.eq_2]
    simp only
    generalize ho : openGroups _ _ i.groups s = s'
    obtain ⟨new, hnew, hsz⟩ := openGroups_stack (breaks s i (run ++ rest)) (i :: (run ++ rest))
      i.groups s
    rw [ho, hs, ← List.append_assoc] at hnew
    have all : ∀ o ∈ (new ++ inner).map (Opened.later 1),
        o.group.size ≤ o.before + run.length := by
      intro o ho
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      simp only [Opened.later]
      rcases List.mem_append.1 ho' with h | h
      · have := hn.1 _ (hsz o' h).2
        have := (hsz o' h).1
        omega
      · have := hin o' h
        simp only [List.length_cons] at this
        omega
    split
    · rename_i hm
      simp only [Bool.and_eq_true] at hm
      refine next _ ((new ++ inner).map (Opened.later 1)) ?_ all ?_
      · simp only [Pos.advance, hnew, List.map_append]
        rfl
      · rintro rfl
        rw [hl i rfl] at hm
        cases hm.1
    · generalize hgap : gapOf _ _ s' i = gap
      have hgo : gap.2.opened = s'.opened := by rw [← hgap]; exact gapOf_col.2
      obtain ⟨a, r', t, he, ht⟩ := next
        (((gap.2.past (placed gap.2.inner i.token.text)).bracket i.token.role).advance.close)
        (((new ++ inner).map (Opened.later 1)).dropWhile Opened.ended)
        (by
          rw [opened_after, hgo, hnew, List.map_append]
          refine closed_stack fun o ho => ?_
          rw [List.head?_map] at ho
          obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 ho
          have := hout o' ho'
          simp only [List.length_cons] at this
          exact decide_eq_false (by simp only [Opened.later]; omega))
        (fun o ho => all o (List.dropWhile_subset _ ho)) (by
          rintro rfl
          exact dropWhile_all fun o ho => decide_eq_true (all o ho))
      exact ⟨gap.1 ++ written gap.2.level (placed gap.2.inner i.token.text) ++ a, r', t,
        by rw [he]; simp, ht⟩

/-- **A construct that doesn't fit breaks at each of its gaps** (syntax.format.line-width). `j` is a
token of the group `g`, after a gap that belongs to the group itself: the groups that began before
it in `g` have ended. When `g` is broken, `j` begins a line. -/
theorem own_gap_breaks {last : Trivia} {rest run : List Item} {r : Role} {s : Pos} {j : Item}
    {g : Group} {n : Nat} {inner outer : List Opened}
    (hs : s.opened = inner ++ ⟨.broken, n, g⟩ :: outer)
    (hin : ∀ o ∈ inner, o.group.size ≤ o.before + run.length) (hg : n + run.length < g.size)
    (hn : Nested run) (hl : ∀ i, run.getLast? = some i → i.token.mayGo = false)
    (hi : run = [] → inner = []) (hj : j.brk = .soft) (ho : j.groups.any (·.owned) = false)
    (hm : j.token.mayGo = false) :
    ∃ a level b, render last (some r) s (run ++ j :: rest)
      = a ++ '\n' :: (indent level ++ (written level (placed 0 j.token.text) ++ b)) := by
  obtain ⟨a, r', t, he, ht⟩ := render_through (last := last) (rest := j :: rest) run r s inner hs
    hin (by intro o ho; cases ho; exact hg) hn hl hi
  obtain ⟨a', level, b, hb⟩ := line_begins (last := last) (r := r') (s := t) (i := j) (is := rest)
    (.inr ⟨hj, by rw [ht]; rfl, ho⟩) hm
  exact ⟨a ++ a', level, b, by rw [he, hb]; simp⟩

end Stilt.Format
