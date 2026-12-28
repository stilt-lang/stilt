import Stilt.Format.Ink

/-!
# A construct that fits goes on one line

`render_group` follows `render` through a group whose layout is one line: its tokens are written one
after the other, each with the space that its kind asks for and no comma that may be left out, so
no gap of the group breaks, nor any gap of the groups in it. `fits_width` says that the group and
what must stay on its line then end within 100 columns.
-/

namespace Stilt.Format

open Stilt.Lexical

/-- A token written on the line of the one before it. -/
def Item.onLine (i : Item) : Text :=
  if i.token.mayGo then [] else (if i.space then [' '] else []) ++ i.token.text

/-- A run of tokens written on one line. -/
def onLine (is : List Item) : Text := is.flatMap Item.onLine

/-- Nothing makes the line break at a token. -/
def Item.Free (i : Item) : Prop := i.forced = false ∧ '\n' ∉ i.token.text

/-- The groups of a run of tokens end in it. -/
def Nested : List Item → Prop
  | [] => True
  | i :: is => (∀ g ∈ i.groups, g.size ≤ is.length + 1) ∧ Nested is

theorem length_onLine (is : List Item) : (onLine is).length = runWidth is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [onLine, List.flatMap_cons, List.length_append, ← onLine, ih, runWidth, runWidth,
      List.map_cons, List.sum_cons]
    congr 1
    unfold Item.onLine Item.width
    split
    · rfl
    · cases i.space <;> simp [Nat.add_comm]

theorem runFree_of {owned : Bool} {is : List Item} (h : ∀ i ∈ is, i.Free) :
    runFree owned is = true := by
  simp only [runFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨fun i hi => (h i ?_).1, fun i hi => by simpa using (h i hi).2⟩
  split at hi
  · exact hi
  · exact List.mem_of_mem_tail hi

/-- The open groups from the innermost to one, `o`, that has `n` tokens or more to go, all on one
line. -/
def OnOne (n : Nat) (os : List Opened) : Prop :=
  ∃ inner o outer, os = inner ++ o :: outer ∧ (∀ p ∈ inner, p.layout = .oneLine)
    ∧ o.layout = .oneLine ∧ o.before + n ≤ o.group.size

theorem OnOne.stays {n : Nat} {os : List Opened} (h : OnOne n os) : stays os = true := by
  obtain ⟨inner, o, outer, rfl, hi, ho, _⟩ := h
  cases inner with
  | nil => simp [Format.stays, ho]
  | cons p inner => simp [Format.stays, hi p (.head _)]

theorem OnOne.head {n : Nat} {os : List Opened} (h : OnOne n os) :
    os.head?.any (·.layout = .oneLine) = true := by
  obtain ⟨inner, o, outer, rfl, hi, ho, _⟩ := h
  cases inner with
  | nil => simp [ho]
  | cons p inner => simp [hi p (.head _)]

theorem OnOne.breaks {n : Nat} {s : Pos} {i : Item} {is : List Item} (h : OnOne n s.opened)
    (hf : i.forced = false) : breaks s i is = false := by
  simp only [Item.forced, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
  unfold Format.breaks
  rw [hf.1, h.stays]
  cases hb : i.brk <;> simp_all

theorem OnOne.open {n : Nat} {outside : Bool} {is : List Item} {gs : List Group} {s : Pos}
    (hg : ∀ g ∈ gs, ∀ i ∈ is.take g.size, i.Free) (h : OnOne n s.opened) :
    OnOne n (openGroups outside is gs s).opened ∧ (openGroups outside is gs s).col = s.col := by
  induction gs generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons g gs ih =>
    unfold openGroups
    have hl : layoutOf s outside g is = .oneLine := by
      simp [layoutOf, runFree_of (hg g (.head _)), h.head]
    refine ih (fun g hm => hg g (.tail _ hm)) ?_
    obtain ⟨inner, o, outer, he, hi, ho, hn⟩ := h
    refine ⟨⟨_, 0, g⟩ :: inner, o, outer, by rw [he]; rfl, fun p hp => ?_, ho, hn⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hl
    · exact hi p hp

theorem OnOne.close {n : Nat} {s : Pos} (h : OnOne (n + 2) s.opened) :
    OnOne (n + 1) s.advance.close.opened := by
  obtain ⟨inner, o, outer, he, hi, ho, hn⟩ := h
  have ho' : ¬ o.group.size ≤ o.before + 1 := by omega
  simp only [Pos.advance, Pos.close, he, List.map_append, List.map_cons]
  clear he
  induction inner with
  | nil =>
    rw [List.map_nil, List.nil_append, List.dropWhile_cons_of_neg (by simpa using ho')]
    exact ⟨[], _, _, rfl, (fun _ h => nomatch h), ho, by simp only; omega⟩
  | cons p inner ih =>
    rw [List.map_cons, List.cons_append, List.dropWhile_cons]
    split
    · exact ih fun q hq => hi q (.tail _ hq)
    · refine ⟨_ :: inner.map _, _, _, rfl, fun q hq => ?_, ho, by simp only; omega⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hi p (.head _)
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hi q' (.tail _ hq')

theorem OnOne.mono {m n : Nat} {os : List Opened} (h : OnOne n os) (hm : m ≤ n) : OnOne m os := by
  obtain ⟨inner, o, outer, he, hi, ho, hn⟩ := h
  exact ⟨inner, o, outer, he, hi, ho, by omega⟩

theorem past_col {s : Pos} {w : Text} (h : '\n' ∉ w) :
    (s.past (placed s.inner w)).col = s.col + w.length := by
  unfold placed
  rw [splitLines_one h]
  simp only [Pos.past]
  split <;> simp_all

theorem past_opened (s : Pos) (ls : List Text) (r : Role) :
    ((s.past ls).bracket r).opened = s.opened ∧ ((s.past ls).bracket r).col = (s.past ls).col := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- One token of a group on one line. -/
theorem render_item {last : Trivia} {r : Role} {s : Pos} {i : Item} {is : List Item} {n : Nat}
    (hs : OnOne (n + 1) s.opened) (hi : i.Free)
    (hg : ∀ g ∈ i.groups, ∀ j ∈ (i :: is).take g.size, j.Free)
    (hn : i.token.mayGo = true → n ≠ 0 ∧ ∀ j js, is = j :: js → j.Free) :
    ∃ t : Pos, render last (some r) s (i :: is)
        = i.onLine ++ render last (some i.token.role) t is
      ∧ t.col = s.col + i.onLine.length ∧ (n ≠ 0 → OnOne n t.opened) := by
  have hb := hs.breaks (is := is) hi.1
  have ho := OnOne.open (outside := false) hg hs
  have hh := ho.1.breaks (is := is) hi.1
  rw [render.eq_2]
  simp only [hb]
  generalize openGroups false (i :: is) i.groups s = s' at ho hh ⊢
  rw [← ho.2]
  have ho := ho.1
  have adv : n ≠ 0 → OnOne n s'.advance.opened := by
    intro hn
    obtain ⟨inner, o, outer, he, hi, ho, hn'⟩ := ho
    let next (o : Opened) : Opened := { o with before := o.before + 1 }
    refine ⟨inner.map next, next o, outer.map next, by simp [Pos.advance, he, next],
      fun p hp => ?_, ho, by simp only [next]; omega⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact hi p' hp'
  simp only [hh, ite_self]
  by_cases hm : i.token.mayGo = true
  · have hn := hn hm
    have next : (is.head?.any fun j => breaks s'.advance j is.tail) = false := by
      cases is with
      | nil => rfl
      | cons j js => simpa using (adv hn.1).breaks (hn.2 j js rfl).1
    refine ⟨s'.advance, ?_, by simp [Item.onLine, hm, Pos.advance], adv⟩
    simp [next, hm, Item.onLine]
  · have hm : i.token.mayGo = false := by simpa using hm
    have hg1 : (gapOf (some r) false s' i).1 = if i.space then [' '] else [] := by
      unfold gapOf
      cases i.space <;> rfl
    have hg2 : (gapOf (some r) false s' i).2.col = s'.col + i.space.toNat
        ∧ (gapOf (some r) false s' i).2.opened = s'.opened := by
      unfold gapOf
      cases i.space <;> exact ⟨rfl, rfl⟩
    simp only [hm, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [written_one _ _ hi.2, hg1]
    generalize (gapOf (some r) false s' i).2 = u at hg2 ⊢
    refine ⟨((u.past (placed u.inner i.token.text)).bracket i.token.role).advance.close,
      by simp [Item.onLine, hm], ?_, fun hn => ?_⟩
    · simp only [Pos.close, Pos.advance, (past_opened ..).2]
      rw [past_col hi.2, hg2.1]
      cases hsp : i.space <;> simp [Item.onLine, hm, hsp] <;> omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine OnOne.close ?_
      rw [(past_opened ..).1, hg2.2]
      exact ho

/-- **A run of tokens in a group on one line is written on one line** (syntax.format.line-width):
each token after the one before, without the commas that may be left out, wherever groups begin and
end in it. -/
theorem render_run {last : Trivia} {rest : List Item} : ∀ (is : List Item) (r : Role) (s : Pos),
    OnOne is.length s.opened → (∀ i ∈ is, i.Free) → Nested is →
      (∀ i, is.getLast? = some i → i.token.mayGo = false) →
        ∃ (r' : Role) (t : Pos), render last (some r) s (is ++ rest)
            = onLine is ++ render last (some r') t rest
          ∧ t.col = s.col + (onLine is).length
  | [], r, s, _, _, _, _ => ⟨r, s, rfl, rfl⟩
  | i :: is, r, s, hs, hf, hn, hl => by
    have hg : ∀ g ∈ i.groups, ∀ j ∈ (i :: (is ++ rest)).take g.size, j.Free := by
      intro g hg j hj
      have : (i :: (is ++ rest)).take g.size = (i :: is).take g.size :=
        List.take_append_of_le_length (l₁ := i :: is) (by simpa using hn.1 g hg)
      exact hf j (List.mem_of_mem_take (this ▸ hj))
    obtain ⟨t, he, hc, ho⟩ := render_item (last := last) (r := r) (n := is.length) hs
      (hf i (.head _)) hg (fun hm => by
        cases is with
        | nil => exact absurd hm (by simp [hl i rfl])
        | cons j js => exact ⟨by simp, fun k ks h => by cases h; exact hf _ (.tail _ (.head _))⟩)
    cases is with
    | nil => exact ⟨_, t, by simpa [onLine] using he, by simpa [onLine] using hc⟩
    | cons j js =>
      obtain ⟨r', u, he', hc'⟩ := render_run (last := last) (rest := rest) (j :: js) _ t
        (ho (by simp)) (fun k hk => hf k (.tail _ hk)) hn.2 (fun k hk => hl k (by simpa using hk))
      have ho : onLine (i :: j :: js) = i.onLine ++ onLine (j :: js) := by simp [onLine]
      refine ⟨r', u, ?_, ?_⟩
      · rw [List.cons_append, he, he', ho, List.append_assoc]
      · rw [hc', hc, ho, List.length_append, Nat.add_assoc]

/-! ## What a layout on one line says -/

theorem of_ite_oneLine {p : Prop} [Decidable p] {x : Layout} (hx : x ≠ .oneLine)
    (h : (if p then .oneLine else x) = .oneLine) : p := by
  by_cases hp : p
  · exact hp
  · rw [ite_eq_right hp] at h; exact absurd h hx

theorem ite_ne_oneLine {p : Prop} [Decidable p] :
    (if p then Layout.hugging else .broken) ≠ .oneLine := by
  split <;> exact nofun

/-- What must fit on a line ends within its columns. -/
theorem fits_width {tied col inner : Nat} {is : List Item} (h : fits tied col inner is = true) :
    col ≤ lineWidth := by
  cases is with
  | nil => simpa [fits] using h
  | cons i is =>
    unfold fits at h
    split at h
    · cases h
    · omega

/-- A group on one line is free of breaks, and is in one on one line or ends within 100 columns. -/
theorem layoutOf_fits {s : Pos} {outside : Bool} {g : Group} {i : Item} {is : List Item}
    (h : layoutOf s outside g (i :: is) = .oneLine) :
    runFree g.owned ((i :: is).take g.size) = true
      ∧ (g.owned = false → s.opened.head?.any (·.layout = .oneLine) = false →
        (if outside then 2 * s.levelOf i else s.col + i.space.toNat)
          + (runWidth ((i :: is).take g.size) - i.space.toNat) ≤ lineWidth) := by
  have := of_ite_oneLine (by
    cases g.hug with
    | none => exact nofun
    | some h => exact ite_ne_oneLine) h
  rw [Bool.and_eq_true, Bool.or_eq_true] at this
  refine ⟨this.1, fun ho hh => ?_⟩
  rcases this.2 with h | h
  · rw [hh] at h; cases h
  · have := fits_width h
    simpa [ho] using this

end Stilt.Format
