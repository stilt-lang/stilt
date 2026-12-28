import Stilt.Coverage.Message

/-!
# Rows that come again

The algorithm's rows count as a set: `useful_same` proves that two lists with the same rows, in
any order and however often each, get the same answer, and a witness that the message writes in
the same way. So an implementation may keep each row once, and answer the same question once,
which stops the family of `Stilt.Coverage.Cost` from doubling: both halves of a split leave the
same rows for the columns after it, once the rows that come twice are kept once.

A witness may differ in one place, which the message writes `_`: for a value that none of the
column's patterns names, `Pat.other` lists the names in the order of the rows.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- Two answers are the same to who reads the message: both run out of fuel, both find nothing
left, or their witnesses are written with the same patterns. -/
def Answer.Same : Answer → Answer → Prop
  | .out, .out | .no, .no => True
  | .yes w, .yes w' => w.map Pat.shown = w'.map Pat.shown
  | _, _ => False

theorem Answer.Same.rfl : ∀ {a : Answer}, a.Same a
  | .out | .no => trivial
  | .yes _ => Eq.refl _

/-- Two lists hold the same rows. -/
def SameRows (rows rows' : List (List Pat)) : Prop := ∀ r, r ∈ rows ↔ r ∈ rows'

private theorem patsShown_map : ∀ ps : List Pat, patsShown ps = ps.map Pat.shown
  | [] => Eq.refl _
  | _ :: ps => by rw [patsShown, patsShown_map ps, List.map_cons]

theorem Answer.Same.rebuild {c : Ctor} {k : Nat} {a b : Answer} (h : a.Same b) :
    (a.rebuild c k).Same (b.rebuild c k) := by
  cases a <;> cases b <;> try exact h
  simp only [Answer.Same] at h
  simp only [Answer.rebuild, Answer.Same, List.map_cons, List.map_drop, h, List.cons.injEq, and_true]
  cases c <;> simp only [Pat.shown, patsShown_map, List.map_take, h]

theorem Answer.Same.after {p q : Pat} {a b : Answer} (h : a.Same b) (hp : p.shown = q.shown) :
    (a.after p).Same (b.after q) := by
  cases a <;> cases b <;> simp_all [Answer.Same, Answer.after]

theorem firstYes_same {α : Type} {f g : α → Answer} : ∀ {l : List α},
    (∀ a ∈ l, (f a).Same (g a)) → (firstYes f l).Same (firstYes g l)
  | [], _ => trivial
  | a :: as, h => by
    have ha := h a List.mem_cons_self
    have ih := firstYes_same fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [firstYes]
    cases hf : f a <;> cases hg : g a <;> simp_all [Answer.Same]

theorem SameRows.any {rows rows' : List (List Pat)} (h : SameRows rows rows') (f : List Pat → Bool) :
    rows.any f = rows'.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun r => and_congr_left fun _ => h r

theorem SameRows.filterMap {α : Type} {rows rows' : List (List Pat)} (h : SameRows rows rows')
    (f : List Pat → Option α) (a : α) : a ∈ rows.filterMap f ↔ a ∈ rows'.filterMap f := by
  simp only [List.mem_filterMap]
  exact exists_congr fun r => and_congr_left fun _ => h r

theorem SameRows.expand {rows rows' : List (List Pat)} (h : SameRows rows rows') :
    SameRows (expand rows) (expand rows') := by
  intro r
  simp only [Coverage.expand, List.mem_flatMap]
  exact exists_congr fun r => and_congr_left fun _ => h r

/-- The length from which no pattern tells lists apart is a maximum, so it is that of the set. -/
theorem longest_le {rows : List (List Pat)} {q : Pat} {k : Nat} : longest rows q ≤ k ↔
    q.reach ≤ k ∧ ∀ p rest, p :: rest ∈ rows → p.reach ≤ k := by
  induction rows with
  | nil => simp [longest]
  | cons r rows ih =>
    cases r with
    | nil => simpa [longest] using ih
    | cons p rest =>
      have : longest ((p :: rest) :: rows) q = max p.reach (longest rows q) := rfl
      rw [this, Nat.max_le, ih]
      constructor
      · rintro ⟨hp, hq, h⟩
        refine ⟨hq, fun p' rest' h' => ?_⟩
        rcases List.mem_cons.1 h' with he | h'
        · cases he; exact hp
        · exact h _ _ h'
      · rintro ⟨hq, h⟩
        exact ⟨h _ _ List.mem_cons_self, hq, fun p' rest' h' => h _ _ (List.mem_cons_of_mem _ h')⟩

theorem SameRows.longest {rows rows' : List (List Pat)} (h : SameRows rows rows') (q : Pat) :
    longest rows q = longest rows' q := by
  have : ∀ k, Coverage.longest rows q ≤ k ↔ Coverage.longest rows' q ≤ k := by
    intro k
    simp only [longest_le, h _]
  exact Nat.le_antisymm ((this _).2 (Nat.le_refl _)) ((this _).1 (Nat.le_refl _))

theorem SameRows.contains {rows rows' : List (List Pat)} (h : SameRows rows rows') (c : Ctor) :
    (heads rows).contains c = (heads rows').contains c := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact h.filterMap _ c

theorem SameRows.missing {rows rows' : List (List Pat)} (h : SameRows rows rows')
    (cs : Option (List (Ctor × List Ty))) :
    (missing cs (heads rows)).shown = (missing cs (heads rows')).shown := by
  have he : (heads rows).isEmpty = (heads rows').isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
      List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun c => not_congr (h.filterMap _ c)
  simp only [Coverage.missing, he, h.contains]
  split
  · rfl
  · cases cs with
    | none => rfl
    | some cs => rfl

/-- **Rows that come again, or in another order, change nothing** (patterns.algorithm): the
algorithm gives the same answer, and a witness that the message writes in the same way. -/
theorem useful_same (D : Decls) : ∀ (n : Nat) {τs : List Ty} {rows rows' : List (List Pat)}
    {q : List Pat}, SameRows rows rows' →
    (useful D n τs rows q).Same (useful D n τs rows' q)
  | 0, _, _, _, _, _ => trivial
  | n + 1, τs, rows₀, rows₀', q, h₀ => by
    have h := h₀.expand
    cases τs with
    | nil => rw [useful, useful, h.any] <;> first | exact .rfl | exact fun _ _ _ _ h => nomatch h
    | cons τ τs =>
      cases q with
      | nil => rw [useful, useful, h.any] <;> first | exact .rfl | exact fun _ _ _ _ _ h => nomatch h
      | cons p rest =>
        rw [useful_cons, useful_cons, h.any]
        split
        · exact .rfl
        clear h₀
        generalize expand rows₀ = rows at h ⊢
        generalize expand rows₀' = rows' at h ⊢
        have hs : ∀ c, (split D n τ τs rows p rest c).Same (split D n τ τs rows' p rest c) := by
          intro c
          simp only [split]
          split
          · exact (useful_same D n (h.filterMap _)).rebuild
          · exact .rfl
        have hd : (useful D n τs (defaults rows) rest).Same (useful D n τs (defaults rows') rest) :=
          useful_same D n (h.filterMap _)
        cases p with
        | or a b => exact firstYes_same fun p' _ => useful_same D n h
        | other ks => exact .rfl
        | «prefix» ps =>
          simp only [step, h.longest]
          split
          · exact firstYes_same fun c _ => hs c
          · exact .rfl
        | ctor c ps =>
          simp only [step, h.longest]
          split
          · exact firstYes_same fun c _ => hs c
          · exact hs c
        | wild =>
          simp only [step, h.longest, h.contains]
          split
          · exact firstYes_same fun c _ => hs c
          split
          · exact firstYes_same fun c _ => hs c.1
          · exact hd.after (h.missing (ctorsOf D τ))

/-- Whether anything is left doesn't depend on rows that come again. -/
theorem useful_same_no {n : Nat} {τs : List Ty} {rows rows' : List (List Pat)} {q : List Pat}
    (h : SameRows rows rows') : useful D n τs rows q = .no ↔ useful D n τs rows' q = .no := by
  have := useful_same D n (τs := τs) (q := q) h
  cases ha : useful D n τs rows q <;> cases hb : useful D n τs rows' q <;>
    simp_all [Answer.Same]

end Stilt.Coverage
