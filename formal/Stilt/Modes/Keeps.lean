import Stilt.Modes.Uniqueness

/-!
# What a walk finds it keeps

The walk of a binding (`Stilt.Modes.Uniqueness`) never forgets a shared write that it found,
nor a binding that it found shared: every step from a state `s` ends in a state that keeps what
`s` found (`Copies.Keeps`). So when the walk of a whole body finds no shared write of its
binding, and names no other binding shared, no point of it did: the verdict the facts give a
binding is the verdict at each of its modifications, the first fact that a proof that the
verdicts are right needs (`Expr.copies_keeps`).
-/

namespace Stilt

namespace Copies

/-- `t` keeps what `s` found: a shared write, and the bindings found shared. -/
def Keeps (s t : Copies) : Prop :=
  (s.shared = true → t.shared = true) ∧ s.mirrored ⊆ t.mirrored

namespace Keeps

variable {s t u : Copies}

theorem refl (s : Copies) : Keeps s s := ⟨id, List.Subset.refl _⟩

theorem trans (h₁ : Keeps s t) (h₂ : Keeps t u) : Keeps s u :=
  ⟨fun h => h₂.1 (h₁.1 h), List.Subset.trans h₁.2 h₂.2⟩

/-- A step that changes neither what was found keeps it. -/
theorem found (h : Keeps s t) (h₁ : u.shared = t.shared) (h₂ : u.mirrored = t.mirrored) :
    Keeps s u :=
  ⟨fun hs => h₁ ▸ h.1 hs, h₂ ▸ h.2⟩

theorem close (h : Keeps s t) (d : Nat) : Keeps s (t.close d) := h.found rfl rfl

theorem leave (h : Keeps s t) (k : Leave) : Keeps s (t.leave k) := h.found rfl rfl

theorem land (h : Keeps s t) (k : Leave) : Keeps s (t.land k) := h.found rfl rfl

theorem replace (h : Keeps s t) : Keeps s t.replace := h.found rfl rfl

theorem reshape (h : Keeps s t) (parts : List Part) : Keeps s (t.reshape parts) :=
  h.found rfl rfl

theorem give (h : Keeps s t) (y : Name) (k : Nat) (parts : List Part) :
    Keeps s (t.give y k parts) := h.found rfl rfl

theorem fresh (h : Keeps s t) : Keeps s t.fresh := h.found rfl rfl

theorem into (h : Keeps s t) (W : Writes) (y : Name) : Keeps s (t.into W y) := by
  unfold Copies.into
  split
  · exact h.fresh
  · exact h

theorem joinL (h : Keeps s t) (b : Copies) : Keeps s (t.join b) :=
  ⟨fun hs => by simp [Copies.join, h.1 hs], List.Subset.trans h.2 (List.subset_append_left _ _)⟩

theorem joinR (h : Keeps s t) (a : Copies) : Keeps s (a.join t) :=
  ⟨fun hs => by simp [Copies.join, h.1 hs],
    List.Subset.trans h.2 (List.subset_append_right _ _)⟩

/-- Giving each of some bindings parts keeps what was found. -/
theorem foldGive (f : Name → List Part) (d : Nat) :
    ∀ (bs : List Name) {t : Copies}, Keeps s t → Keeps s (bs.foldl (fun s b => s.give b d (f b)) t)
  | [], _, h => h
  | b :: bs, _, h => by
    rw [List.foldl_cons]
    exact foldGive f d bs (h.give b d (f b))

end Keeps

end Copies

open Copies

namespace Writes

variable (W : Writes) {s t : Copies}

theorem keeps_hold (h : Keeps s t) (k : Nat) (p : Part) : Keeps s (W.hold k t p) := by
  unfold Writes.hold
  split
  · exact h.found rfl rfl
  · exact h

theorem keeps_holdAll (k : Nat) : ∀ (parts : List Part) {t : Copies}, Keeps s t →
    Keeps s (W.holdAll k t parts)
  | [], _, h => h
  | p :: ps, _, h => keeps_holdAll k ps (W.keeps_hold h k p)

theorem keeps_modify (h : Keeps s t) (fields : List Name) : Keeps s (W.modify t fields) :=
  ⟨fun hs => by simp [Writes.modify, h.1 hs], h.2⟩

theorem keeps_mirror (h : Keeps s t) (later : Name → Bool) (z : Name) (path : List Sel)
    (replaces : Bool) : Keeps s (W.mirror later t z path replaces) := by
  unfold Writes.mirror
  dsimp only
  split
  · exact ⟨h.1, List.Subset.trans h.2 (List.subset_cons_self _ _)⟩
  · exact h

theorem keeps_assign (h : Keeps s t) (path : List Projection) : Keeps s (W.assign t path) := by
  unfold Writes.assign
  split
  · exact h.replace
  · exact W.keeps_modify h _

theorem keeps_assignTo (h : Keeps s t) (y : Name) (path : List Projection) (parts : List Part) :
    Keeps s (W.assignTo t y path parts) :=
  (W.keeps_holdAll _ parts h).found rfl rfl

theorem keeps_escape (h : Keeps s t) : Keeps s (W.escape t) := by
  unfold Writes.escape
  split
  · exact h.leave _
  · exact h

theorem keeps_keptIn (kept : List Part) : ∀ (args : List Arg) {t : Copies}, Keeps s t →
    Keeps s (W.keptIn t args kept)
  | [], _, h => h
  | a :: args, _, h => by
    unfold Writes.keptIn
    rw [List.foldl_cons]
    refine keeps_keptIn kept args ?_
    cases a with
    | value _ => exact h
    | inout p =>
      obtain ⟨y, path⟩ := p
      dsimp only
      split
      · exact W.keeps_holdAll _ kept h
      · exact (W.keeps_holdAll _ kept h).give _ _ _

theorem keeps_modifyArgs (later : Name → Bool) : ∀ (args : List Arg) {t : Copies}, Keeps s t →
    Keeps s (W.modifyArgs later t args)
  | [], _, h => h
  | a :: args, _, h => by
    unfold Writes.modifyArgs
    rw [List.foldl_cons]
    refine keeps_modifyArgs later args ?_
    cases a with
    | value _ => exact h
    | inout p =>
      obtain ⟨y, path⟩ := p
      dsimp only
      split
      · exact W.keeps_modify h _
      · exact W.keeps_mirror h _ _ _ _

theorem keeps_handOver (h : Keeps s t) (later : Name → Bool) (parts : List Part) :
    Keeps s (W.handOver later t parts) := by
  unfold Writes.handOver
  dsimp only
  split
  · have h' := W.keeps_holdAll 0 parts h
    exact ⟨h'.1, List.Subset.trans h'.2 (List.subset_cons_self _ _)⟩
  · exact W.keeps_holdAll 0 parts h

theorem keeps_handBack (h : Keeps s t) (later : Name → Bool) (n : Name) :
    Keeps s (W.handBack later t n) := by
  unfold Writes.handBack
  dsimp only
  split
  · exact ⟨h.1, List.Subset.trans h.2 (List.subset_cons_self _ _)⟩
  · exact h

theorem keeps_handBacks (later : Name → Bool) : ∀ (ns : List (Name × Ty)) {t : Copies},
    Keeps s t → Keeps s (ns.foldl (fun s (y, _) => W.handBack later s y) t)
  | [], _, h => h
  | (y, _) :: ns, _, h => keeps_handBacks later ns (W.keeps_handBack h later y)

/-! ## The steps of the walk that take the walk of a part -/

theorem keeps_bindIn (y : Name) (d hy : Nat) (init : Copies × List Part)
    {body : Writes → Copies → Copies × List Part} (hb : ∀ W s, Keeps s (body W s).1) :
    Keeps init.1 (W.bindIn y d hy init body).1 :=
  ((((W.keeps_holdAll hy init.2 (Keeps.refl _)).give _ _ _).into W y).trans
    (hb _ _)).close _

theorem keeps_assignOf (d : Nat) (later : Name → Bool) (y : Name) (path : List Projection)
    (r : Copies × List Part) : Keeps r.1 (W.assignOf d later y path r).1 := by
  unfold Writes.assignOf
  dsimp only
  refine Keeps.close ?_ _
  split
  · split
    · exact (Keeps.refl _).reshape _
    · exact W.keeps_assign (Keeps.refl _) _
  · split
    · split
      · exact W.keeps_modify (Keeps.refl _) _
      · exact (W.keeps_modify (Keeps.refl _) _).reshape _
    · refine W.keeps_assignTo ?_ _ _ _
      split
      · exact Keeps.refl _
      · exact W.keeps_mirror (Keeps.refl _) _ _ _ _

theorem keeps_catchIn (y : Name) (d : Nat) (outer : List Pending) (r : Copies × List Part)
    (handler : Writes → Copies → Copies × List Part) :
    Keeps r.1 (W.catchIn y d outer r handler).1 :=
  ((Keeps.refl _).joinL _).found rfl rfl

theorem keeps_withIn (d : Nat) (r : Copies × List Part)
    {block : Writes → Copies → Copies × List Part} (hb : ∀ W s, Keeps s (block W s).1) :
    Keeps r.1 (W.withIn d r block).1 := by
  have h := hb { W with catching := true } { r.1.close (d + 1) with pending := [] }
  exact ⟨fun hs => h.1 hs, h.2⟩

theorem keeps_heldIn (d : Nat) (later : Name → Bool) (ns : List (Name × Ty)) (s : Copies)
    {block : Writes → Copies → Copies × List Part} (hb : ∀ W s, Keeps s (block W s).1) :
    Keeps s (W.heldIn d later ns s block).1 := by
  unfold Writes.heldIn
  split
  · exact (Writes.keeps_modify _ (W.keeps_holdAll _ _ ((Keeps.refl s).fresh.trans (hb _ _)))
      _).close _
  · exact Writes.keeps_handBacks W later ns (hb _ _)

theorem keeps_inLoop (d : Nat) (targets : List Name) (s : Copies)
    {turn : Writes → Copies → Copies} (ht : ∀ W s, Keeps s (turn W s)) :
    Keeps s (W.inLoop d targets s turn) := by
  let fuel := 100 * (d + 1) * (s.aliases.length + targets.length + 1)
  let H : Copies := { s with aliases := W.loopHead d targets turn s fuel s.aliases, pending := [] }
  have h := ht { W with loop := (turn W { H with made := [] }).made ++ W.loop } H
  exact ⟨fun hs => h.1 hs, h.2⟩

end Writes

theorem Copies.keeps_alternatives (s : Copies) {f : Copies → Copies × List Part}
    (hf : ∀ s, Keeps s (f s).1) : Keeps s (s.alternatives f).1 := by
  have h := hf { s with pending := [] }
  exact ⟨fun hs => h.1 hs, h.2⟩

/-! ## The walk -/

/-- Every step of the walk keeps what it found: a shared write, and the bindings found shared.
-/
theorem Expr.copies_keeps (W : Writes) (d h : Nat) (later : Name → Bool) (s : Copies) (e : Expr) :
    Keeps s (e.copies W d h later s).1 := by
  apply Expr.copies.induct
    (motive_1 := fun W d h later s e => Keeps s (e.copies W d h later s).1)
    (motive_2 := fun W d h later parts s arms => Keeps s (armsCopies W d h later parts s arms).1)
    (motive_3 := fun W d later s g => Keeps s (guardCopies W d later s g))
    (motive_4 := fun W d later s path => Keeps s (pathCopies W d later s path))
    (motive_5 := fun W d h later lost consumed stores n s args =>
      Keeps s (argsCopies W d h later lost consumed stores n s args).1)
    (motive_6 := fun W d later s es => Keeps s (readsCopies W d later s es))
    (motive_7 := fun W d h later step n s es => Keeps s (exprsCopies W d h later step n s es).1)
    (motive_8 := fun W d h later s fields => Keeps s (fieldsCopies W d h later s fields).1)
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact Keeps.refl _
  · intros; exact (Keeps.refl _).leave _
  · intros; exact (Keeps.refl _).leave _
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact Writes.keeps_handOver _ ih _ _
  · intro W d h later s o es h₁ h₂ h₃ ih
    rw [Expr.copies]
    · simp only [h₃, ite_true]
      exact ih.close _
    · exact h₁
    · exact h₂
  · intro W d h later s o es h₁ h₂ h₃ ih
    rw [Expr.copies]
    · simp only [h₃]
      exact ih
    · exact h₁
    · exact h₂
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ihe ihi; exact (ihe.trans ihi).close _
  · intros; exact Writes.keeps_holdAll _ _ _ (Keeps.refl _)
  · intros; rename_i ihf iha
    exact Writes.keeps_escape _
      ((Writes.keeps_keptIn _ _ _ (Writes.keeps_modifyArgs _ _ _ (ihf.trans iha))).close _)
  · intros; rename_i ihi ihb; exact ihi.trans (Writes.keeps_bindIn _ _ _ _ _ ihb)
  · intros; rename_i ihi ihb; exact ihi.trans (Writes.keeps_bindIn _ _ _ _ _ ihb)
  · intros; rename_i ihp ihv; exact (ihp.close _).trans (ihv.trans (Writes.keeps_assignOf _ _ _ _ _ _))
  · intros; rename_i iha ihb; exact (iha.close _).trans ihb
  · intros; rename_i ihc iha ihb
    exact (ihc.close _).trans (Copies.keeps_alternatives _ fun s => (iha s).joinL _)
  · intros; rename_i ihe iharms
    exact ((Writes.keeps_holdAll _ _ _ ihe).trans (Copies.keeps_alternatives _ iharms)).close _
  · intros; rename_i ihe ihb
    exact (((Writes.keeps_holdAll _ _ _ ihe).give _ _ _).trans
      (Writes.keeps_inLoop _ _ _ _ fun W s => ((Keeps.refl s).into W _).trans (ihb W s))).close _
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ihe ihh
    exact ((Keeps.refl _).found rfl rfl).trans (ihe.trans (Writes.keeps_catchIn _ _ _ _ _ _))
  · intros; rename_i ihc ihb
    exact (Writes.keeps_inLoop _ _ _ _ fun W s => ((ihc W s).close _).trans (ihb W s)).close _
  · intros; rename_i ihb
    exact (Writes.keeps_inLoop _ _ _ _ fun W s => ihb W s).close _
  · intros; rename_i ih; exact Writes.keeps_escape _ ih
  · intros; rename_i ih; exact ih
  · intros; rename_i ih; exact Writes.keeps_escape _ (ih.close _)
  · intros; rename_i ihh ihb; exact ihh.trans (Writes.keeps_withIn _ _ _ ihb)
  · intros; rename_i ihs ihb; exact (ihs.close _).trans (Writes.keeps_heldIn _ _ _ _ _ ihb)
  · intros; exact Keeps.refl _
  · intros; rename_i ihe ihr; exact (Writes.keeps_holdAll _ _ _ ihe).trans ihr
  · intros; exact Keeps.refl _
  · intros; rename_i ihe ihr; exact ihe.trans ihr
  · intros; exact Keeps.refl _
  · intros; rename_i ihe ihr; exact (Writes.keeps_holdAll _ _ _ ihe).trans ihr
  · intros; exact Keeps.refl _
  · intros; rename_i ihe ihr; exact (Writes.keeps_holdAll _ _ _ ihe).trans ihr
  · intros; rename_i ihp ihr; exact ihp.trans ihr
  · intros; exact Keeps.refl _
  · intros; rename_i hx ihg ihb ihr
    rw [armsCopies]
    simp only [hx, ite_true]
    exact ihr.joinR _
  · intros; rename_i hx sg ihg ihb ihr
    rw [armsCopies]
    simp only [hx]
    exact ((Keeps.foldGive _ _ _ (Keeps.refl _)).trans (ihg.trans ihr)).joinR _
  · intros; exact Keeps.refl _
  · intros; rename_i ih; exact ih
  · intros; rename_i ihi ihr; exact ihi.trans ihr
  · intros; exact Keeps.refl _
  · intros; rename_i ih; exact ih.close _

end Stilt
