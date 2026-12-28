import Stilt.Recovery.Growth

/-!
# A type that the growth test accepts holds finitely many types

`finite_of_no_growing_cycle`. Without a growing cycle, each parameter has a level: the number of
parameters from which a growing path leads to it. An edge doesn't lower the level and a growing
edge raises it, so the arguments that a parameter is given are at most as deep as its level
allows, and every type held is at most as deep as a bound. Types of a bounded depth, written with
finitely many heads, are finitely many.
-/

namespace Stilt.Recovery.Growth

/-! ## Levels -/

/-- The parameters of all the heads. -/
def Heads.nodes (H : Heads) : List Node :=
  (List.range H.count).flatMap fun h => (List.range (H.arity h)).map (h, ·)

theorem mem_nodes {H : Heads} {h i : Nat} (hh : h < H.count) (hi : i < H.arity h) :
    (h, i) ∈ H.nodes := by
  simp only [Heads.nodes, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨h, hh, i, hi, rfl⟩

open Classical in
/-- The number of parameters from which a growing path leads to `v`. -/
noncomputable def level (H : Heads) (v : Node) : Nat := H.nodes.countP fun u => decide (Path H true u v)

theorem level_le {H : Heads} {g : Bool} {u v : Node} (h : Edge H g u v) : level H u ≤ level H v := by
  refine List.countP_mono_left fun w _ hw => ?_
  simp only [decide_eq_true_eq] at hw ⊢
  exact .step hw h

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
    ∀ x ∈ l, p x = false → q x = true → l.countP p < l.countP q
  | y :: l, h, x, hx, hp, hq => by
    have h1 := List.countP_mono_left fun z hz => h z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [List.countP_cons, hp, hq]; simp; omega
    · have h2 := countP_lt (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx hp hq
      have h3 := h y List.mem_cons_self
      simp only [List.countP_cons]
      cases hy : p y with
      | false => simp; omega
      | true => simp [h3 hy]; omega

theorem level_lt {H : Heads} (hc : ¬GrowingCycle H) {u v : Node} (hu : u ∈ H.nodes)
    (h : Edge H true u v) : level H u < level H v := by
  refine countP_lt (fun w _ hw => ?_) u hu ?_ ?_
  · simp only [decide_eq_true_eq] at hw ⊢; exact .step hw h
  · simp only [decide_eq_false_iff_not]; exact fun h => hc ⟨u, h⟩
  · simp only [decide_eq_true_eq]; exact .edge h

/-! ## Bounded arguments -/

/-- Every argument of a type that a type holds as it is written is at most as deep as the level of
its parameter allows. -/
def Bounded (H : Heads) (m c : Nat) (τ : GTy) : Prop :=
  ∀ e as, Within H (.app e as) τ → ∀ j a, as[j]? = some a → a.height ≤ m + c * (level H (e, j) + 1)

theorem fine_occurs {H : Heads} {n : Nat} {σ τ : GTy} (h : Occurs σ τ) (ht : Fine H n τ) :
    Fine H n σ := by
  induction h with
  | self => exact ht
  | arg ha _ ih => cases ht with | app _ _ h => exact ih (h _ ha)

theorem Occurs.trans {σ τ ρ : GTy} (h : Occurs σ τ) (h' : Occurs τ ρ) : Occurs σ ρ := by
  induction h' with
  | self => exact h
  | arg ha _ ih => exact .arg ha ih

theorem occurs_height {σ τ : GTy} (h : Occurs σ τ) : σ.height ≤ τ.height := by
  induction h with
  | self => exact Nat.le_refl _
  | arg ha _ ih => have := height_le_heights ha; simp only [GTy.height]; omega

mutual

theorem fine_subst {H : Heads} {n m : Nat} {args : List GTy} (hl : args.length = n)
    (ha : ∀ a ∈ args, Fine H m a) : ∀ {τ}, Fine H n τ → Fine H m (τ.subst args)
  | .scalar, _ => .scalar
  | .param i, h => by
    cases h with
    | param h =>
      have hi : i < args.length := by omega
      simp only [GTy.subst, List.getElem?_eq_getElem hi, Option.getD_some]
      exact ha _ (List.getElem_mem hi)
  | .app _ as, h => by
    cases h with
    | app h1 h2 h3 =>
      exact .app h1 (by rw [length_substAll, h2]) (fine_substAll hl ha h3)

theorem fine_substAll {H : Heads} {n m : Nat} {args : List GTy} (hl : args.length = n)
    (ha : ∀ a ∈ args, Fine H m a) : ∀ {as : List GTy}, (∀ a ∈ as, Fine H n a) →
      ∀ b ∈ substAll args as, Fine H m b
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: as, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact fine_subst hl ha (h a List.mem_cons_self)
    · exact fine_substAll hl ha (fun c hc => h c (List.mem_cons_of_mem _ hc)) b hb

end

/-- A part of a type whose arguments are bounded has bounded arguments. -/
theorem bounded_part {H : Heads} (hH : H.Fine) (hc : ¬GrowingCycle H) {m c : Nat}
    (hh : ∀ h < H.count, ∀ fs, H.fields h = some fs → ∀ f ∈ fs, f.height ≤ c) {σ ρ : GTy}
    (hp : Part H σ ρ) (hf : Fine H 0 σ) (hb : Bounded H m c σ) : Bounded H m c ρ := by
  cases hp with
  | arg hn ha => exact fun e as ho => hb e as (.arg hn ha ho)
  | @field h as fs f hfs hfm =>
    cases hf with
    | app hcount hlen has =>
      intro e bs ho j a ha
      rcases within_subst ho with ⟨ρ, h1, h2, h3⟩ | ⟨i, b, hp, hi, ho⟩ | ⟨i, hi⟩
      · cases ρ with
        | scalar => cases h3
        | param i => exact absurd rfl (h2 i)
        | app e' bs' =>
          simp only [GTy.subst, GTy.app.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          rw [substAll_getElem?] at ha
          obtain ⟨b, hbj, rfl⟩ := Option.map_eq_some_iff.1 ha
          have hfine := hH h hcount fs hfs f hfm
          -- The arguments of the type that are mentioned are bounded by their level.
          have harg : ∀ i x, as[i]? = some x → x.height ≤ m + c * (level H (h, i) + 1) :=
            fun i x hx => hb h as .self i x hx
          cases b with
          | scalar => exact Nat.zero_le _
          | param i =>
            simp only [GTy.subst]
            cases hi : as[i]? with
            | none => exact Nat.zero_le _
            | some x =>
              have h4 := level_le (.same (i := i) hcount hfs hfm h1 hbj)
              have h5 := harg i x hi
              have := Nat.mul_le_mul_left c (Nat.succ_le_succ h4)
              simp only [Nat.succ_eq_add_one] at this
              simp only [Option.getD_some]; omega
          | app g gs =>
            have h6 : (GTy.app g gs).height ≤ c := by
              refine Nat.le_trans (occurs_height ?_) (hh h hcount fs hfs f hfm)
              exact Occurs.trans (.arg (List.mem_of_getElem? hbj) .self) h1.occurs
            refine Nat.le_trans (height_subst (n := m + c * level H (e, j)) fun i x hi hx => ?_)
              (by rw [Nat.mul_succ]; omega)
            have hin : i < H.arity h := by
              have hx := fine_occurs hi (fine_occurs (.arg (List.mem_of_getElem? hbj) .self)
                (fine_occurs h1.occurs hfine))
              cases hx with | param hx => exact hx
            have h7 := level_lt hc (mem_nodes hcount hin) (.grows hcount hfs hfm h1 hbj hi)
            have h8 := harg i x hx
            have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt h7)
            simp only [Nat.succ_eq_add_one] at this; omega
      · exact hb e bs (.given hfs hfm hp hi ho) j a ha
      · cases hi

/-! ## Finitely many types of a bounded depth -/

/-- The lists of `k` elements of `l`. -/
def lists {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap fun a => (lists l k).map (a :: ·)

theorem mem_lists {α : Type} {l : List α} : ∀ {as : List α}, (∀ a ∈ as, a ∈ l) →
    as ∈ lists l as.length
  | [], _ => List.mem_singleton.2 rfl
  | a :: as, h => List.mem_flatMap.2 ⟨a, h a List.mem_cons_self,
      List.mem_map.2 ⟨as, mem_lists fun b hb => h b (List.mem_cons_of_mem _ hb), rfl⟩⟩

/-- The types of depth at most `n`, without parameters. -/
def typesUpTo (H : Heads) : Nat → List GTy
  | 0 => [.scalar]
  | n + 1 => .scalar :: (List.range H.count).flatMap fun h =>
      (lists (typesUpTo H n) (H.arity h)).map (.app h)

theorem mem_typesUpTo {H : Heads} : ∀ n {τ : GTy}, Fine H 0 τ → τ.height ≤ n → τ ∈ typesUpTo H n
  | 0, _, .scalar, _ => List.mem_singleton.2 rfl
  | _ + 1, _, .scalar, _ => List.mem_cons_self
  | 0, _, .app _ _ _, h => by simp [GTy.height] at h
  | n + 1, _, .app (h := h) (as := as) h1 h2 h3, h4 => by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨h, List.mem_range.2 h1,
      List.mem_map.2 ⟨as, ?_, rfl⟩⟩)
    rw [← h2]
    refine mem_lists fun a ha => mem_typesUpTo n (h3 a ha) ?_
    have := height_le_heights ha
    simp only [GTy.height] at h4; omega

/-! ## The theorem -/

/-- A number that no field's type is deeper than. -/
theorem exists_height (H : Heads) : ∃ c, ∀ h < H.count, ∀ fs, H.fields h = some fs → ∀ f ∈ fs,
    f.height ≤ c := by
  have : ∀ n, ∃ c, ∀ h < n, ∀ fs, H.fields h = some fs → ∀ f ∈ fs, f.height ≤ c := by
    intro n
    induction n with
    | zero => exact ⟨0, fun h hh => absurd hh (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨max c (heights ((H.fields n).getD [])), fun h hh fs hfs f hf => ?_⟩
      by_cases hn : h = n
      · subst hn
        rw [hfs]
        exact Nat.le_trans (height_le_heights hf) (Nat.le_max_right _ _)
      · exact Nat.le_trans (hc h (by omega) fs hfs f hf) (Nat.le_max_left _ _)
  exact this H.count

/-- **A type that the growth test accepts holds finitely many types** (tests.growth-test). -/
theorem finite_of_no_growing_cycle {H : Heads} (hH : H.Fine) (hc : ¬GrowingCycle H) {τ : GTy}
    (hτ : Fine H 0 τ) : ∃ l : List GTy, ∀ σ, Holds H τ σ → σ ∈ l := by
  obtain ⟨c, hh⟩ := exists_height H
  have hlev : ∀ v, level H v ≤ H.nodes.length := fun v => List.countP_le_length
  refine ⟨typesUpTo H (τ.height + c * (H.nodes.length + 1) + c), fun σ hσ => ?_⟩
  have key : Fine H 0 σ ∧ Bounded H τ.height c σ ∧
      σ.height ≤ τ.height + c * (H.nodes.length + 1) + c := by
    induction hσ with
    | self =>
      refine ⟨hτ, fun e as ho j a ha => ?_, by omega⟩
      have h1 := occurs_height ho.occurs
      have h2 := height_le_heights (List.mem_of_getElem? ha)
      simp only [GTy.height] at h1; omega
    | part _ hp ih =>
      obtain ⟨hf, hb, hle⟩ := ih
      refine ⟨?_, bounded_part hH hc hh hp hf hb, ?_⟩
      · cases hp with
        | arg _ ha => cases hf with | app _ _ h => exact h _ ha
        | field hfs hfm =>
          cases hf with
          | app hcount hlen has => exact fine_subst hlen has (hH _ hcount _ hfs _ hfm)
      · cases hp with
        | arg _ ha => have := height_le_heights ha; simp only [GTy.height] at hle; omega
        | @field h as fs f hfs hfm =>
          cases hf with
          | app hcount _ _ =>
            have h1 := hh _ hcount _ hfs _ hfm
            have h2 := height_subst (args := as) (n := τ.height + c * (H.nodes.length + 1)) (τ := f)
              fun i a _ ha => by
                have h3 := hb _ _ .self i a ha
                have h4 := Nat.mul_le_mul_left c (Nat.succ_le_succ (hlev (h, i)))
                simp only [Nat.succ_eq_add_one] at h4
                omega
            omega
  exact mem_typesUpTo _ key.1 key.2.2

end Stilt.Recovery.Growth
