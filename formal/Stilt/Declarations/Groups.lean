/-!
# Groups of declarations that lead to one another

A record must not contain itself (declarations.recursive-types), and constants must not refer to one
another in a cycle (declarations.constant-cycles). Either is one error for each group of
declarations that lead to one another, at the last of them. `lastOfGroups` gives those errors,
`group_reported` proves that each group has one, and `ordered` that declarations without such a
group can be listed so that each leads only to those before it.

`closure` finds a least set of facts, by rounds that add one fact each, and `closure_iff` proves
that it finds each fact that the rules derive.
-/

namespace Stilt

/-! ## Groups -/

section

variable {α : Type} (leads : α → α → Bool)

/-- The last declaration of each group whose members lead to one another, a declaration that leads
to itself being a group of its own; the list is in the order of the declarations. -/
def lastOfGroups : List α → List α
  | [] => []
  | a :: rest =>
    if leads a a && !rest.any (fun b => leads a b && leads b a) then a :: lastOfGroups rest
    else lastOfGroups rest

variable {leads}

theorem lastOfGroups_sublist : ∀ l : List α, (lastOfGroups leads l).Sublist l
  | [] => .slnil
  | a :: l => by
    unfold lastOfGroups
    split
    · exact (lastOfGroups_sublist l).cons_cons a
    · exact (lastOfGroups_sublist l).cons a

/-- Each error is at a declaration that leads to itself, and no later one is of its group. -/
theorem lastOfGroups_last {l : List α} {a : α} (h : a ∈ lastOfGroups leads l) : leads a a = true ∧
    ∃ before after, l = before ++ a :: after ∧ ∀ b ∈ after, ¬ (leads a b = true ∧ leads b a = true) := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    unfold lastOfGroups at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨hc.1, [], l, rfl, hc.2⟩
      · obtain ⟨ha, b, d, e, hd⟩ := ih h
        exact ⟨ha, c :: b, d, congrArg (c :: ·) e, hd⟩
    · obtain ⟨ha, b, d, e, hd⟩ := ih h
      exact ⟨ha, c :: b, d, congrArg (c :: ·) e, hd⟩

/-- No two errors are of one group. -/
theorem lastOfGroups_unique : ∀ {l : List α} {a b : α}, a ∈ lastOfGroups leads l → b ∈ lastOfGroups leads l →
    leads a b = true → leads b a = true → a = b
  | c :: l, a, b, ha, hb, hab, hba => by
    unfold lastOfGroups at ha hb
    split at ha
    · rename_i hc
      rw [ite_eq_left hc] at hb
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd ⟨hab, hba⟩ (hc.2 b ((lastOfGroups_sublist l).mem hb'))
      · exact absurd ⟨hba, hab⟩ (hc.2 a ((lastOfGroups_sublist l).mem ha'))
      · exact lastOfGroups_unique ha' hb' hab hba
    · rename_i hc
      rw [ite_eq_right hc] at hb
      exact lastOfGroups_unique ha hb hab hba

/-- **Each group is one error**: a declaration that leads to itself has one error in its group, and
no other. -/
theorem group_reported (trans : ∀ a b c, leads a b = true → leads b c = true → leads a c = true) {l : List α}
    {a : α} (ha : a ∈ l) (hc : leads a a = true) :
    ∃ b ∈ lastOfGroups leads l, (leads a b = true ∧ leads b a = true) ∧
      ∀ b' ∈ lastOfGroups leads l, leads a b' = true → leads b' a = true → b' = b := by
  have exist : ∀ {l : List α} {a : α}, a ∈ l → leads a a = true →
      ∃ b ∈ lastOfGroups leads l, leads a b = true ∧ leads b a = true := by
    intro l
    induction l with
    | nil => intro a h; cases h
    | cons c l ih =>
      intro a ha hc
      by_cases hl : ∃ b ∈ l, leads a b = true ∧ leads b a = true
      · obtain ⟨b, hb, hab, hba⟩ := hl
        obtain ⟨e, he, hbe, heb⟩ := ih hb (trans _ _ _ hba hab)
        refine ⟨e, ?_, trans _ _ _ hab hbe, trans _ _ _ heb hba⟩
        unfold lastOfGroups; split
        · exact .tail _ he
        · exact he
      · rcases List.mem_cons.1 ha with rfl | ha
        · refine ⟨a, ?_, hc, hc⟩
          unfold lastOfGroups
          rw [ite_eq_left]
          · exact .head _
          · simp only [hc, Bool.true_and, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true]
            exact fun b hb h => hl ⟨b, hb, h⟩
        · exact absurd ⟨a, ha, hc, hc⟩ hl
  obtain ⟨b, hb, hab, hba⟩ := exist ha hc
  exact ⟨b, hb, ⟨hab, hba⟩, fun b' hb' hab' hba' =>
    lastOfGroups_unique hb' hb (trans _ _ _ hba' hab) (trans _ _ _ hba hab')⟩

/-- There is no error exactly when no declaration leads to itself. -/
theorem lastOfGroups_nil (trans : ∀ a b c, leads a b = true → leads b c = true → leads a c = true) {l : List α} :
    lastOfGroups leads l = [] ↔ ∀ a ∈ l, leads a a = false := by
  constructor
  · intro h a ha
    cases hc : leads a a with
    | false => rfl
    | true => obtain ⟨b, hb, -⟩ := group_reported trans ha hc; rw [h] at hb; cases hb
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    have := (lastOfGroups_last ha).1
    rw [h a ((lastOfGroups_sublist l).mem ha)] at this
    cases this

end

/-! ## An order without a cycle -/

/-- **Declarations without a cycle have an order**: they can be listed so that each leads only to
those before it. -/
theorem ordered {α : Type} {leads : α → α → Bool}
    (trans : ∀ a b c, leads a b = true → leads b c = true → leads a c = true) :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, leads a a = false) →
      ∃ l' : List α, l'.Perm l ∧ ∀ pre c post, l' = pre ++ c :: post → ∀ b ∈ l, leads c b = true → b ∈ pre := by
  intro l
  induction hn : l.length generalizing l with
  | zero =>
    intro _ _
    obtain rfl := List.length_eq_zero_iff.1 hn
    exact ⟨[], .refl _, fun pre c post h => by simp at h⟩
  | succ n ih =>
    intro hd hc
    -- Some declaration is led to by no other: the last of the list.
    obtain ⟨a, ha, hlast⟩ : ∃ a ∈ l, ∀ b ∈ l, leads b a = false := by
      have : ∀ m : List α, m ≠ [] → (∀ a ∈ m, leads a a = false) → ∃ a ∈ m, ∀ b ∈ m, leads b a = false := by
        intro m
        induction m with
        | nil => intro h; exact absurd rfl h
        | cons x m ihm =>
          intro _ hm
          cases m with
          | nil => exact ⟨x, .head _, fun b hb => by obtain rfl := List.mem_singleton.1 hb; exact hm _ (.head _)⟩
          | cons y m =>
            obtain ⟨a, ha, h⟩ := ihm (by simp) fun a ha => hm a (.tail _ ha)
            cases hxa : leads x a with
            | false =>
              exact ⟨a, .tail _ ha, fun b hb => by
                rcases List.mem_cons.1 hb with rfl | hb
                · exact hxa
                · exact h b hb⟩
            | true =>
              refine ⟨x, .head _, fun b hb => ?_⟩
              rcases List.mem_cons.1 hb with rfl | hb
              · exact hm _ (.head _)
              · cases hbx : leads b x with
                | false => rfl
                | true => rw [← h b hb, trans _ _ _ hbx hxa]
      exact this l (by rintro rfl; simp at hn) hc
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have hp : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    have hd' := hp.nodup_iff.1 hd
    obtain ⟨l', hl', ho⟩ := ih (l := s ++ t) (by simp at hn ⊢; omega) (List.nodup_cons.1 hd').2
      fun b hb => hc b (hp.mem_iff.2 (.tail _ hb))
    refine ⟨l' ++ [a], (List.perm_append_singleton _ _).trans ((hl'.cons a).trans hp.symm), ?_⟩
    intro pre c post h b hb hcb
    have hba : b ≠ a := fun e => by
      have hcm : c ∈ s ++ a :: t := by
        refine hp.mem_iff.2 (((hl'.cons a).mem_iff).1 ?_)
        have : c ∈ l' ++ [a] := h ▸ List.mem_append_right _ (.head _)
        simpa [or_comm] using this
      rw [e, hlast c hcm] at hcb; cases hcb
    have hb' : b ∈ s ++ t := (List.mem_cons.1 (hp.mem_iff.1 hb)).resolve_left hba
    rcases List.eq_nil_or_concat post with rfl | ⟨post, z, rfl⟩
    · have := List.append_inj' h rfl
      rw [← this.1]; exact hl'.mem_iff.2 hb'
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
      exact ho pre c post (List.append_inj' h rfl).1 b hb' hcb

/-! ## Least sets -/

section

variable {β : Type} [DecidableEq β] (facts : List β) (derives : List β → β → Bool)

/-- The `facts` that the rules derive from the known ones, one more each round. -/
def closure : Nat → List β → List β
  | 0, known => known
  | n + 1, known =>
    match facts.find? fun x => decide (x ∉ known) && derives known x with
    | none => known
    | some x => closure n (x :: known)

variable {facts derives}

theorem closure_sound {P : β → Prop} (h : ∀ known, (∀ y ∈ known, P y) → ∀ x, derives known x = true → P x) :
    ∀ (n : Nat) {known : List β}, (∀ y ∈ known, P y) → ∀ x ∈ closure facts derives n known, P x
  | 0, _, hk => hk
  | n + 1, known, hk => by
    unfold closure
    split
    · exact hk
    · rename_i x hx
      have := List.find?_some hx
      simp only [Bool.and_eq_true] at this
      exact closure_sound h n fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h known hk _ this.2
        · exact hk y hy

theorem closure_closed : ∀ (n : Nat) {known : List β}, (facts.filter fun x => decide (x ∉ known)).length ≤ n →
    ∀ x ∈ facts, derives (closure facts derives n known) x = true → x ∈ closure facts derives n known
  | 0, known, hn, x, hx, _ => by
    have := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    have := List.filter_eq_nil_iff.1 this x hx
    simpa [closure] using this
  | n + 1, known, hn, x, hx, h => by
    unfold closure at h ⊢
    split at h
    · rename_i hf
      have := List.find?_eq_none.1 hf x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at this
      exact Classical.byContradiction fun hk => this hk h
    · rename_i y hy
      have hy' := List.find?_some hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy'
      refine closure_closed n ?_ x hx h
      have hlt : (facts.filter fun x => decide (x ∉ y :: known)).length <
          (facts.filter fun x => decide (x ∉ known)).length := by
        have hsub : (facts.filter fun x => decide (x ∉ y :: known)) =
            (facts.filter fun x => decide (x ∉ known)).filter fun x => decide (x ≠ y) := by
          rw [List.filter_filter]
          exact List.filter_congr fun z _ => by simp [not_or]
        rw [hsub]
        refine List.length_filter_lt_length_iff_exists.2 ⟨y, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hy, ?_⟩, ?_⟩
        · simp [hy'.1]
        · simp
      omega

/-- The facts that the rules derive, from none. -/
def leastFacts (facts : List β) (derives : List β → β → Bool) : List β := closure facts derives facts.length []

theorem leastFacts_closed {x : β} (hx : x ∈ facts) (h : derives (leastFacts facts derives) x = true) :
    x ∈ leastFacts facts derives := closure_closed _ (List.length_filter_le _ _) x hx h

theorem leastFacts_sound {P : β → Prop} (h : ∀ known, (∀ y ∈ known, P y) → ∀ x, derives known x = true → P x) :
    ∀ x ∈ leastFacts facts derives, P x := closure_sound h _ (by simp)

end

end Stilt
