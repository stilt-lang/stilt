import Stilt.Recovery.Marking

/-!
# Which diagnostics a body reports

`report` chooses, among the diagnostics found in a body, those that it reports: the errors of
names and types, one for each unknown name at its first place; an undecided type only when
there is no other; the errors of the analyses only when there is neither; and the warnings only
when the body has no error.

What could go wrong with such a choice is that it hides too much, or that it depends on the
order in which an implementation finds the diagnostics. `report_ne_nil` says that a body with a
mistake always reports one, `once_unique` that an unknown name is reported exactly once, and
`report_perm` that the order of checking changes nothing.
-/

namespace Stilt.Recovery

/-- When a code is checked in a body (errors.registry-phases): the three phases, the undecided
types of the first set apart.

Missing from errors.registry-phases: `syntax`, `items` and `refusal`, which no body has. -/
inductive Phase where
  | types
  | undecided
  | analyses
  | warnings
  deriving DecidableEq, Repr

/-- The phase that the registry gives each code. -/
def Code.phase : Code → Phase
  | .undecided => .undecided
  | .uncovered | .unmarked => .analyses
  | .unreachable | .nothingToMark => .warnings
  | _ => .types

/-- The diagnostics of one phase. -/
def inPhase (φ : Phase) (ds : List Diag) : List Diag := ds.filter (·.code.phase = φ)

/-- Whether `d` is the first of those of `ds` that have its code and are about its name. -/
def Diag.isFirst (ds : List Diag) (d : Diag) : Bool :=
  ds.all fun e => !(e.code == d.code && e.about == d.about) || d.pos ≤ e.pos

/-- The diagnostics of `ds`, with one for each name that a code is about, at the place where the
name starts first (errors.unknown-names). -/
def once (ds : List Diag) : List Diag :=
  ds.filter (·.about = "") ++ ((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)).eraseDups

/-- What a body reports, among the diagnostics found in it (errors.phases,
errors.undecided-types-last and errors.unknown-names).

Missing from errors.phases: modes, exclusivity and marks of `inout`, whose errors the checker of
the model doesn't look for. -/
def report (ds : List Diag) : List Diag :=
  if inPhase .types ds ≠ [] then once (inPhase .types ds)
  else if inPhase .undecided ds ≠ [] then inPhase .undecided ds
  else if inPhase .analyses ds ≠ [] then inPhase .analyses ds
  else inPhase .warnings ds

/-! ## One diagnostic for each name -/

theorem nodup_eraseDups : ∀ ds : List Diag, ds.eraseDups.Nodup
  | [] => List.nodup_nil
  | d :: ds => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    simp at h
termination_by ds => ds.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mem_once {ds : List Diag} {d : Diag} :
    d ∈ once ds ↔ d ∈ ds ∧ (d.about = "" ∨ d.isFirst ds = true) := by
  simp only [once, List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_eraseDups]
  by_cases h : d.about = "" <;> simp [h]

theorem Diag.isFirst_iff {ds : List Diag} {d : Diag} :
    d.isFirst ds = true ↔ ∀ e ∈ ds, e.code = d.code → e.about = d.about → d.pos ≤ e.pos := by
  simp only [Diag.isFirst, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor
  · intro h e he hc ha
    rcases h e he with (h | h) | h
    · exact absurd hc h
    · exact absurd ha h
    · exact h
  · intro h e he
    by_cases hc : e.code = d.code
    · by_cases ha : e.about = d.about
      · exact .inr (h e he hc ha)
      · exact .inl (.inr ha)
    · exact .inl (.inl hc)

/-- Of the diagnostics with one code about one name, one is at the first place. -/
theorem exists_first {ds : List Diag} {d : Diag} (hd : d ∈ ds) :
    ∃ e ∈ ds, e.code = d.code ∧ e.about = d.about ∧ e.isFirst ds = true := by
  suffices h : ∀ n, ∀ d ∈ ds, d.pos ≤ n →
      ∃ e ∈ ds, e.code = d.code ∧ e.about = d.about ∧ e.isFirst ds = true from
    h d.pos d hd (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro d hd h0
    exact ⟨d, hd, rfl, rfl, Diag.isFirst_iff.2 fun e _ _ _ => by omega⟩
  | succ n ih =>
    intro d hd hn
    by_cases hf : d.isFirst ds = true
    · exact ⟨d, hd, rfl, rfl, hf⟩
    · have : ∃ e ∈ ds, e.code = d.code ∧ e.about = d.about ∧ e.pos < d.pos := by
        refine Classical.byContradiction fun hne => hf (Diag.isFirst_iff.2 fun e he hc ha => ?_)
        exact Nat.le_of_not_lt fun hlt => hne ⟨e, he, hc, ha, hlt⟩
      obtain ⟨e, he, hc, ha, hlt⟩ := this
      obtain ⟨g, hg, hc', ha', hf'⟩ := ih e he (by omega)
      exact ⟨g, hg, hc'.trans hc, ha'.trans ha, hf'⟩

/-- **An unknown name is reported exactly once in a body**, at the place where it starts first,
wherever else in the body it is written (errors.unknown-names). -/
theorem once_unique {ds : List Diag} {d : Diag} (hd : d ∈ ds) (hn : d.about ≠ "") :
    ∃ e, (once ds).filter (fun g => g.code = d.code ∧ g.about = d.about) = [e] ∧
      ∀ g ∈ ds, g.code = d.code → g.about = d.about → e.pos ≤ g.pos := by
  obtain ⟨e, he, hc, ha, hf⟩ := exists_first hd
  refine ⟨e, ?_, fun g hg hgc hga => Diag.isFirst_iff.1 hf g hg (hgc.trans hc.symm) (hga.trans ha.symm)⟩
  have hsame : ∀ g ∈ once ds, g.code = d.code → g.about = d.about → g = e := by
    intro g hg hgc hga
    obtain ⟨hg, hg'⟩ := mem_once.1 hg
    have hg' : g.isFirst ds = true := hg'.resolve_left fun h => hn (hga ▸ h)
    have h1 := Diag.isFirst_iff.1 hg' e he (hc.trans hgc.symm) (ha.trans hga.symm)
    have h2 := Diag.isFirst_iff.1 hf g hg (hgc.trans hc.symm) (hga.trans ha.symm)
    obtain ⟨gp, gc, ga⟩ := g
    obtain ⟨ep, ec, ea⟩ := e
    simp only at *
    subst hgc hga
    subst hc ha
    simp only [Diag.mk.injEq, and_true]; omega
  have hmem : e ∈ once ds := mem_once.2 ⟨he, .inr hf⟩
  -- The named diagnostics of `once` are distinct, so `e` is there once.
  have hnamed : (once ds).filter (fun g => g.code = d.code ∧ g.about = d.about) =
      (((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)).eraseDups).filter
        (fun g => g.code = d.code ∧ g.about = d.about) := by
    simp only [once, List.filter_append]
    rw [List.filter_filter, List.filter_eq_nil_iff.2, List.nil_append]
    intro g _ hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hn (hg.1.2 ▸ hg.2)
  rw [hnamed]
  have hnd := List.Pairwise.filter (fun g : Diag => g.code = d.code ∧ g.about = d.about)
    (nodup_eraseDups ((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)))
  have hin : e ∈ (((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)).eraseDups).filter
      (fun g => g.code = d.code ∧ g.about = d.about) := by
    rw [← hnamed]; exact List.mem_filter.2 ⟨hmem, by simp [hc, ha]⟩
  have hall : ∀ g ∈ (((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)).eraseDups).filter
      (fun g => g.code = d.code ∧ g.about = d.about), g = e := by
    intro g hg
    rw [← hnamed] at hg
    obtain ⟨hg, hp⟩ := List.mem_filter.1 hg
    simp only [decide_eq_true_eq] at hp
    exact hsame g hg hp.1 hp.2
  generalize (((ds.filter (·.about ≠ "")).filter (Diag.isFirst ds)).eraseDups).filter
    (fun g => g.code = d.code ∧ g.about = d.about) = l at hnd hin hall
  match l, hnd, hin, hall with
  | [], _, hin, _ => exact absurd hin List.not_mem_nil
  | [a], _, _, hall => rw [hall a List.mem_cons_self]
  | a :: b :: l, hnd, _, hall =>
    have h1 := hall a List.mem_cons_self
    have h2 := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (h1.trans h2.symm) ((List.pairwise_cons.1 hnd).1 b List.mem_cons_self)

theorem once_ne_nil {ds : List Diag} (h : ds ≠ []) : once ds ≠ [] := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds h
  by_cases hn : d.about = ""
  · exact List.ne_nil_of_mem (mem_once.2 ⟨hd, .inl hn⟩)
  · obtain ⟨e, he, _, _, hf⟩ := exists_first hd
    exact List.ne_nil_of_mem (mem_once.2 ⟨he, .inr hf⟩)

/-! ## Phases -/

theorem mem_inPhase {φ : Phase} {ds : List Diag} {d : Diag} :
    d ∈ inPhase φ ds ↔ d ∈ ds ∧ d.code.phase = φ := by simp [inPhase]

/-- A body reports only what was found in it. -/
theorem mem_of_mem_report {ds : List Diag} {d : Diag} (h : d ∈ report ds) : d ∈ ds := by
  unfold report at h
  split at h
  · exact (mem_inPhase.1 (mem_once.1 h).1).1
  · split at h
    · exact (mem_inPhase.1 h).1
    · split at h <;> exact (mem_inPhase.1 h).1

/-- **A body with a mistake reports a diagnostic**: no choice of phases hides them all
(errors.root-causes). -/
theorem report_ne_nil {ds : List Diag} (h : ds ≠ []) : report ds ≠ [] := by
  unfold report
  split
  · rename_i h; exact once_ne_nil h
  · split
    · assumption
    · split
      · assumption
      · rename_i h1 h2 h3
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds h
        refine List.ne_nil_of_mem (mem_inPhase.2 ⟨hd, ?_⟩ : d ∈ _)
        simp only [ne_eq, Classical.not_not] at h1 h2 h3
        cases hp : d.code.phase with
        | warnings => rfl
        | types => exact absurd (mem_inPhase.2 ⟨hd, hp⟩) (h1 ▸ List.not_mem_nil)
        | undecided => exact absurd (mem_inPhase.2 ⟨hd, hp⟩) (h2 ▸ List.not_mem_nil)
        | analyses => exact absurd (mem_inPhase.2 ⟨hd, hp⟩) (h3 ▸ List.not_mem_nil)

/-- The order of the phases. -/
def Phase.rank : Phase → Nat
  | .types => 0
  | .undecided => 1
  | .analyses => 2
  | .warnings => 3

/-- **A phase reports only when the earlier ones found nothing** (errors.phases): beside a
reported diagnostic, a body has none of an earlier phase, reported or not. An undecided type is
reported only when the body has no other error of its phase (errors.undecided-types-last). -/
theorem report_phase {ds : List Diag} {d e : Diag} (h : d ∈ report ds) (he : e ∈ ds) :
    d.code.phase.rank ≤ e.code.phase.rank := by
  have none : ∀ {φ}, ¬ inPhase φ ds ≠ [] → e.code.phase ≠ φ := fun h hp => by
    simp only [ne_eq, Classical.not_not] at h
    exact absurd (mem_inPhase.2 ⟨he, hp⟩) (h ▸ List.not_mem_nil)
  unfold report at h
  split at h
  · rw [(mem_inPhase.1 (mem_once.1 h).1).2]; exact Nat.zero_le _
  · rename_i h1
    have h1 := none h1
    split at h
    · rw [(mem_inPhase.1 h).2]
      cases hp : e.code.phase <;> simp_all [Phase.rank]
    · rename_i h2
      have h2 := none h2
      split at h
      · rw [(mem_inPhase.1 h).2]
        cases hp : e.code.phase <;> simp_all [Phase.rank]
      · rename_i h3
        have h3 := none h3
        rw [(mem_inPhase.1 h).2]
        cases hp : e.code.phase <;> simp_all [Phase.rank]

/-- **The analyses all run, and all of their errors are reported** (errors.phases), once a body
has no error of names or types. -/
theorem report_analyses {ds : List Diag} (h1 : inPhase .types ds = [])
    (h2 : inPhase .undecided ds = []) {d : Diag} (hd : d ∈ ds) (hp : d.code.phase = .analyses) :
    d ∈ report ds := by
  have hm : d ∈ inPhase .analyses ds := mem_inPhase.2 ⟨hd, hp⟩
  simp [report, h1, h2, List.ne_nil_of_mem hm, hm]

/-- Every error of names and types that is about no name is reported, whatever the others. -/
theorem report_types {ds : List Diag} {d : Diag} (hd : d ∈ ds) (hp : d.code.phase = .types)
    (ha : d.about = "") : d ∈ report ds := by
  have hm : d ∈ inPhase .types ds := mem_inPhase.2 ⟨hd, hp⟩
  simp only [report, ne_eq, List.ne_nil_of_mem hm, not_false_eq_true, ite_true]
  exact mem_once.2 ⟨hm, .inl ha⟩

/-- A body in which one diagnostic is found reports it. -/
theorem report_singleton (d : Diag) : report [d] = [d] := by
  have ho : once [d] = [d] := by
    by_cases h : d.about = "" <;>
      simp [once, h, Diag.isFirst, List.eraseDups_cons]
  cases hp : d.code.phase <;> simp [report, inPhase, hp, ho]

@[simp] theorem report_nil : report [] = [] := rfl

/-! ## The order of checking -/

theorem Diag.isFirst_perm {ds es : List Diag} (h : ds.Perm es) (d : Diag) :
    d.isFirst ds = d.isFirst es := by
  rw [Bool.eq_iff_iff, Diag.isFirst_iff, Diag.isFirst_iff]
  exact ⟨fun H e he => H e (h.mem_iff.2 he), fun H e he => H e (h.mem_iff.1 he)⟩

theorem perm_of_nodup {l m : List Diag} (hl : l.Nodup) (hm : m.Nodup) (h : ∀ d, d ∈ l ↔ d ∈ m) :
    l.Perm m := by
  rw [List.perm_iff_count]
  intro d
  have cl := List.nodup_iff_count.1 hl d
  have cm := List.nodup_iff_count.1 hm d
  by_cases hd : d ∈ l
  · have := List.count_pos_iff.2 hd
    have := List.count_pos_iff.2 ((h d).1 hd)
    omega
  · rw [List.count_eq_zero.2 hd, List.count_eq_zero.2 (fun h' => hd ((h d).2 h'))]

theorem once_perm {ds es : List Diag} (h : ds.Perm es) : (once ds).Perm (once es) := by
  refine (h.filter _).append (perm_of_nodup (nodup_eraseDups _) (nodup_eraseDups _) fun d => ?_)
  simp only [List.mem_eraseDups, List.mem_filter, h.mem_iff, Diag.isFirst_perm h]

/-- **What a body reports doesn't depend on the order in which its diagnostics are found.** -/
theorem report_perm {ds es : List Diag} (h : ds.Perm es) : (report ds).Perm (report es) := by
  have hp : ∀ φ, (inPhase φ ds).Perm (inPhase φ es) := fun _ => h.filter _
  have hn : ∀ φ, inPhase φ ds ≠ [] ↔ inPhase φ es ≠ [] := fun φ => by
    exact not_congr ⟨fun h => List.perm_nil.1 (h ▸ hp φ).symm, fun h => List.perm_nil.1 (h ▸ hp φ)⟩
  unfold report
  simp only [hn]
  split
  · exact once_perm (hp _)
  · split
    · exact hp _
    · split <;> exact hp _

/-! ## What phases cost -/

/-- Fixing an error may show others: a body with an error of types and a match that misses a
variant reports the first alone, and the second once the first is gone. So the diagnostics of a
program aren't those that would be left after fixing the ones it reports. -/
example : report [⟨1, .mismatch, ""⟩, ⟨2, .uncovered, ""⟩] = [⟨1, .mismatch, ""⟩] ∧
    report [⟨2, .uncovered, ""⟩] = [⟨2, .uncovered, ""⟩] := by decide

/-- One misspelled name used three times is one diagnostic, at its first use, whatever the
order in which the uses are found; another name has its own. -/
example : report [⟨7, .unknownName, "countt"⟩, ⟨3, .unknownName, "countt"⟩,
    ⟨9, .unknownName, "orders.countt"⟩, ⟨5, .unknownName, "countt"⟩] =
    [⟨3, .unknownName, "countt"⟩, ⟨9, .unknownName, "orders.countt"⟩] := by decide

end Stilt.Recovery
