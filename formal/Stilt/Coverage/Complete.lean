import Stilt.Coverage.Follow

/-!
# The exhaustiveness rule accepts every exhaustive `match`

The calculus types a `match` with `Exhaustive D (armRows arms) [τ]`, a derivation of the
algorithm's steps, and `Exhaustive.sound` proves that such arms cover every value. This file
proves the converse, `Exhaustive.complete`: arms that cover every value have a derivation. So the
rule refuses no exhaustive `match` (patterns.algorithm).

The proof runs the algorithm on the rows, whose answer is `no` since no value is left, and turns
each step into a rule. The algorithm drops a constructor with a field whose type has no values,
and the rule asks for its rows: `exhaustive_dead` covers them.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-! ## Lists -/

theorem patsFit_wilds : ∀ us : List Ty, ∃ σs, PatsFit D (List.replicate us.length .wild) us σs :=
  fun us => (wild_row us).1.1

/-- The columns of a list pattern before a rest, for a list of `n` elements. -/
theorem prefix_row {σ : Ty} {ps : List Pattern} {σs : List Ty} {n : Nat} (hn : ps.length ≤ n)
    (h : PatsFit D ps (List.replicate ps.length σ) σs) (hc : patternsHaveConst ps = false) :
    Good.Row D (List.replicate n σ) (ps ++ List.replicate (n - ps.length) .wild) ∧
      readRow D (List.replicate n σ) (ps ++ List.replicate (n - ps.length) .wild) =
        readRow D (List.replicate ps.length σ) ps ++ wilds (n - ps.length) := by
  have hsplit : List.replicate n σ = List.replicate ps.length σ ++ List.replicate (n - ps.length) σ := by
    rw [List.replicate_append_replicate]; congr 1; omega
  obtain ⟨⟨⟨_, hw⟩, hwc⟩, hwr⟩ := wild_row (D := D) (List.replicate (n - ps.length) σ)
  rw [List.length_replicate] at hw hwc hwr
  rw [hsplit, readAll_append (by simp), hwr]
  exact ⟨⟨⟨_, patsFit_append h hw⟩, by rw [hasConst_append, hc, hwc]; rfl⟩, rfl⟩

/-- A list's rows of one length follow the step on that length. -/
theorem follows_len {σ : Ty} (n : Nat) : ∀ {p : Pattern} {σs : List Ty}, PatFits D p (.list σ) σs →
    p.hasConst = false → Follows D (listRow n false) (specHead (.len n) (List.replicate n σ).length)
      (List.replicate n σ) p (read D false (.list σ) p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild fun _ => by simp [listRow]
  | _, _, .const .., h => nomatch h
  | _, _, .list (ps := ps) (r := r) h, hc => by
    have hlen := (readAll_fits (m := false) (D := D) · h |>.length)
    cases r with
    | exact =>
      by_cases hn : ps.length = n
      · subst hn
        exact .one (ps := ps) (fun _ => by simp [listRow]) ⟨⟨_, h⟩, hc⟩
          (by simp [read, Pat.alts, specHead, fieldsOf, readRow])
      · exact .drops (fun _ => by simp [listRow, hn]) (by simp [read, Pat.alts, specHead, hn])
    | any | bind => exact follows_prefix (.len n) h hc (by simp [listRow]) (by simp [listRow]) rfl
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_len n hp h.1) (follows_len n hq h.2)
where
  follows_prefix {σ : Ty} {n : Nat} (c : Ctor) {ps : List Pattern} {σs : List Ty} {f : Spec} {p : Pattern}
      (h : PatsFit D ps (List.replicate ps.length σ) σs) (hc : patternsHaveConst ps = false)
      (hf : ps.length ≤ n → ∀ rest, f p rest = [(ps ++ List.replicate (n - ps.length) .wild) ++ rest])
      (hf' : ¬ ps.length ≤ n → ∀ rest, f p rest = []) {r : Pat}
      (hr : r = .prefix (readRow D (List.replicate ps.length σ) ps)) :
      Follows D f (specHead c (List.replicate n σ).length) (List.replicate n σ) p r := by
    subst hr
    have hl : (readRow D (List.replicate ps.length σ) ps).length = ps.length := by
      have : ∀ (ps : List Pattern) (us : List Ty), ps.length = us.length → (readRow D us ps).length = ps.length := by
        intro ps
        induction ps with
        | nil => intro us _; cases us <;> rfl
        | cons p ps ih =>
          intro us h
          cases us with
          | nil => exact nomatch h
          | cons u us =>
            simp only [readRow, readAll, List.length_cons]
            rw [show (readAll D false us ps).length = _ from ih us (by simpa using h)]
      exact this _ _ (by simp)
    by_cases hn : ps.length ≤ n
    · obtain ⟨hg, hr⟩ := prefix_row hn h hc
      exact .one (hf hn) hg (by rw [hr]; simp [Pat.alts, specHead, hl, hn])
    · exact .drops (hf' hn) (by simp [Pat.alts, specHead, hl, hn])

/-- The rows of the lists with at least `n` elements follow the step on them: those before a rest
of at most `n` patterns, and, for the rule's rows of exactly `n`, none that lists all of them. -/
theorem follows_long {σ : Ty} (n : Nat) (long : Bool) : ∀ {p : Pattern} {σs : List Ty},
    PatFits D p (.list σ) σs → p.hasConst = false →
    (∀ a ∈ (read D false (.list σ) p).alts, a.reach ≤ n) →
    Follows D (listRow n long) (specHead (.atLeast n) (List.replicate n σ).length)
      (List.replicate n σ) p (read D false (.list σ) p)
  | _, _, .wild, _, _ | _, _, .bind, _, _ => .wild fun _ => by simp [listRow]
  | _, _, .const .., h, _ => nomatch h
  | _, _, .list (ps := ps) (r := r) h, hc, hreach => by
    cases r with
    | exact =>
      have : ps.length ≠ n := by
        have := hreach _ (by simp only [read, Pat.alts]; exact List.mem_singleton.2 rfl)
        simp only [Pat.reach] at this
        omega
      exact .drops (fun _ => by simp [listRow, this]) (by simp [read, Pat.alts, specHead])
    | any | bind =>
      exact follows_len.follows_prefix (.atLeast n) h hc (by simp +contextual [listRow]) (by simp +contextual [listRow]) rfl
  | _, _, .or hp hq _, h, hreach => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or] at hreach ⊢
    exact .or (fun _ => rfl)
      (follows_long n long hp h.1 fun a ha => hreach a (List.mem_append_left _ ha))
      (follows_long n long hq h.2 fun a ha => hreach a (List.mem_append_right _ ha))

/-! ## Rows that need no split -/

/-- A row whose first pattern matches anything leaves the rest of it to the default matrix. -/
theorem mem_default {τ : Ty} {τs : List Ty} {P : Rows} {p : Pattern} {rest : List Pattern}
    (h : p :: rest ∈ P) (hg : Good.Row D (τ :: τs) (p :: rest)) (hw : .wild ∈ (read D false τ p).alts) :
    rest ∈ specialize defaultRow P ∧ Good.Row D τs rest := by
  obtain ⟨⟨_, hf⟩, hc⟩ := hg
  simp only [patternsHaveConst, Bool.or_eq_false_iff] at hc
  cases hf with
  | cons hp hrest =>
    refine ⟨?_, ⟨_, hrest⟩, hc.2⟩
    obtain ⟨L, h₁, h₂, h₃⟩ := follows_default hp hc.1 rest
    have : [] ∈ (read D false τ p).alts.filterMap onlyWild := List.mem_filterMap.2 ⟨_, hw, rfl⟩
    rw [h₃] at this
    obtain ⟨ps, hps, -⟩ := List.mem_map.1 this
    obtain ⟨⟨_, hfit⟩, -⟩ := h₂ ps hps
    cases hfit
    exact List.mem_flatMap.2 ⟨p :: rest, h, by simp only [h₁]; exact List.mem_map.2 ⟨[], hps, rfl⟩⟩

theorem exhaustive_wild : ∀ {τs : List Ty} {P : Rows} {row : List Pattern}, row ∈ P →
    Good.Row D τs row → (readRow D τs row).all Pat.isWild = true → Exhaustive D P τs
  | [], _, _, h, ⟨⟨_, hf⟩, _⟩, _ => by cases hf; exact .done h
  | τ :: τs, _, [], _, ⟨⟨_, hf⟩, _⟩, _ => nomatch hf
  | τ :: τs, P, p :: rest, h, hg, hw => by
    simp only [readRow, readAll, List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨hm, hg'⟩ := mem_default h hg (by rw [Pat.eq_wild hw.1]; exact List.mem_singleton.2 rfl)
    exact .default (exhaustive_wild hm hg' hw.2)

/-- Columns with a type without values need no row (patterns.types-without-values). -/
theorem exhaustive_dead : ∀ {us τs : List Ty} {P : Rows}, (∃ u ∈ us, ¬ Ty.Inhabited D u) →
    Exhaustive D P (us ++ τs)
  | [], _, _, h => by obtain ⟨_, h, -⟩ := h; exact nomatch h
  | u :: us, _, _, h => by
    by_cases hu : Ty.Inhabited D u
    · refine .default (exhaustive_dead ?_)
      obtain ⟨u', h', hn⟩ := h
      rcases List.mem_cons.1 h' with rfl | h'
      · exact absurd hu hn
      · exact ⟨u', h', hn⟩
    · exact .empty hu

/-! ## A run as a derivation -/

theorem split_no {n : Nat} {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {rest : List Pat} {c : Ctor}
    {us : List Ty} (hc : Splitter D τ c us) (h : split D n τ τs rows .wild rest c = .no) :
    useful D n (us ++ τs) (leaves (specHead c us.length) rows) (wilds us.length ++ rest) = .no := by
  rw [split, hc.fieldsOf] at h
  simp only [specHead] at h
  change _ = _ at h
  generalize he : useful D n (us ++ τs) (spec c us.length rows) (wilds us.length ++ rest) = a at h
  cases a <;> simp only [Answer.rebuild, reduceCtorEq] at h
  exact he

theorem wilds_append (us τs : List Ty) : wilds us.length ++ wilds τs.length = wilds (us ++ τs).length := by
  simp [wilds, List.replicate_append_replicate]

/-- **A run that finds nothing left is a derivation.** -/
theorem exhaustive_of_no (hD : D.WellFormed) : ∀ (n : Nat) {τs : List Ty} {P : Rows},
    (∀ row ∈ P, Good.Row D τs row) →
    useful D n τs (P.map (readRow D τs)) (wilds τs.length) = .no → Exhaustive D P τs
  | 0, _, _, _, h => nomatch h
  | n + 1, [], P, hP, h => by
    rw [show wilds ([] : List Ty).length = [] from rfl, useful_nil] at h
    split at h
    · rename_i hw
      obtain ⟨r, hr, -⟩ := List.any_eq_true.1 hw
      rcases mem_expand.1 hr with ⟨-, hr⟩ | ⟨p, rest, hr, -⟩ <;> obtain ⟨row, hrow, he⟩ := List.mem_map.1 hr
      · obtain ⟨⟨_, hf⟩, -⟩ := hP row hrow
        cases hf
        exact .done hrow
      · cases row <;> simp [readRow, readAll] at he
    · exact nomatch h
  | n + 1, τ :: τs, P, hP, h => by
    rw [show wilds (τ :: τs).length = .wild :: wilds τs.length from List.replicate_succ, useful_cons] at h
    split at h
    · rename_i hw
      obtain ⟨r, hr, hall⟩ := List.any_eq_true.1 hw
      rcases mem_expand.1 hr with ⟨-, hin⟩ | ⟨p, rest, hin, a, ha, rfl⟩ <;>
        obtain ⟨row, hrow, he⟩ := List.mem_map.1 hin <;> obtain ⟨⟨_, hf⟩, hc⟩ := hP row hrow <;> cases hf
      · simp [readRow, readAll] at he
      · simp only [readRow, readAll, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [List.all_cons, Bool.and_eq_true] at hall
        obtain ⟨hm, hg⟩ := mem_default hrow (hP _ hrow) (Pat.eq_wild hall.1 ▸ ha)
        exact .default (exhaustive_wild hm hg hall.2)
    rename_i hw
    clear hw
    -- One constructor's step gives the rule's premise for it.
    have one : ∀ {f : Spec} {c : Ctor} {us : List Ty}, Splitter D τ c us →
        (∀ p rest σs, p :: rest ∈ P → PatFits D p τ σs → p.hasConst = false →
          Follows D f (specHead c us.length) us p (read D false τ p)) →
        split D n τ τs (expand (P.map (readRow D (τ :: τs)))) .wild (wilds τs.length) c = .no →
        Exhaustive D (specialize f P) (us ++ τs) := by
      intro f c us hc hf hs
      obtain ⟨h₁, h₂⟩ := Follows.rows hP hf
      have := split_no hc hs
      rw [h₂, wilds_append] at this
      exact exhaustive_of_no hD n h₁ this
    refine Classical.byCases (p := Ty.Inhabited D τ) (fun hlive => ?_) .empty
    simp only [step] at h
    split at h
    · rename_i hlist
      cases τ <;> simp only [Ty.isList, Bool.false_eq_true] at hlist
      rename_i σ
      have hall := firstYes_no h
      generalize hL : longest (expand (P.map (readRow D (.list σ :: τs)))) .wild = L at hall
      have hreach : ∀ p rest σs, p :: rest ∈ P → PatFits D p (.list σ) σs → p.hasConst = false →
          ∀ a ∈ (read D false (.list σ) p).alts, a.reach ≤ L := by
        intro p rest _ hm _ _ a ha
        rw [← hL]
        exact longest_row (rest := readRow D τs rest)
          (mem_expand.2 (.inr ⟨_, _, List.mem_map.2 ⟨_, hm, rfl⟩, a, ha, rfl⟩))
      have long := hall (.atLeast L) (mem_listCases.2 (.inr rfl))
      refine .list L (fun k hk => ?_)
        (one .long (fun p rest σs hm hp hc => follows_long L true hp hc (hreach p rest σs hm hp hc)) long)
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact one (.ctor .list) (fun p rest σs _ hp hc => follows_len k hp hc)
          (hall (.len k) (mem_listCases.2 (.inl ⟨k, hk, rfl⟩)))
      · exact one .long (fun p rest σs hm hp hc => follows_long k false hp hc (hreach p rest σs hm hp hc)) long
    rename_i hlist
    clear hlist
    split at h
    · rename_i hcs
      cases hC : ctorsOf D τ with
      | none => simp [hC] at hcs
      | some cs =>
        clear hcs
        rw [hC, Option.getD_some] at h
        have hall := firstYes_no h
        have ctor : ∀ {f : Spec} {c : Ctor} {us : List Ty}, HasCtor D τ c us →
            (∀ p rest σs, p :: rest ∈ P → PatFits D p τ σs → p.hasConst = false →
              Follows D f (specHead c us.length) us p (read D false τ p)) →
            Exhaustive D (specialize f P) (us ++ τs) := by
          intro f c us hc hf
          by_cases hus : ∀ u ∈ us, Ty.Inhabited D u
          · exact one (.ctor hc) hf (hall _ (hc.listed hC hus))
          · simp only [Classical.not_forall] at hus
            obtain ⟨u, hu, hn⟩ := hus
            exact exhaustive_dead ⟨u, hu, hn⟩
        cases hlive <;> try (simp only [ctorsOf, reduceCtorEq] at hC)
        case bool =>
          exact .bool (ctor .bool fun _ _ _ _ => follows_bool true) (ctor .bool fun _ _ _ _ => follows_bool false)
        case unit => exact .unit (ctor .unit fun _ _ _ _ => follows_unit)
        case tuple => exact .tuple (ctor .tuple fun _ _ _ _ => follows_tuple)
        case record hr hl _ => exact .record hr hl (ctor (.record hr hl) fun _ _ _ _ => follows_record hD hr hl)
        case variant T args t _ ht hl _ _ =>
          refine .variant ht hl fun c hc => ?_
          have hlook : (t.ctorsAt args).lookup c.1 = some c.2 := lookup_of_mem_nodup (by
            have := hD.ctorNames t (List.mem_of_find?_eq_some ht)
            simpa [VariantDecl.ctorsAt, Function.comp_def] using this) hc
          exact ctor (.variant ht hl hlook) fun _ _ _ _ => follows_variant ht hlook
    · obtain ⟨h₁, h₂⟩ := Follows.rows hP fun p rest σs _ => follows_default
      refine .default (exhaustive_of_no hD n h₁ ?_)
      rw [defaults_eq, h₂] at h
      generalize he : useful D n τs _ _ = a at h
      cases a <;> simp only [Answer.after, reduceCtorEq] at h
      exact he

/-- **The rule accepts every exhaustive `match`** (patterns.algorithm): when an arm without a guard
or a constant matches each value of the type, the arms have the derivation that the typing of a
`match` asks for. -/
theorem Exhaustive.complete (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {s : TySubst} (hs : Shown D τ s (arms.map Arm.pattern)) (η : REnv)
    (hall : ∀ v, typedAt D s η v τ → ∃ a ∈ arms, a.counts = true ∧ Hits a.pattern v) :
    Exhaustive D (armRows arms) [τ] := by
  have hrows : (armRows arms).map (readRow D [τ]) = covering D false τ arms := by
    simp [armRows, covering, readRow, readAll, Function.comp_def]
  have hfit := covering_fit (m := false) hD h
  refine exhaustive_of_no hD (fuelFor (covering D false τ arms) .wild) (fun row hrow => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨ha, hc⟩ := List.mem_filter.1 ha
    obtain ⟨σs, hp⟩ := h a ha
    exact ⟨⟨_, .cons hp .nil⟩, by simp [patternsHaveConst, Arm.noConst hc]⟩
  · rw [hrows]
    change useful D _ [τ] _ [.wild] = .no
    cases hu : useful D (fuelFor (covering D false τ arms) .wild) [τ] (covering D false τ arms) [.wild] with
    | no => rfl
    | out => exact absurd hu (fuelFor_ends hD.ctorNames hfit .wild)
    | yes w =>
      exfalso
      have says := useful_says (typedAt_reads hD s η) hD.ctorNames
        (fuelFor (covering D false τ arms) .wild) hfit (.cons .wild .nil)
      rw [hu] at says
      obtain ⟨l, hlt, hl⟩ := hs.ints
      obtain ⟨vs, hvs, hm⟩ := useful_real (typedAt_makes hD hs.views hs.args η) hD.ctorNames hlt _ hfit
        (.cons .wild .nil) (fun σ hσ => List.mem_singleton.1 hσ ▸ hs.good) (covering_ints hl) hu
      have hrow := (says.1 vs hvs hm).2
      cases hvs with
      | cons hv hvs =>
        cases hvs
        obtain ⟨r, hr, hrm⟩ := (covering_matches (m := false) hD h hv).2 (hall _ hv)
        rw [hrow r hr] at hrm
        exact nomatch hrm

/-- The algorithm and the rule agree on the arms of a `match`. -/
theorem uncovered_exhaustive (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {s : TySubst} (hs : Shown D τ s (arms.map Arm.pattern)) (hno : uncovered D τ arms = .no) :
    Exhaustive D (armRows arms) [τ] :=
  Exhaustive.complete hD h hs (fun _ => []) fun _ hv => uncovered_no hD h hno s _ hv

end Stilt.Coverage
