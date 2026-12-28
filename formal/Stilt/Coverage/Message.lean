import Stilt.Coverage.Arms

/-!
# The missing pattern as a message shows it

`Pat.shown` is the pattern of the language that stands for a witness, and `Pat.text` its text, the
one that `these patterns don't cover …` shows. A message writes `_` for an integer or a string
that no pattern of the column names, so its pattern may match values that an arm covers, as it
does for an `i64` matched with `1`: the missing values are among those that it matches.

`uncovered_shown` proves of the pattern shown that it is one of the type, which a program can
write as an arm (patterns.non-exhaustive-matches), and that it matches a value that no arm without
a guard or a constant does. So adding it as an arm covers some value more.
-/

namespace Stilt.Coverage

variable {D : Decls}

mutual

/-- The pattern that stands for a witness. -/
def Pat.shown : Pat → Pattern
  | .wild | .other _ => .wild
  | .prefix ps => .list (patsShown ps) .any
  | .or p q => .or p.shown q.shown
  | .ctor c ps =>
    match c with
    | .variant T C => .variant T C (patsShown ps)
    | .record R names => .record R (names.zip (patsShown ps))
    | .tuple _ => .tuple (patsShown ps)
    | .unit => .unit
    | .bool b => .bool b
    | .int n => .int n
    | .str s => .str s
    | .len _ => .list (patsShown ps) .exact
    | .atLeast _ => .list (patsShown ps) .any

def patsShown : List Pat → List Pattern
  | [] => []
  | p :: ps => p.shown :: patsShown ps

end

/-! ## A witness is a pattern of the types -/

mutual

/-- A witness's patterns are of constructors of the types. -/
inductive Pat.Sees (D : Decls) : Pat → Ty → Prop
  | wild {τ : Ty} : Pat.Sees D .wild τ
  | other {ks : List Ctor} {τ : Ty} : Pat.Sees D (.other ks) τ
  | ctor {τ : Ty} {c : Ctor} {us : List Ty} {ps : List Pat} :
      Splitter D τ c us → SeesAll D ps us → Pat.Sees D (.ctor c ps) τ

inductive SeesAll (D : Decls) : List Pat → List Ty → Prop
  | nil : SeesAll D [] []
  | cons {p : Pat} {ps : List Pat} {τ : Ty} {τs : List Ty} :
      Pat.Sees D p τ → SeesAll D ps τs → SeesAll D (p :: ps) (τ :: τs)

end

theorem sees_wilds : ∀ us : List Ty, SeesAll D (wilds us.length) us
  | [] => .nil
  | _ :: us => by rw [List.length_cons, wilds, List.replicate_succ]; exact .cons .wild (sees_wilds us)

theorem SeesAll.split : ∀ {us τs : List Ty} {w : List Pat}, SeesAll D w (us ++ τs) →
    SeesAll D (w.take us.length) us ∧ SeesAll D (w.drop us.length) τs
  | [], _, _, h => ⟨by simpa using SeesAll.nil, by simpa using h⟩
  | _ :: us, _, _, h => by
    cases h with
    | cons hp h => exact ⟨.cons hp h.split.1, h.split.2⟩

theorem split_sees {n : Nat} {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {p : Pat} {rest : List Pat}
    {c : Ctor} {us : List Ty} (hc : Splitter D τ c us)
    (ih : ∀ {τs rows q w}, RowsFit D rows τs → FitsAll D q τs → useful D n τs rows q = .yes w → SeesAll D w τs)
    (hr : RowsFit D rows (τ :: τs)) (hp : p.Fits D τ) (hrest : FitsAll D rest τs) {w : List Pat}
    (h : split D n τ τs rows p rest c = .yes w) : SeesAll D w (τ :: τs) := by
  rw [split, hc.fieldsOf] at h
  split at h
  · rename_i ps hsp
    generalize ha : useful D n (us ++ τs) (spec c us.length rows) (ps ++ rest) = a at h
    cases a <;> simp only [Answer.rebuild, reduceCtorEq, Answer.yes.injEq] at h
    subst h
    have := (ih (hc.rows_fit hr) ((hc.head_fits hp hsp).append hrest) ha).split
    exact .cons (.ctor hc this.1) this.2
  · exact nomatch h

theorem missing_sees (hD : Decls.CtorsOnce D) (τ : Ty) (seen : List Ctor) :
    (missing (ctorsOf D τ) seen).Sees D τ := by
  unfold missing
  split
  · exact .wild
  · split
    · rename_i cs hC
      split
      · rename_i c hfind
        have hc := (ctorsOf_has hD hC (List.mem_of_find?_eq_some hfind)).1
        exact .ctor (.ctor hc) (sees_wilds _)
      · exact .wild
    · exact .other

/-- A witness is of patterns of the types. -/
theorem useful_sees (hD : Decls.CtorsOnce D) : ∀ (n : Nat) {τs : List Ty} {rows : List (List Pat)}
    {q w : List Pat}, RowsFit D rows τs → FitsAll D q τs → useful D n τs rows q = .yes w → SeesAll D w τs
  | 0, _, _, _, _, _, _, h => nomatch h
  | n + 1, τs, rows₀, q, w, hr₀, hq, h => by
    obtain ⟨hr, -⟩ := hr₀.expand
    have ih := fun {τs rows q w} => useful_sees hD n (τs := τs) (rows := rows) (q := q) (w := w)
    cases hq with
    | nil =>
      rw [useful_nil] at h
      split at h <;> cases h
      exact .nil
    | @cons p rest τ τs hp hrest =>
      rw [useful_cons] at h
      split at h
      · exact nomatch h
      clear hr₀
      generalize expand rows₀ = rows at hr h
      have lists : τ.isList = true →
          firstYes (split D n τ τs rows p rest) (listCases (longest rows p)) = .yes w →
          SeesAll D w (τ :: τs) := by
        intro hlist h
        cases τ <;> simp only [Ty.isList, Bool.false_eq_true] at hlist
        obtain ⟨c, hc, hw⟩ := firstYes_yes h
        rcases mem_listCases.1 hc with ⟨k, -, rfl⟩ | rfl
        · exact split_sees (.ctor .list) ih hr hp hrest hw
        · exact split_sees .long ih hr hp hrest hw
      cases p with
      | or a b =>
        obtain ⟨a', ha', hw⟩ := firstYes_yes h
        exact ih hr (.cons (hp.alts a' ha').1 hrest) hw
      | other ks => cases hp
      | «prefix» ps =>
        cases hp with
        | «prefix» _ => exact lists rfl (by simpa only [step, Ty.isList, ↓reduceIte] using h)
      | ctor c ps =>
        simp only [step] at h
        split at h
        · exact lists ‹_› h
        · have hp' := hp
          cases hp with
          | ctor hc _ => exact split_sees (.ctor hc) ih hr hp' hrest h
      | wild =>
        simp only [step] at h
        split at h
        · exact lists ‹_› h
        split at h
        · obtain ⟨c, hc, hw⟩ := firstYes_yes h
          cases hC : ctorsOf D τ with
          | none => rw [hC] at hc; exact nomatch hc
          | some cs =>
            rw [hC] at hc
            exact split_sees (.ctor (ctorsOf_has hD hC hc).1) ih hr hp hrest hw
        · generalize ha : useful D n τs (defaults rows) rest = a at h
          cases a <;> simp only [Answer.after, reduceCtorEq, Answer.yes.injEq] at h
          subst h
          exact .cons (missing_sees hD τ _) (ih (defaults_fit hr) hrest ha)

/-! ## The pattern shown fits, and matches what the witness does -/

theorem fieldPats_zip {types : List (Name × Ty)} : ∀ {declared : List (Name × Ty)} {ps : List Pattern},
    PatsFit D ps (types.map Prod.snd) [] → (∀ f ∈ types, declared.lookup f.1 = some f.2) →
    FieldPatsFit D declared ((types.map Prod.fst).zip ps) [] := by
  induction types with
  | nil => intro _ ps h _; cases h; exact .nil
  | cons f types ih =>
    intro declared ps h ht
    generalize hσ : ([] : List Ty) = σs at h
    cases h with
    | cons hp hs =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hσ.symm
      exact .cons (σs := []) (σs' := []) (ht f List.mem_cons_self) hp
        (ih hs fun g hg => ht g (List.mem_cons_of_mem _ hg))

mutual

/-- The pattern shown for a witness fits the witness's type, and binds nothing. -/
theorem shown_fits (hD : D.WellFormed) : ∀ {p : Pat} {τ : Ty}, p.Sees D τ → PatFits D p.shown τ []
  | _, _, .wild | _, _, .other => .wild
  | _, _, .ctor .long h => by
    have hp := patsShown_fit hD h
    have hl := hp.types_length
    rw [List.length_replicate] at hl
    rw [← hl] at hp
    exact .list (r := .any) hp
  | _, _, .ctor (.ctor hc) h => by
    have hp := patsShown_fit hD h
    cases hc with
    | bool => exact .bool
    | unit => exact .unit
    | int hk => exact .int hk
    | str => exact .str
    | tuple => exact .tuple hp
    | list =>
      have hl := hp.types_length
      rw [List.length_replicate] at hl
      rw [← hl] at hp
      exact .list (r := .exact) hp
    | variant ht hl hC => exact .variant ht hl hC hp
    | @record R args r hr hl =>
      have hn : ((r.fieldsAt args).map Prod.fst).Nodup := by
        rw [names_fieldsAt]; exact hD.fieldNames r (List.mem_of_find?_eq_some hr)
      have hlen := hp.types_length
      simp only [Pat.shown]
      rw [← names_fieldsAt r args]
      refine .record hr hl ?_ (fieldPats_zip hp fun f hf => lookup_of_mem_nodup hn hf)
      rw [(map_fst_zip (by rw [hlen]; simp [RecordDecl.fieldsAt])).1]
      exact hn

theorem patsShown_fit (hD : D.WellFormed) : ∀ {ps : List Pat} {τs : List Ty}, SeesAll D ps τs →
    PatsFit D (patsShown ps) τs []
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (σs := []) (σs' := []) (shown_fits hD h) (patsShown_fit hD hs)

end

theorem shown_field {names : List Name} (hn : names.Nodup) : ∀ {ps : List Pat} {fields : List (Name × Value)},
    fields.map Prod.fst = names → matchesAll ps (fields.map Prod.snd) = true →
    (∀ p ∈ ps, ∀ v, p.matches v = true → Hits p.shown v) →
    ∀ fp ∈ names.zip (patsShown ps), ∃ v, fields.lookup fp.1 = some v ∧ (fp.2.matchOn v).isSome = true := by
  induction names with
  | nil => intro _ _ _ _ _ fp h; exact nomatch h
  | cons f names ih =>
    intro ps fields hf hm hs fp h
    rcases fields with _ | ⟨⟨g, v⟩, fields⟩
    · exact nomatch hf
    simp only [List.map_cons, List.cons.injEq] at hf
    obtain ⟨rfl, hf⟩ := hf
    rcases ps with _ | ⟨p, ps⟩
    · exact nomatch hm
    simp only [List.map_cons, matchesAll, Bool.and_eq_true] at hm
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨v, by simp, hs p List.mem_cons_self v hm.1⟩
    · obtain ⟨w, hw, hit⟩ := ih (List.nodup_cons.1 hn).2 hf hm.2
        (fun p hp => hs p (List.mem_cons_of_mem _ hp)) fp h
      refine ⟨w, ?_, hit⟩
      have : fp.1 ≠ g := fun he => (List.nodup_cons.1 hn).1 (he ▸ (List.of_mem_zip h).1)
      rw [List.lookup_cons, beq_false_of_ne this]
      exact hw

theorem length_shown : ∀ ps : List Pat, (patsShown ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [patsShown, length_shown ps]

theorem shown_rows : ∀ {ps : List Pat} {ws : List Value}, matchesAll ps ws = true →
    (∀ p ∈ ps, ∀ v, p.matches v = true → Hits p.shown v) → RowMatches (patsShown ps) ws
  | [], [], _, _ => rowMatches_nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | p :: ps, w :: ws, h, hs => by
    simp only [matchesAll, Bool.and_eq_true] at h
    exact rowMatches_cons.2 ⟨hs p List.mem_cons_self w h.1,
      shown_rows h.2 fun p hp => hs p (List.mem_cons_of_mem _ hp)⟩

/-- A constructor's pattern matches the values that it builds from parts that its patterns
match. -/
theorem ctor_hits {c : Ctor} {ps : List Pat} {v : Value} {ws : List Value} (ho : c.opens v = some ws)
    (hm : matchesAll ps ws = true) (hs : ∀ p ∈ ps, ∀ v, p.matches v = true → Hits p.shown v)
    (hn : ∀ R names, c = .record R names → names.Nodup) : Hits (Pat.ctor c ps).shown v := by
  have hrow := shown_rows hm hs
  have hlen := length_shown ps
  have hl := matchesAll_length hm
  cases c with
  | variant | tuple | unit | bool | int | str =>
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho <;> (try split at ho) <;> cases ho <;>
      simp_all [Hits, Pat.shown, Pattern.matchOn, RowMatches]
  | record R names =>
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho
    split at ho <;> cases ho
    rename_i hf
    exact matchOnFields_iff.2 (shown_field (hn R names rfl) hf hm hs)
  | len n =>
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho
    split at ho <;> cases ho
    exact (matchOnList_iff _ _ _).2 ⟨by omega, fun _ => by omega, by
      rw [hlen, hl, List.take_length]; exact hrow⟩
  | atLeast n =>
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho
    split at ho <;> cases ho
    rw [List.length_take] at hl
    exact (matchOnList_iff _ _ _).2 ⟨by omega, nofun, by
      rw [hlen, show ps.length = n by omega]; exact hrow⟩

mutual

/-- The pattern shown matches every value that the witness does. -/
theorem shown_hits (hD : D.WellFormed) : ∀ {p : Pat} {τ : Ty}, p.Sees D τ → ∀ v, p.matches v = true →
    Hits p.shown v
  | _, _, .wild | _, _, .other => fun _ _ => rfl
  | _, _, .ctor hc h => by
    have hall := shown_hits_all hD h
    intro v hm
    simp only [Pat.matches] at hm
    split at hm
    · rename_i ho
      refine ctor_hits ho hm hall fun R names he => ?_
      subst he
      cases hc with
      | ctor hc => cases hc with
        | record hr _ => exact hD.fieldNames _ (List.mem_of_find?_eq_some hr)
    · exact nomatch hm

theorem shown_hits_all (hD : D.WellFormed) : ∀ {ps : List Pat} {τs : List Ty}, SeesAll D ps τs →
    ∀ p ∈ ps, ∀ v, p.matches v = true → Hits p.shown v
  | _, _, .nil => nofun
  | _, _, .cons h hs => List.forall_mem_cons.2 ⟨shown_hits hD h, shown_hits_all hD hs⟩

end

/-- **The missing pattern of a message is a pattern of the type**, and it matches a value of the
type that no arm without a guard or a constant does (patterns.non-exhaustive-matches). -/
theorem uncovered_shown (hD : D.WellFormed) {τ : Ty} {arms : List Arm} (h : ArmsFit D τ arms)
    {w : List Pat} (hw : uncovered D τ arms = .yes w) {s : TySubst}
    (hs : Shown D τ s (arms.map Arm.pattern)) (η : REnv) : ∃ p, w = [p] ∧ PatFits D p.shown τ [] ∧
      ∃ v, typedAt D s η v τ ∧ Hits p.shown v ∧ ∀ a ∈ arms, a.counts = true → ¬ Hits a.pattern v := by
  obtain ⟨p, rfl, ⟨v, hv, hm⟩, hnone⟩ := uncovered_value hD h hw hs η
  have hsees := useful_sees hD.ctorNames _ (covering_fit (m := true) hD h) (.cons .wild .nil) hw
  cases hsees with
  | cons hp _ => exact ⟨p, rfl, shown_fits hD hp, v, hv, shown_hits hD hp v hm, hnone v hv hm⟩

end Stilt.Coverage
