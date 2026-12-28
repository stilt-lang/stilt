import Stilt.Coverage.Arms

/-!
# The rules take a column apart as the algorithm does

The calculus types a `match` with a derivation of `Exhaustive`, whose rules are written on the
patterns themselves, each with a function that takes the first column apart. The algorithm does
the same on what it reads for them. `Follows` says that a rule and a step of the algorithm leave
the same rows, and this file proves it of every rule but the lists'. `Stilt.Coverage.Complete`
uses it to turn a run of the algorithm into a derivation.
-/

namespace Stilt.Coverage

variable {D : Decls} {m : Bool}

/-- Rows whose patterns fit their columns and hold no constant. -/
def Good.Row (D : Decls) (τs : List Ty) (row : List Pattern) : Prop :=
  (∃ σs, PatsFit D row τs σs) ∧ patternsHaveConst row = false

/-- What the algorithm reads for a row, its or-patterns kept. -/
abbrev readRow (D : Decls) (τs : List Ty) (row : List Pattern) : List Pat := readAll D false τs row

theorem read_or {τ : Ty} {p q : Pattern} :
    read D false τ (.or p q) = .or (read D false τ p) (read D false τ q) := by simp [read, anyOf]

theorem patsFit_append : ∀ {ps qs : List Pattern} {τs τs' σs σs' : List Ty}, PatsFit D ps τs σs →
    PatsFit D qs τs' σs' → PatsFit D (ps ++ qs) (τs ++ τs') (σs ++ σs')
  | _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, _, .cons h hs, h' => by
    rw [List.append_assoc]
    exact .cons h (patsFit_append hs h')

theorem hasConst_append (ps qs : List Pattern) :
    patternsHaveConst (ps ++ qs) = (patternsHaveConst ps || patternsHaveConst qs) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [patternsHaveConst, ih, Bool.or_assoc]

theorem readAll_append {ps qs : List Pattern} : ∀ {us τs : List Ty}, ps.length = us.length →
    readRow D (us ++ τs) (ps ++ qs) = readRow D us ps ++ readRow D τs qs := by
  induction ps with
  | nil => intro us τs h; cases us with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons p ps ih => intro us τs h; cases us with
    | nil => exact nomatch h
    | cons u us => simp only [List.cons_append, readRow, readAll]; rw [show readAll D false _ _ = _ from ih (by simpa using h)]

theorem wild_row : ∀ us : List Ty, Good.Row D us (List.replicate us.length .wild) ∧
    readRow D us (List.replicate us.length .wild) = wilds us.length
  | [] => ⟨⟨⟨_, .nil⟩, rfl⟩, rfl⟩
  | u :: us => by
    obtain ⟨⟨⟨_, h⟩, hc⟩, hr⟩ := wild_row us
    rw [List.length_cons, List.replicate_succ, wilds, List.replicate_succ]
    exact ⟨⟨⟨_, .cons .wild h⟩, by simpa [patternsHaveConst, Pattern.hasConst] using hc⟩, by
      simp only [readRow, readAll, read]; rw [show readAll D false us _ = _ from hr]; rfl⟩

/-- What a step makes of the head of a row: patterns for the columns in its place, or nothing if
it drops the row. -/
abbrev Head := Pat → Option (List Pat)

/-- The step on the rows that begin with `_`. -/
def onlyWild : Head
  | .wild => some []
  | _ => none

/-- The rows that a step leaves. -/
def leaves (h : Head) (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun
    | p :: rest => (h p).map (· ++ rest)
    | [] => none

theorem defaults_eq (rows : List (List Pat)) : defaults rows = leaves onlyWild rows := by
  unfold defaults leaves
  congr 1
  funext r
  rcases r with _ | ⟨p, rest⟩
  · rfl
  · cases p <;> rfl

/-- The rows that a rule makes of one that begins with `p` are those that a step makes of it: each
has patterns for the columns in the place of the first, of the types `us`, before the rest. -/
def Follows (D : Decls) (f : Spec) (h : Head) (us : List Ty) (p : Pattern) (r : Pat) : Prop :=
  ∀ rest : List Pattern, ∃ L : List (List Pattern), f p rest = L.map (· ++ rest) ∧
    (∀ ps ∈ L, Good.Row D us ps) ∧ r.alts.filterMap h = L.map (readRow D us)

theorem Follows.drops {f : Spec} {h : Head} {us : List Ty} {p : Pattern} {r : Pat}
    (hf : ∀ rest, f p rest = []) (hr : r.alts.filterMap h = []) :
    Follows D f h us p r := fun rest => ⟨[], hf rest, nofun, hr⟩

theorem Follows.one {f : Spec} {h : Head} {us : List Ty} {p : Pattern} {r : Pat} {ps : List Pattern}
    (hf : ∀ rest, f p rest = [ps ++ rest]) (hg : Good.Row D us ps)
    (hr : r.alts.filterMap h = [readRow D us ps]) :
    Follows D f h us p r := fun rest => ⟨[ps], hf rest, by simpa using hg, hr⟩

theorem Follows.wild {f : Spec} {c : Ctor} {us : List Ty} {p : Pattern}
    (hf : ∀ rest, f p rest = [List.replicate us.length .wild ++ rest]) :
    Follows D f (specHead c us.length) us p .wild :=
  .one hf (wild_row us).1 (by rw [(wild_row us).2]; simp [Pat.alts, specHead])

theorem Follows.or {f : Spec} {h : Head} {us : List Ty} {p q : Pattern} {r r' : Pat}
    (hf : ∀ rest, f (.or p q) rest = f p rest ++ f q rest) (hp : Follows D f h us p r)
    (hq : Follows D f h us q r') : Follows D f h us (.or p q) (.or r r') := by
  intro rest
  obtain ⟨L, h₁, h₂, h₃⟩ := hp rest
  obtain ⟨L', h₁', h₂', h₃'⟩ := hq rest
  refine ⟨L ++ L', by rw [hf, h₁, h₁', List.map_append], fun ps hps => ?_, ?_⟩
  · exact (List.mem_append.1 hps).elim (h₂ ps) (h₂' ps)
  · rw [Pat.alts, List.filterMap_append, h₃, h₃', List.map_append]

/-- A step's rows read as the rule's. -/
theorem Follows.rows {f : Spec} {h : Head} {us : List Ty} {τ : Ty} {τs : List Ty} {P : Rows}
    (hP : ∀ row ∈ P, Good.Row D (τ :: τs) row)
    (hf : ∀ p rest σs, p :: rest ∈ P → PatFits D p τ σs → p.hasConst = false →
      Follows D f h us p (read D false τ p)) :
    (∀ row ∈ specialize f P, Good.Row D (us ++ τs) row) ∧
      leaves h (expand (P.map (readRow D (τ :: τs)))) =
        (specialize f P).map (readRow D (us ++ τs)) := by
  induction P with
  | nil => exact ⟨nofun, rfl⟩
  | cons row P ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun r hr => hP r (List.mem_cons_of_mem _ hr))
      fun p rest σs hm => hf p rest σs (List.mem_cons_of_mem _ hm)
    obtain ⟨⟨σs, hfit⟩, hc⟩ := hP row List.mem_cons_self
    cases hfit with
    | @cons p rest _ _ σ σ' hp hrest =>
      simp only [patternsHaveConst, Bool.or_eq_false_iff] at hc
      obtain ⟨L, h₁, h₂, h₃⟩ := hf p rest σ List.mem_cons_self hp hc.1 rest
      have hsp : specialize f ((p :: rest) :: P) = L.map (· ++ rest) ++ specialize f P := by
        simp only [specialize, List.flatMap_cons, h₁]
      rw [hsp]
      constructor
      · intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · obtain ⟨ps, hps, rfl⟩ := List.mem_map.1 hr
          obtain ⟨⟨_, hfs⟩, hc'⟩ := h₂ ps hps
          exact ⟨⟨_, patsFit_append hfs hrest⟩, by rw [hasConst_append, hc', hc.2]; rfl⟩
        · exact ih₁ r hr
      · rw [List.map_append, ← ih₂]
        have hex : expand (((p :: rest) :: P).map (readRow D (τ :: τs))) =
            (read D false τ p).alts.map (· :: readRow D τs rest) ++
              expand (P.map (readRow D (τ :: τs))) := by
          simp [expand, readRow, readAll]
        rw [hex, leaves, List.filterMap_append]
        congr 1
        rw [List.filterMap_map, List.map_map]
        have hl : ∀ ps ∈ L, (readRow D (us ++ τs) ∘ (· ++ rest)) ps = readRow D us ps ++ readRow D τs rest :=
          fun ps hps => readAll_append (by obtain ⟨⟨_, hfs⟩, -⟩ := h₂ ps hps; exact hfs.types_length)
        rw [List.map_congr_left hl]
        have : ∀ A : List Pat, A.filterMap ((fun
            | p :: rest => (h p).map (· ++ rest)
            | [] => none) ∘ (· :: readRow D τs rest)) =
            (A.filterMap h).map (· ++ readRow D τs rest) := by
          intro A
          rw [List.map_filterMap]
          rfl
        rw [this, h₃, List.map_map]
        rfl

/-! ## Each rule follows its step -/

theorem follows_bool (b : Bool) : ∀ {p : Pattern} {σs : List Ty}, PatFits D p .bool σs →
    p.hasConst = false → Follows D (boolRow b) (specHead (.bool b) 0) [] p (read D false .bool p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild (us := []) fun _ => rfl
  | _, _, .const .., h => nomatch h
  | _, _, .bool (b := c), _ => by
    by_cases h : c = b
    · subst h
      exact .one (ps := []) (fun _ => by simp [boolRow]) ⟨⟨_, .nil⟩, rfl⟩ (by simp [read, Pat.alts, specHead, readRow, readAll])
    · exact .drops (fun _ => by simp [boolRow, h]) (by simp [read, Pat.alts, specHead, h])
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_bool b hp h.1) (follows_bool b hq h.2)

theorem follows_unit : ∀ {p : Pattern} {σs : List Ty}, PatFits D p .unit σs →
    p.hasConst = false → Follows D unitRow (specHead .unit 0) [] p (read D false .unit p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild (us := []) fun _ => rfl
  | _, _, .const .., h => nomatch h
  | _, _, .unit, _ => .one (ps := []) (fun _ => rfl) ⟨⟨_, .nil⟩, rfl⟩
      (by simp [read, Pat.alts, specHead, readRow, readAll])
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_unit hp h.1) (follows_unit hq h.2)

theorem follows_tuple {us : List Ty} : ∀ {p : Pattern} {σs : List Ty}, PatFits D p (.tuple us) σs →
    p.hasConst = false → Follows D (tupleRow us.length) (specHead (.tuple us.length) us.length) us p (read D false (.tuple us) p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild fun _ => rfl
  | _, _, .const .., h => nomatch h
  | _, _, .tuple (ps := ps) hps, h => by
    have hl := hps.types_length
    exact .one (ps := ps) (fun _ => by simp [tupleRow, hl]) ⟨⟨_, hps⟩, h⟩
      (by simp [read, Pat.alts, specHead, hl, fieldsOf, readRow])
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_tuple hp h.1) (follows_tuple hq h.2)

theorem follows_variant {T : Name} {args : List Ty} {t : VariantDecl} (ht : D.variant? T = some t)
    {C : Name} {us : List Ty} (hC : (t.ctorsAt args).lookup C = some us) :
    ∀ {p : Pattern} {σs : List Ty}, PatFits D p (.variant T args) σs → p.hasConst = false →
      Follows D (variantRow C us.length) (specHead (.variant T C) us.length) us p (read D false (.variant T args) p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild fun _ => rfl
  | _, _, .const .., h => nomatch h
  | _, _, .variant (C := C') (ps := ps) ht' hl' hC' hps, h => by
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    have hl := hps.types_length
    by_cases he : C' = C
    · subst he
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      exact .one (ps := ps) (fun _ => by simp [variantRow, hl]) ⟨⟨_, hps⟩, h⟩
        (by simp [read, Pat.alts, specHead, (HasCtor.variant ht' hl' hC').fieldsOf, readRow])
    · exact .drops (fun _ => by simp [variantRow, he]) (by simp [read, Pat.alts, specHead, he])
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_variant ht hC hp h.1) (follows_variant ht hC hq h.2)

theorem follows_default {τ : Ty} : ∀ {p : Pattern} {σs : List Ty}, PatFits D p τ σs →
    p.hasConst = false → Follows D defaultRow onlyWild [] p (read D false τ p)
  | _, _, .wild, _ | _, _, .bind, _ => .one (ps := []) (fun _ => rfl) ⟨⟨_, .nil⟩, rfl⟩ rfl
  | _, _, .const .., h => nomatch h
  | _, _, .bool, _ | _, _, .int _, _ | _, _, .str, _ | _, _, .unit, _ | _, _, .tuple _, _
  | _, _, .variant .., _ => .drops (fun _ => rfl) rfl
  | _, _, .record hr _ _ _, _ => .drops (fun _ => rfl) (by simp [read, hr, Pat.alts, onlyWild])
  | _, _, .list (r := r) _, _ => .drops (fun _ => rfl) (by cases r <;> rfl)
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_default hp h.1) (follows_default hq h.2)

/-! ### Records -/

theorem lookup_readFields (types : List (Name × Ty)) (f : Name) : ∀ fps : List (Name × Pattern),
    (readFields D m types fps).lookup f =
      (fps.lookup f).map (read D m ((types.lookup f).getD .unit))
  | [] => rfl
  | (g, p) :: fps => by
    simp only [readFields, List.lookup_cons]
    split
    · rename_i h; obtain rfl := eq_of_beq h; rfl
    · exact lookup_readFields types f fps

theorem fieldPats_lookup {declared : List (Name × Ty)} {f : Name} {p : Pattern} :
    ∀ {fps : List (Name × Pattern)} {σs : List Ty}, FieldPatsFit D declared fps σs →
      fieldPatternsHaveConst fps = false → fps.lookup f = some p →
      p.hasConst = false ∧ ∃ σ σs', declared.lookup f = some σ ∧ PatFits D p σ σs'
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hl hp hs, hc, h => by
    simp only [fieldPatternsHaveConst, Bool.or_eq_false_iff] at hc
    simp only [List.lookup_cons] at h
    split at h
    · rename_i he
      obtain rfl := eq_of_beq he
      cases h
      exact ⟨hc.1, _, _, hl, hp⟩
    · exact fieldPats_lookup hs hc.2 h

/-- The columns of a record pattern fit the fields' types, and read as the algorithm's. -/
theorem fieldColumns_row {declared : List (Name × Ty)} {fps : List (Name × Pattern)} {σs : List Ty}
    (h : FieldPatsFit D declared fps σs) (hc : fieldPatternsHaveConst fps = false) :
    ∀ types : List (Name × Ty), (∀ fσ ∈ types, declared.lookup fσ.1 = some fσ.2) →
      Good.Row D (types.map Prod.snd) (fieldColumns (types.map Prod.fst) fps) ∧
        readRow D (types.map Prod.snd) (fieldColumns (types.map Prod.fst) fps) =
          (types.map Prod.fst).map fun f => ((readFields D false declared fps).lookup f).getD .wild
  | [], _ => ⟨⟨⟨_, .nil⟩, rfl⟩, rfl⟩
  | (f, σ) :: types, ht => by
    obtain ⟨⟨⟨_, ih₁⟩, ih₂⟩, ih₃⟩ := fieldColumns_row h hc types fun g hg => ht g (List.mem_cons_of_mem _ hg)
    have hf := ht (f, σ) List.mem_cons_self
    simp only [List.map_cons, fieldColumns, readRow, readAll] at ih₁ ih₂ ih₃ ⊢
    cases hl : fps.lookup f with
    | none =>
      refine ⟨⟨⟨_, .cons .wild ih₁⟩, by simpa [patternsHaveConst, Pattern.hasConst] using ih₂⟩, ?_⟩
      simp only [Option.getD_none, read, ih₃, lookup_readFields, hl, Option.map_none]
    | some p =>
      obtain ⟨hcp, σ', _, hσ, hp⟩ := fieldPats_lookup h hc hl
      obtain rfl := Option.some.inj (hf.symm.trans hσ)
      refine ⟨⟨⟨_, .cons hp ih₁⟩, by simpa [patternsHaveConst, hcp] using ih₂⟩, ?_⟩
      simp only [Option.getD_some, ih₃, lookup_readFields, hl, hσ, Option.map_some]

theorem follows_record (hD : D.WellFormed) {R : Name} {args : List Ty} {r : RecordDecl}
    (hr : D.record? R = some r) (hl : args.length = r.typeParams.length) :
    ∀ {p : Pattern} {σs : List Ty}, PatFits D p (.record R args) σs → p.hasConst = false →
      Follows D (recordRow (r.fields.map Prod.fst))
        (specHead (.record R (r.fields.map Prod.fst)) ((r.fieldsAt args).map Prod.snd).length)
        ((r.fieldsAt args).map Prod.snd) p (read D false (.record R args) p)
  | _, _, .wild, _ | _, _, .bind, _ => .wild fun _ => by simp [recordRow, RecordDecl.fieldsAt]
  | _, _, .const .., h => nomatch h
  | _, _, .record (fps := fps) hr' _ hnd h, hc => by
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hin := h.names
    rw [names_fieldsAt] at hin
    have hn : ((r.fieldsAt args).map Prod.fst).Nodup := by
      rw [names_fieldsAt]; exact hD.fieldNames r (List.mem_of_find?_eq_some hr)
    obtain ⟨hg, hrd⟩ := fieldColumns_row h hc (r.fieldsAt args) fun fσ hf => lookup_of_mem_nodup hn hf
    rw [names_fieldsAt] at hg hrd
    refine .one (ps := fieldColumns (r.fields.map Prod.fst) fps)
      (fun _ => by simp only [recordRow, hnd, true_and]; rw [ite_eq_left hin]) hg ?_
    rw [hrd]
    simp only [read, hr, Pat.alts, List.filterMap_cons, specHead, ↓reduceIte, List.filterMap_nil,
      (HasCtor.record hr hl).fieldsOf]
    rw [← names_fieldsAt r args, zip_fields]
  | _, _, .or hp hq _, h => by
    simp only [Pattern.hasConst, Bool.or_eq_false_iff] at h
    rw [read_or]
    exact .or (fun _ => rfl) (follows_record hD hr hl hp h.1) (follows_record hD hr hl hq h.2)

end Stilt.Coverage
