import Stilt.Coverage.Typed
import Stilt.Exhaustive

/-!
# A pattern of a `match` as the algorithm reads it

`read D m τ p` is the pattern `p`, matched against the type `τ`, over the constructors of
patterns.algorithm: a record pattern has a column for each field declared, `_` where `..` leaves
one out, and a constant reads as `_` (patterns.unreachable-arms). With `m`, as both
implementations read, an or-pattern of every constructor over wildcards is `_` too, which keeps a
tuple of such patterns from splitting into every combination. `read_fits` proves that a pattern
of the calculus's typing gives one that the algorithm takes.

`read_of_match` proves that the pattern read matches every value that the pattern does, and
`match_of_read` that without a constant it matches no other.
-/

namespace Stilt.Coverage

/-- A pattern matches, whatever it binds. -/
abbrev Hits (p : Pattern) (v : Value) : Prop := (p.matchOn v).isSome = true

/-- Whether a pattern is the constructor `c` over wildcards. -/
def Pat.names (c : Ctor) : Pat → Bool
  | .ctor c' ps => c' == c && ps.all Pat.isWild
  | _ => false

/-- Whether alternatives have each constructor that builds values of the type over wildcards. -/
def bareAll (D : Decls) (τ : Ty) (alts : List Pat) : Bool :=
  match ctorsOf D τ with
  | some (c :: cs) => (c :: cs).all fun c => alts.any (·.names c.1)
  | _ => false

/-- An or-pattern, or, with `m`, `_` when it has `_` for an alternative or has each constructor of
the type over wildcards, so that it matches every value of the type. -/
def anyOf (D : Decls) (m : Bool) (τ : Ty) (p q : Pat) : Pat :=
  if m && ((p.alts ++ q.alts).any Pat.isWild || bareAll D τ (p.alts ++ q.alts)) then .wild else .or p q

mutual

/-- A pattern matched against a value of the type, over the algorithm's constructors. -/
def read (D : Decls) (m : Bool) (τ : Ty) : Pattern → Pat
  | .wild | .bind _ | .const _ _ => .wild
  | .int n => .ctor (.int n) []
  | .bool b => .ctor (.bool b) []
  | .str s => .ctor (.str s) []
  | .unit => .ctor .unit []
  | .tuple ps => .ctor (.tuple ps.length) (readAll D m (fieldsOf D τ (.tuple ps.length)) ps)
  | .variant T C ps => .ctor (.variant T C) (readAll D m (fieldsOf D τ (.variant T C)) ps)
  | .record R fps =>
    match D.record? R with
    | some r =>
      let names := r.fields.map Prod.fst
      let columns := readFields D m (names.zip (fieldsOf D τ (.record R names))) fps
      .ctor (.record R names) (names.map fun f => (columns.lookup f).getD .wild)
    | none => .wild
  | .or p q => anyOf D m τ (read D m τ p) (read D m τ q)
  | .list ps .exact => .ctor (.len ps.length) (readAll D m (fieldsOf D τ (.len ps.length)) ps)
  | .list ps _ => .prefix (readAll D m (fieldsOf D τ (.len ps.length)) ps)

/-- Patterns matched against values of the types position by position. -/
def readAll (D : Decls) (m : Bool) : List Ty → List Pattern → List Pat
  | τ :: τs, p :: ps => read D m τ p :: readAll D m τs ps
  | _, _ => []

/-- The field patterns of a record pattern, each against the type declared for its field. -/
def readFields (D : Decls) (m : Bool) (types : List (Name × Ty)) : List (Name × Pattern) → List (Name × Pat)
  | [] => []
  | (f, p) :: fps => (f, read D m ((types.lookup f).getD .unit) p) :: readFields D m types fps

end

variable {D : Decls} {m : Bool}

/-! ## The patterns read fit -/

theorem anyOf_cases (D : Decls) (m : Bool) (τ : Ty) (p q : Pat) : anyOf D m τ p q = .wild ∨ anyOf D m τ p q = .or p q := by
  simp only [anyOf]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem fits_of_fields {us : List Ty} {ps : List Pat} (h : FitsAll D ps us) {τ : Ty} {c : Ctor}
    (hc : HasCtor D τ c us) : (Pat.ctor c ps).Fits D τ := .ctor hc h

theorem zip_fields {β : Type} (fs : List (Name × β)) :
    (fs.map Prod.fst).zip (fs.map Prod.snd) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- Columns for the fields declared fit their types. -/
theorem columns_fit {columns : List (Name × Pat)} : ∀ {types : List (Name × Ty)},
    (∀ g ρ, (g, ρ) ∈ types → ((columns.lookup g).getD .wild).Fits D ρ) →
    FitsAll D ((types.map Prod.fst).map fun f => (columns.lookup f).getD .wild)
      (types.map Prod.snd)
  | [], _ => .nil
  | (f, σ) :: _, h => .cons (h f σ List.mem_cons_self)
      (columns_fit fun g ρ hg => h g ρ (List.mem_cons_of_mem _ hg))

/-- A record pattern names fields of its record. -/
theorem _root_.Stilt.FieldPatsFit.names : ∀ {declared : List (Name × Ty)} {fps : List (Name × Pattern)}
    {σs : List Ty}, FieldPatsFit D declared fps σs → ∀ f ∈ fps.map Prod.fst, f ∈ declared.map Prod.fst
  | _, _, _, .nil, _, h => nomatch h
  | _, _, _, .cons hl _ hs, _, h => (List.mem_cons.1 h).elim
      (fun h => h ▸ List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hl)) (hs.names _)

/-- The values of a record's fields have the types declared for them. -/
theorem typed_fields {V : Value → Ty → Prop} : ∀ {declared : List (Name × Ty)}
    {fields : List (Name × Value)}, All V (fields.map Prod.snd) (declared.map Prod.snd) →
    declared.map Prod.fst = fields.map Prod.fst → ∀ {f σ v}, declared.lookup f = some σ →
      fields.lookup f = some v → V v σ
  | [], _, _, _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _, _, _, _, _ => nomatch h
  | (g, ρ) :: declared, (g', w) :: fields, h, hn, f, σ, v, hf, hv => by
    simp only [List.map_cons, List.cons.injEq] at h hn
    obtain ⟨rfl, hn⟩ := hn
    cases h with
    | cons hw h =>
      simp only [List.lookup_cons] at hf hv
      split at hf <;> simp_all only [Option.some.injEq]
      exact typed_fields h hn hf hv

theorem names_fieldsAt (r : RecordDecl) (args : List Ty) :
    (r.fieldsAt args).map Prod.fst = r.fields.map Prod.fst := by
  simp [RecordDecl.fieldsAt, Function.comp_def]

mutual

/-- A pattern that fits a type is read as one that the algorithm takes at that type. -/
theorem read_fits (hD : D.WellFormed) : ∀ {p : Pattern} {τ : Ty} {σs : List Ty},
    PatFits D p τ σs → (read D m τ p).Fits D τ
  | _, _, _, .wild | _, _, _, .bind | _, _, _, .const .. => .wild
  | _, _, _, .int h => .ctor (.int h) .nil
  | _, _, _, .bool => .ctor .bool .nil
  | _, _, _, .str => .ctor .str .nil
  | _, _, _, .unit => .ctor .unit .nil
  | _, _, _, .tuple (ps := ps) (τs := τs) h => by
    have hl : ps.length = τs.length := h.types_length
    simp only [read, hl, fieldsOf]
    exact .ctor .tuple (readAll_fits hD h)
  | _, _, _, .variant ht hl hC h => by
    have hc := HasCtor.variant ht hl hC
    simp only [read, hc.fieldsOf]
    exact .ctor hc (readAll_fits hD h)
  | _, _, _, .record (args := args) hr hl _ h => by
    rename_i R r fps _
    have hc := HasCtor.record hr hl
    simp only [read, hr, hc.fieldsOf]
    refine .ctor hc ?_
    rw [← names_fieldsAt r args, zip_fields]
    refine columns_fit fun f σ hf => ?_
    have hn : ((r.fieldsAt args).map Prod.fst).Nodup := by
      rw [names_fieldsAt]; exact hD.fieldNames r (List.mem_of_find?_eq_some hr)
    have hlook := lookup_of_mem_nodup hn hf
    cases hc : (readFields D m (r.fieldsAt args) fps).lookup f with
    | none => exact .wild
    | some q => exact readFields_fits hD h f σ q hlook hc
  | _, τ, _, .or (p := p) (q := q) hp hq _ => by
    simp only [read]
    rcases anyOf_cases D m τ (read D m τ p) (read D m τ q) with h | h <;> rw [h]
    · exact .wild
    · exact .or (read_fits hD hp) (read_fits hD hq)
  | _, _, _, .list (ps := ps) (r := r) (τ := τ) h => by
    cases r <;> simp only [read, fieldsOf]
    · exact .ctor .list (readAll_fits hD h)
    all_goals
      have := readAll_fits hD h
      have hl := this.length
      rw [List.length_replicate] at hl
      refine .prefix ?_
      rw [hl]; exact this

theorem readAll_fits (hD : D.WellFormed) : ∀ {ps : List Pattern} {τs σs : List Ty},
    PatsFit D ps τs σs → FitsAll D (readAll D m τs ps) τs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hs => .cons (read_fits hD h) (readAll_fits hD hs)

theorem readFields_fits (hD : D.WellFormed) : ∀ {declared : List (Name × Ty)}
    {fps : List (Name × Pattern)} {σs : List Ty}, FieldPatsFit D declared fps σs →
    ∀ f σ q, declared.lookup f = some σ → (readFields D m declared fps).lookup f = some q → q.Fits D σ
  | _, _, _, .nil, _, _, _, _, h => nomatch h
  | _, _, _, .cons (f := g) hl h hs, f, σ, q, hf, hq => by
    simp only [readFields, List.lookup_cons] at hq
    split at hq
    · rename_i he
      obtain rfl := eq_of_beq he
      obtain rfl := Option.some.inj (hl.symm.trans hf)
      cases hq
      simpa [hl] using read_fits hD h
    · exact readFields_fits hD hs f σ q hf hq

end

/-! ## They match the same values -/

variable {V : Value → Ty → Prop}

theorem Pat.names_matches {c : Ctor} {p : Pat} (h : p.names c = true) {v : Value} {ws : List Value}
    {τ : Ty} {us : List Ty} (hp : p.Fits D τ) (hc : HasCtor D τ c us) (hl : ws.length = us.length)
    (ho : c.opens v = some ws) : p.matches v = true := by
  cases p <;> simp only [Pat.names, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hw⟩ := h
  cases hp with
  | ctor hc' hps =>
    obtain rfl := hc.types hc'
    simp only [Pat.matches, ho]
    exact matchesAll_allWild hw (hps.length.trans hl.symm)

/-- An or-pattern read as `_` matches every value of its type. -/
theorem anyOf_matches (R : Reads D V) (hD : Decls.CtorsOnce D) {τ : Ty} {p q : Pat}
    (hp : p.Fits D τ) (hq : q.Fits D τ) {v : Value} (hv : V v τ) :
    (anyOf D m τ p q).matches v = (p.matches v || q.matches v) := by
  simp only [anyOf]
  split
  · rename_i h
    have alt : ∀ a ∈ p.alts ++ q.alts, a.matches v = true → (p.matches v || q.matches v) = true := by
      intro a ha hm
      rcases List.mem_append.1 ha with ha | ha
      · simp [(Pat.alts_matches v p).2 ⟨a, ha, hm⟩]
      · simp [(Pat.alts_matches v q).2 ⟨a, ha, hm⟩]
    symm
    rw [Pat.matches]
    rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2 with h | h
    · obtain ⟨a, ha, hw⟩ := List.any_eq_true.1 h
      exact alt a ha (by rw [Pat.eq_wild hw]; rfl)
    · simp only [bareAll] at h
      split at h
      · rename_i c cs hC
        obtain ⟨c', hc', ws, ho⟩ := R.shaped hv hC
        obtain ⟨a, ha, hn⟩ := List.any_eq_true.1 (List.all_eq_true.1 h c' hc')
        have hct := (ctorsOf_has hD hC hc').1
        refine alt a ha (Pat.names_matches hn (D := D) (τ := τ) ?_ hct (R.opened hv hct ho).length ho)
        rcases List.mem_append.1 ha with ha | ha
        · exact (hp.alts a ha).1
        · exact (hq.alts a ha).1
      · exact nomatch h
  · rfl

/-- The columns of a record's fields match when the field patterns given do. -/
theorem columns_match {columns : List (Name × Pat)} : ∀ {fields : List (Name × Value)},
    matchesAll ((fields.map Prod.fst).map fun f => (columns.lookup f).getD .wild) (fields.map Prod.snd)
      = fields.all fun fv => ((columns.lookup fv.1).getD .wild).matches fv.2
  | [] => rfl
  | (f, v) :: fields => by
    simp only [List.map_cons, matchesAll, List.all_cons, columns_match (fields := fields)]

/-- A list pattern matches a list with enough elements, no more for an exact one, whose first
elements its own match. -/
theorem matchOnList_iff : ∀ (ps : List Pattern) (r : ListRest) (vs : List Value),
    (matchOnList ps r vs).isSome = true ↔
      ps.length ≤ vs.length ∧ (r = .exact → vs.length = ps.length) ∧ RowMatches ps (vs.take ps.length) :=
  fun ps r vs => ⟨go ps r vs, fun h => matchOnList_isSome ps r vs h.2.2 h.1 h.2.1⟩
where
  go : ∀ (ps : List Pattern) (r : ListRest) (vs : List Value), (matchOnList ps r vs).isSome = true →
      ps.length ≤ vs.length ∧ (r = .exact → vs.length = ps.length) ∧ RowMatches ps (vs.take ps.length)
    | [], .exact, [], _ | [], .any, _, _ | [], .bind _, _, _ => by simp [rowMatches_nil]
    | [], .exact, _ :: _, h | _ :: _, _, [], h => by simp [matchOnList] at h
    | p :: ps, r, v :: vs, h => by
      simp only [matchOnList] at h
      split at h
      · rename_i us us' hus hus'
        obtain ⟨h₁, h₂, h₃⟩ := go ps r vs (by simp [hus'])
        refine ⟨by simpa using h₁, fun he => by simp [h₂ he], ?_⟩
        rw [List.length_cons, List.take_succ_cons, rowMatches_cons]
        exact ⟨by simp [hus], h₃⟩
      · exact nomatch h

theorem rowMatches_length : ∀ {ps : List Pattern} {vs : List Value}, RowMatches ps vs → ps.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [rowMatches_length (rowMatches_cons.1 h).2]
  | [], _ :: _, h | _ :: _, [], h => by simp [RowMatches, matchOnAll] at h

/-- What a pattern matches against what the pattern read does: every value that the pattern
matches, and, without a constant, no other. -/
def Same (hasConst : Bool) (hits : Prop) (read : Bool) : Prop :=
  (hits → read = true) ∧ (hasConst = false → read = true → hits)

theorem Same.and {c c' : Bool} {h h' : Prop} {r r' : Bool} (a : Same c h r) (b : Same c' h' r') :
    Same (c || c') (h ∧ h') (r && r') := by
  constructor
  · rintro ⟨h₁, h₂⟩; simp [a.1 h₁, b.1 h₂]
  · intro hc hr
    simp only [Bool.or_eq_false_iff, Bool.and_eq_true] at hc hr
    exact ⟨a.2 hc.1 hr.1, b.2 hc.2 hr.2⟩

theorem Same.or {c c' : Bool} {h h' : Prop} {r r' : Bool} (a : Same c h r) (b : Same c' h' r') :
    Same (c || c') (h ∨ h') (r || r') := by
  constructor
  · rintro (h | h)
    · simp [a.1 h]
    · simp [b.1 h]
  · intro hc hr
    simp only [Bool.or_eq_false_iff, Bool.or_eq_true] at hc hr
    exact hr.imp (a.2 hc.1) (b.2 hc.2)

theorem Same.congr {c : Bool} {h h' : Prop} {r r' : Bool} (a : Same c h r) (hh : h ↔ h') (hr : r = r') :
    Same c h' r' := by subst hr; exact ⟨fun x => a.1 (hh.2 x), fun hc x => hh.1 (a.2 hc x)⟩

theorem matchOnFields_iff {fields : List (Name × Value)} : ∀ {fps : List (Name × Pattern)},
    (matchOnFields fps fields).isSome = true ↔
      ∀ fp ∈ fps, ∃ v, fields.lookup fp.1 = some v ∧ (fp.2.matchOn v).isSome = true
  | [] => by simp [matchOnFields]
  | (f, p) :: fps => by
    simp only [List.forall_mem_cons, ← matchOnFields_iff (fps := fps), matchOnFields]
    cases fields.lookup f with
    | none => simp
    | some v =>
      cases hp : p.matchOn v <;> cases matchOnFields fps fields <;> simp [hp]

theorem Same.never {α : Type} {c : Bool} : Same c ((none : Option α).isSome = true) false :=
  ⟨fun h => (Bool.false_ne_true h).elim, fun _ h => (Bool.false_ne_true h).elim⟩

/-- A record's columns match its fields when each field pattern given does. -/
theorem columns_iff {columns : List (Name × Pat)} (hc : (columns.map Prod.fst).Nodup)
    {fields : List (Name × Value)} (hf : (fields.map Prod.fst).Nodup)
    (hsub : ∀ f ∈ columns.map Prod.fst, f ∈ fields.map Prod.fst) :
    matchesAll ((fields.map Prod.fst).map fun f => (columns.lookup f).getD .wild) (fields.map Prod.snd)
      = columns.all fun fq => ((fields.lookup fq.1).map fq.2.matches).getD true := by
  rw [columns_match, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h fq hfq
    obtain ⟨v, hv⟩ := lookup_of_mem_map (hsub fq.1 (List.mem_map_of_mem hfq))
    have := h (fq.1, v) (mem_of_lookup hv)
    rw [lookup_of_mem_nodup hc hfq] at this
    simpa [hv] using this
  · intro h fv hfv
    cases hl : columns.lookup fv.1 with
    | none => rfl
    | some q =>
      have := h (fv.1, q) (mem_of_lookup hl)
      simpa [lookup_of_mem_nodup hf hfv] using this

theorem readFields_names (types : List (Name × Ty)) : ∀ fps : List (Name × Pattern),
    (readFields D m types fps).map Prod.fst = fps.map Prod.fst
  | [] => rfl
  | (_, _) :: fps => by simp [readFields, readFields_names types fps]

mutual

/-- **A pattern and what the algorithm reads for it match the same values of the type**, a
constant in it aside. -/
theorem read_same (R : Reads D V) (hD : D.WellFormed) : ∀ {p : Pattern} {τ : Ty} {σs : List Ty},
    PatFits D p τ σs → ∀ {v : Value}, V v τ →
      Same p.hasConst ((p.matchOn v).isSome = true) ((read D m τ p).matches v)
  | _, _, _, .wild, _, _ | _, _, _, .bind, _, _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | _, _, _, .const .., _, _ => ⟨fun _ => rfl, fun h => nomatch h⟩
  | _, _, _, .int _, v, _ | _, _, _, .bool, v, _ | _, _, _, .str, v, _ => by
    cases v <;> simp only [read, Pat.matches, Ctor.opens, Pattern.matchOn] <;> (try split) <;>
      simp_all [Same, matchesAll]
  | _, _, _, .unit, v, _ => by
    cases v <;> simp [read, Pat.matches, Ctor.opens, Pattern.matchOn, Same, matchesAll]
  | _, _, _, .tuple (ps := ps) (τs := τs) h, v, hv => by
    have hl : ps.length = τs.length := h.types_length
    cases v <;> simp only [read, Pat.matches, Ctor.opens, Pattern.matchOn] <;>
      try exact .never
    rename_i R' fields
    split
    · rename_i ws ho
      have hws := R.opened (c := .tuple τs.length) hv .tuple (by simpa [Ctor.opens, ← hl] using ho)
      split at ho <;> cases ho
      simp only [fieldsOf]
      exact readAll_same R hD h hws
    · rename_i ho
      refine ⟨fun hm => ?_, fun _ h => nomatch h⟩
      have := rowMatches_length hm
      simp only [List.length_map] at this
      simp [this] at ho
  | _, _, _, .variant (C := C) ht hl hC h, v, hv => by
    have hc := HasCtor.variant ht hl hC
    cases v <;> simp only [read, Pat.matches, Ctor.opens, Pattern.matchOn] <;>
      try exact .never
    rename_i T' C' vs
    by_cases he : C = C'
    · subst he
      simp only [↓reduceIte, hc.fieldsOf]
      exact readAll_same R hD h (R.opened hv hc (by simp [Ctor.opens]))
    · simp only [he, ↓reduceIte]
      exact .never
  | _, _, _, .record (R := R') (args := args) (r := r) (fps := fps) hr hl hnd h, v, hv => by
    have hc := HasCtor.record hr hl
    have hC : ctorsOf D (.record R' args) = some (live D [(.record R' (r.fields.map Prod.fst),
      (r.fieldsAt args).map Prod.snd)]) := by simp only [ctorsOf, hr, hl, ↓reduceIte]
    obtain ⟨c, hcs, ws, ho⟩ := R.shaped hv hC
    obtain rfl := List.mem_singleton.1 (mem_live.1 hcs).1
    have hws := R.opened hv hc ho
    cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho
    rename_i R'' fields
    split at ho <;> cases ho
    rename_i hn
    simp only [read, hr, hc.fieldsOf, Pat.matches, Ctor.opens, hn, ↓reduceIte, Pattern.matchOn]
    rw [← names_fieldsAt r args, zip_fields, names_fieldsAt, ← hn]
    have hfn : (fields.map Prod.fst).Nodup := by
      rw [hn]; exact hD.fieldNames r (List.mem_of_find?_eq_some hr)
    have hdecl := h.names
    rw [names_fieldsAt, ← hn] at hdecl
    rw [columns_iff (by rw [readFields_names]; exact hnd) hfn (by rw [readFields_names]; exact hdecl)]
    refine readFields_same R hD h (fun f σ v hf hv' => ?_) fun f hf => lookup_of_mem_map (hdecl f hf)
    exact typed_fields hws (by rw [names_fieldsAt, hn]) hf hv'
  | _, τ, _, .or (p := p) (q := q) hp hq _, v, hv => by
    simp only [read, anyOf_matches R hD.ctorNames (read_fits hD hp) (read_fits hD hq) hv]
    exact ((read_same R hD hp hv).or (read_same R hD hq hv)).congr Pattern.or_isSome.symm rfl
  | _, _, _, .list (ps := ps) (r := r) (τ := τ) h, v, hv => by
    obtain ⟨vs, rfl, hvs⟩ := R.list hv
    have hall : ps.length ≤ vs.length → All V (vs.take ps.length) (List.replicate ps.length τ) :=
      fun hl => all_replicate.2 ⟨by simp; omega, fun w hw => hvs w (List.mem_of_mem_take hw)⟩
    have hlen := (readAll_fits (m := m) hD h).length
    rw [List.length_replicate] at hlen
    have hit := matchOnList_iff ps r vs
    cases r with
    | exact =>
      simp only [read, fieldsOf, Pat.matches, Ctor.opens, Pattern.matchOn]
      by_cases hn : vs.length = ps.length
      · have := readAll_same R hD h (hall (by omega))
        rw [← hn, List.take_length, hn] at this
        simp only [hn, ↓reduceIte]
        refine this.congr ?_ rfl
        rw [hit, ← hn, List.take_length]
        simp
      · simp only [hn, ↓reduceIte]
        exact ⟨fun h => absurd ((hit.1 h).2.1 rfl) hn, fun _ h => nomatch h⟩
    | any | bind =>
      simp only [read, fieldsOf, Pat.matches, Pattern.matchOn, hlen]
      by_cases hn : ps.length ≤ vs.length
      · exact (readAll_same R hD h (hall hn)).congr (by rw [hit]; simp [hn]) rfl
      · refine ⟨fun h => absurd (hit.1 h).1 hn, fun _ h => ?_⟩
        have := matchesAll_length h
        rw [hlen, List.length_take] at this
        omega

theorem readAll_same (R : Reads D V) (hD : D.WellFormed) : ∀ {ps : List Pattern} {τs σs : List Ty},
    PatsFit D ps τs σs → ∀ {vs : List Value}, All V vs τs →
      Same (patternsHaveConst ps) (RowMatches ps vs) (matchesAll (readAll D m τs ps) vs)
  | _, _, _, .nil, _, .nil => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | _, _, _, .cons h hs, _, .cons hv hvs => by
    simp only [readAll, matchesAll, patternsHaveConst]
    exact ((read_same R hD h hv).and (readAll_same R hD hs hvs)).congr rowMatches_cons.symm rfl

theorem readFields_same (R : Reads D V) (hD : D.WellFormed) : ∀ {declared : List (Name × Ty)}
    {fps : List (Name × Pattern)} {σs : List Ty}, FieldPatsFit D declared fps σs →
    ∀ {fields : List (Name × Value)},
      (∀ f σ v, declared.lookup f = some σ → fields.lookup f = some v → V v σ) →
      (∀ f ∈ fps.map Prod.fst, ∃ v, fields.lookup f = some v) →
      Same (fieldPatternsHaveConst fps) ((matchOnFields fps fields).isSome = true)
        ((readFields D m declared fps).all fun fq => ((fields.lookup fq.1).map fq.2.matches).getD true)
  | _, _, _, .nil, _, _, _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | _, _, _, .cons (f := f) (p := p) (fps := fps) hl h hs, fields, ht, hin => by
    obtain ⟨v, hv⟩ := hin f List.mem_cons_self
    have h₁ := read_same R hD h (ht f _ v hl hv)
    have h₂ := readFields_same R hD hs ht fun g hg => hin g (List.mem_cons_of_mem _ hg)
    simp only [readFields, hl, Option.getD_some, List.all_cons, hv, Option.map_some, fieldPatternsHaveConst]
    refine (h₁.and h₂).congr ?_ rfl
    simp only [matchOnFields, hv]
    cases p.matchOn v <;> cases matchOnFields fps fields <;> simp

end

end Stilt.Coverage
