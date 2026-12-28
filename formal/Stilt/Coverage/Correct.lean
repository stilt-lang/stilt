import Stilt.Coverage.Fits

/-!
# The algorithm is right

`useful_says` proves both answers right, for any reading of types by values (`Reads`):

* when it answers `no`, every vector of values of the types that the pattern matches is matched by
  a row, so the arms before it leave nothing;
* when it answers `yes w`, every vector of values of the types that the witness `w` matches is one
  that the pattern matches and that no row does.

It asks nothing of the fuel: an answer of `out` says nothing, and `Stilt.Coverage.Ends` proves
that it isn't given. `Stilt.Coverage.Witness` proves that a witness matches some value.
-/

namespace Stilt.Coverage

variable {D : Decls} {V : Value → Ty → Prop}

/-- Each vector of values of the types that the pattern matches is matched by a row. -/
def Nothing (V : Value → Ty → Prop) (τs : List Ty) (rows : List (List Pat)) (q : List Pat) : Prop :=
  ∀ vs, All V vs τs → matchesAll q vs = true → ∃ r ∈ rows, matchesAll r vs = true

/-- Each vector of values of the types that `w` matches is matched by the pattern and by no
row. -/
def Missed (V : Value → Ty → Prop) (τs : List Ty) (rows : List (List Pat)) (q w : List Pat) : Prop :=
  ∀ vs, All V vs τs → matchesAll w vs = true →
    matchesAll q vs = true ∧ ∀ r ∈ rows, matchesAll r vs = false

/-- What an answer claims. -/
def Says (V : Value → Ty → Prop) (τs : List Ty) (rows : List (List Pat)) (q : List Pat) : Answer → Prop
  | .out => True
  | .no => Nothing V τs rows q
  | .yes w => Missed V τs rows q w ∧ w.length = τs.length

theorem firstYes_no {α : Type} {f : α → Answer} : ∀ {l : List α}, firstYes f l = .no →
    ∀ a ∈ l, f a = .no
  | b :: l, h, a, ha => by
    simp only [firstYes] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact firstYes_no h a ha
    · rename_i hb; exact absurd h (by simpa using hb)

theorem firstYes_yes {α : Type} {f : α → Answer} {w : List Pat} : ∀ {l : List α},
    firstYes f l = .yes w → ∃ a ∈ l, f a = .yes w
  | b :: l, h => by
    simp only [firstYes] at h
    split at h
    · obtain ⟨a, ha, hw⟩ := firstYes_yes h
      exact ⟨a, List.mem_cons_of_mem _ ha, hw⟩
    · exact ⟨b, List.mem_cons_self, h⟩

/-! ## The reach of a column of lists -/

theorem longest_pattern (rows : List (List Pat)) (q : Pat) : q.reach ≤ longest rows q := by
  unfold longest
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rows ih =>
    simp only [List.foldr_cons]
    split
    · exact Nat.le_trans ih (Nat.le_max_right _ _)
    · exact ih

theorem longest_row {q p : Pat} {rest : List Pat} : ∀ {rows : List (List Pat)},
    p :: rest ∈ rows → p.reach ≤ longest rows q
  | r :: rows, h => by
    simp only [longest, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · have := longest_row (q := q) h
      split
      · exact Nat.le_trans this (Nat.le_max_right _ _)
      · exact this

theorem mem_listCases {n : Nat} {c : Ctor} : c ∈ listCases n ↔ (∃ k < n, c = .len k) ∨ c = .atLeast n := by
  simp only [listCases, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr h
  · rintro (⟨k, hk, rfl⟩ | h)
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr h

/-! ## One constructor -/

/-- The answer of `useful` on the values that the constructor `c` builds. -/
def split (D : Decls) (n : Nat) (τ : Ty) (τs : List Ty) (rows : List (List Pat)) (p : Pat)
    (rest : List Pat) (c : Ctor) : Answer :=
  match specHead c (fieldsOf D τ c).length p with
  | some ps => (useful D n (fieldsOf D τ c ++ τs) (spec c (fieldsOf D τ c).length rows)
      (ps ++ rest)).rebuild c (fieldsOf D τ c).length
  | none => .no

/-- Every value that `c` built of the type splits the patterns of the column. -/
def SplitsColumn (V : Value → Ty → Prop) (τ : Ty) (c : Ctor) (us : List Ty) (rows : List (List Pat))
    (p : Pat) : Prop :=
  ∀ v ws, V v τ → c.opens v = some ws → All V ws us ∧
    (∀ p' rest', p' :: rest' ∈ rows → Splits c ws v p') ∧ Splits c ws v p

theorem split_says {n : Nat} {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {p : Pat}
    {rest : List Pat} {c : Ctor} {us : List Ty} (hc : Splitter D τ c us)
    (ih : ∀ {τs rows q}, RowsFit D rows τs → FitsAll D q τs → Says V τs rows q (useful D n τs rows q))
    (hr : RowsFit D rows (τ :: τs)) (hp : p.Fits D τ) (hrest : FitsAll D rest τs)
    (hs : SplitsColumn V τ c us rows p) :
    match split D n τ τs rows p rest c with
    | .out => True
    | .no => ∀ v ws vs, V v τ → c.opens v = some ws → All V vs τs →
        matchesAll (p :: rest) (v :: vs) = true → ∃ r ∈ rows, matchesAll r (v :: vs) = true
    | .yes w => Missed V (τ :: τs) rows (p :: rest) w ∧ w.length = τs.length + 1 := by
  rw [split, hc.fieldsOf]
  cases hsp : specHead c us.length p with
  | none =>
    intro v ws vs hv ho hvs hm
    obtain ⟨hws, -, hsv⟩ := hs v ws hv ho
    simp only [matchesAll, Bool.and_eq_true] at hm
    obtain ⟨ps, hps, -⟩ := hsv.1 hm.1
    rw [hws.length, hsp] at hps
    exact nomatch hps
  | some ps =>
    have hps := hc.head_fits hp hsp
    have h := ih (hc.rows_fit hr) (hps.append hrest)
    simp only
    generalize useful D n (us ++ τs) (spec c us.length rows) (ps ++ rest) = a at h
    cases a with
    | out => trivial
    | no =>
      intro v ws vs hv ho hvs hm
      obtain ⟨hws, hsr, hsv⟩ := hs v ws hv ho
      simp only [matchesAll, Bool.and_eq_true] at hm
      obtain ⟨ps', hps', hpm⟩ := hsv.1 hm.1
      rw [hws.length, hsp] at hps'
      cases hps'
      refine (spec_matches hc hr hws.length hsr vs).2 (h (ws ++ vs) (hws.append hvs) ?_)
      rw [matchesAll_append _ _ (matchesAll_length hpm), hpm, hm.2]; rfl
    | yes w =>
      obtain ⟨hw, hl⟩ := h
      rw [List.length_append] at hl
      refine ⟨?_, by simp [hl]⟩
      intro xs hxs hm
      cases hxs with
      | @cons v _ vs _ hv hvs =>
        simp only [matchesAll, Pat.matches, Bool.and_eq_true] at hm
        obtain ⟨hm, hmr⟩ := hm
        split at hm
        · rename_i ws ho
          obtain ⟨hws, hsr, hsv⟩ := hs v ws hv ho
          have := hw (ws ++ vs) (hws.append hvs) (by
            conv => lhs; rw [← List.take_append_drop us.length w]
            rw [matchesAll_append _ _ (matchesAll_length hm), hm, hmr]; rfl)
          rw [matchesAll_append _ _ (hps.length.trans hws.length.symm), Bool.and_eq_true] at this
          refine ⟨?_, fun r hr' => ?_⟩
          · simp only [matchesAll, Bool.and_eq_true]
            exact ⟨hsv.2 ⟨ps, by rw [hws.length]; exact hsp, this.1.1⟩, this.1.2⟩
          · rw [Bool.eq_false_iff]
            intro hrm
            obtain ⟨r', hr'', hrm'⟩ := (spec_matches hc hr hws.length hsr vs).1 ⟨r, hr', hrm⟩
            rw [this.2 r' hr''] at hrm'
            exact nomatch hrm'
        · exact nomatch hm

/-- A constructor of the type splits the column. -/
theorem splitsColumn_ctor (R : Reads D V) {τ : Ty} {τs : List Ty} {c : Ctor} {us : List Ty}
    (hc : HasCtor D τ c us) {rows : List (List Pat)} (hr : RowsFit D rows (τ :: τs)) (hf : Flat rows)
    {p : Pat} (hp : p.Fits D τ) (hno : p.isOr = false) : SplitsColumn V τ c us rows p :=
  fun _ _ hv ho => ⟨R.opened hv hc ho, fun p' rest' h => by
    cases hr _ h with
    | cons hp' _ => exact splits_ctor R hc hv ho hp' (hf p' rest' h), splits_ctor R hc hv ho hp hno⟩

/-- So do the lists of at least as many elements as the column reaches. -/
theorem splitsColumn_long (R : Reads D V) {σ : Ty} {τs : List Ty} {n : Nat}
    {rows : List (List Pat)} (hr : RowsFit D rows (.list σ :: τs)) (hf : Flat rows) {p : Pat}
    (hp : p.Fits D (.list σ)) (hno : p.isOr = false) (hn : longest rows p ≤ n) :
    SplitsColumn V (.list σ) (.atLeast n) (List.replicate n σ) rows p := by
  intro v ws hv ho
  obtain ⟨vs, rfl, hvs⟩ := R.list hv
  refine ⟨?_, fun p' rest' h => ?_, splits_long ho hp hno (Nat.le_trans (longest_pattern rows p) hn)⟩
  · simp only [Ctor.opens] at ho
    split at ho <;> cases ho
    exact all_replicate.2 ⟨by simp; omega, fun w hw => hvs w (List.mem_of_mem_take hw)⟩
  · cases hr _ h with
    | cons hp' _ => exact splits_long ho hp' (hf p' rest' h) (Nat.le_trans (longest_row h) hn)

/-! ## Rows settled by their wildcards -/

/-- What the witness names in a column whose rows begin with some of its constructors is a value
that none of them builds. -/
theorem missing_misses {τ : Ty} (hD : Decls.CtorsOnce D) (hlist : τ.isList = false)
    {rows : List (List Pat)} {τs : List Ty} (hr : RowsFit D rows (τ :: τs)) (hf : Flat rows)
    (hcs : ¬ (ctorsOf D τ).any (fun cs => cs.all fun c => (heads rows).contains c.1) = true)
    {v : Value} (hm : (missing (ctorsOf D τ) (heads rows)).matches v = true) {p : Pat} {rest : List Pat}
    (h : p :: rest ∈ rows) (hp : p.matches v = true) : p = .wild := by
  cases hr _ h with
  | cons hpf _ =>
    cases hpf with
    | wild => rfl
    | «prefix» _ => simp [Ty.isList] at hlist
    | or _ _ => exact nomatch hf _ _ h
    | @ctor c ps _ us hc hps =>
      exfalso
      have hmem : c ∈ heads rows := List.mem_filterMap.2 ⟨_, h, rfl⟩
      have hopen : ∃ ws, c.opens v = some ws := by
        simp only [Pat.matches] at hp
        split at hp
        · exact ⟨_, ‹_›⟩
        · exact nomatch hp
      obtain ⟨ws, ho⟩ := hopen
      have hne : (heads rows).isEmpty = false := by
        cases hh : heads rows with
        | nil => rw [hh] at hmem; exact nomatch hmem
        | cons _ _ => rfl
      simp only [missing, hne, Bool.false_eq_true, ↓reduceIte] at hm
      cases hC : ctorsOf D τ with
      | none =>
        simp only [hC, Pat.matches, List.all_eq_true] at hm
        have := hm c hmem
        rw [ho] at this
        exact nomatch this
      | some cs =>
        simp only [hC] at hm hcs
        cases hfind : cs.find? fun c => !(heads rows).contains c.1 with
        | none =>
          refine hcs ?_
          simp only [Option.any_some, List.all_eq_true]
          intro c' hc'
          have := List.find?_eq_none.1 hfind c' hc'
          simpa using this
        | some c₀ =>
          simp only [hfind, Pat.matches] at hm
          split at hm
          · rename_i ws₀ ho₀
            have hc₀ := (ctorsOf_has hD hC (List.mem_of_find?_eq_some hfind)).1
            have hnot := List.find?_some hfind
            have hneq : c ≠ c₀.1 := fun he => by
              rw [← he] at hnot
              simp [hmem] at hnot
            rw [hc₀.disjoint hc ho₀ hneq] at ho
            exact nomatch ho
          · exact nomatch hm

/-- The rows that begin with `_`, without it, settle a column whose constructors no witness of it
needs to tell apart. -/
theorem defaults_says {τ : Ty} (hD : Decls.CtorsOnce D) (hlist : τ.isList = false) {τs : List Ty}
    {rows : List (List Pat)} {rest : List Pat} (hr : RowsFit D rows (τ :: τs)) (hf : Flat rows)
    (hcs : ¬ (ctorsOf D τ).any (fun cs => cs.all fun c => (heads rows).contains c.1) = true)
    {a : Answer} (h : Says V τs (defaults rows) rest a) :
    Says V (τ :: τs) rows (.wild :: rest) (a.after (missing (ctorsOf D τ) (heads rows))) := by
  cases a with
  | out => trivial
  | no =>
    intro xs hxs hm
    cases hxs with
    | @cons v _ vs _ hv hvs =>
      simp only [matchesAll, Pat.matches, Bool.true_and] at hm
      obtain ⟨r, hr', hrm⟩ := h vs hvs hm
      obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr'
      split at he <;> cases he
      exact ⟨_, h', by simp [matchesAll, Pat.matches, hrm]⟩
  | yes w =>
    obtain ⟨hw, hl⟩ := h
    refine ⟨?_, by simp [hl]⟩
    intro xs hxs hm
    cases hxs with
    | @cons v _ vs _ hv hvs =>
      simp only [matchesAll, Bool.and_eq_true] at hm
      obtain ⟨hq, hrows⟩ := hw vs hvs hm.2
      refine ⟨by simp [matchesAll, Pat.matches, hq], fun r hr' => ?_⟩
      cases hr r hr' with
      | @cons p rest' _ _ _ _ =>
        rw [Bool.eq_false_iff]
        intro hrm
        simp only [matchesAll, Bool.and_eq_true] at hrm
        obtain rfl := missing_misses hD hlist hr hf hcs hm.1 hr' hrm.1
        rw [hrows rest' (List.mem_filterMap.2 ⟨_, hr', rfl⟩)] at hrm
        exact nomatch hrm.2

theorem defaults_fit {τ : Ty} {τs : List Ty} {rows : List (List Pat)}
    (hr : RowsFit D rows (τ :: τs)) : RowsFit D (defaults rows) τs := by
  intro r hr'
  obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr'
  split at he <;> cases he
  cases hr _ h' with
  | cons _ h => exact h

/-! ## The algorithm -/

/-- One step of the algorithm, on rows without alternatives. -/
def step (D : Decls) (n : Nat) (τ : Ty) (τs : List Ty) (rows : List (List Pat)) (p : Pat)
    (rest : List Pat) : Answer :=
  match p with
  | .or a b => firstYes (fun p' => useful D n (τ :: τs) rows (p' :: rest)) (Pat.or a b).alts
  | .other _ => .no
  | p =>
    if τ.isList then firstYes (split D n τ τs rows p rest) (listCases (longest rows p)) else
    match p with
    | .ctor c _ => split D n τ τs rows p rest c
    | .wild =>
      if (ctorsOf D τ).any fun cs => cs.all fun c => (heads rows).contains c.1 then
        firstYes (fun c => split D n τ τs rows p rest c.1) ((ctorsOf D τ).getD [])
      else (useful D n τs (defaults rows) rest).after (missing (ctorsOf D τ) (heads rows))
    | _ => .no

theorem useful_cons (D : Decls) (n : Nat) (τ : Ty) (τs : List Ty) (rows : List (List Pat)) (p : Pat)
    (rest : List Pat) : useful D (n + 1) (τ :: τs) rows (p :: rest) =
      if (expand rows).any (·.all Pat.isWild) then .no else step D n τ τs (expand rows) p rest := by
  rw [useful]
  cases p <;> rfl

theorem useful_nil (D : Decls) (n : Nat) (rows : List (List Pat)) : useful D (n + 1) [] rows [] =
    if (expand rows).any (·.all Pat.isWild) then .no else .yes [] := by
  rw [useful]
  exact fun _ _ _ _ h => nomatch h

/-- Constructors that between them build every value the pattern matches settle a column. -/
theorem firstYes_says {n : Nat} {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {p : Pat}
    {rest : List Pat} {α : Type} {g : α → Ctor} {l : List α}
    (ih : ∀ {τs rows q}, RowsFit D rows τs → FitsAll D q τs → Says V τs rows q (useful D n τs rows q))
    (hr : RowsFit D rows (τ :: τs)) (hp : p.Fits D τ) (hrest : FitsAll D rest τs)
    (hl : ∀ a ∈ l, ∃ us, Splitter D τ (g a) us ∧ SplitsColumn V τ (g a) us rows p)
    (hall : ∀ v, V v τ → p.matches v = true → ∃ a ∈ l, ∃ ws, (g a).opens v = some ws) :
    Says V (τ :: τs) rows (p :: rest) (firstYes (fun a => split D n τ τs rows p rest (g a)) l) := by
  generalize ha : firstYes (fun a => split D n τ τs rows p rest (g a)) l = a
  cases a with
  | out => trivial
  | no =>
    intro xs hxs hm
    cases hxs with
    | @cons v _ vs _ hv hvs =>
      have hm' := hm
      simp only [matchesAll, Bool.and_eq_true] at hm
      obtain ⟨b, hb, ws, ho⟩ := hall v hv hm.1
      obtain ⟨us, hc, hs⟩ := hl b hb
      have := split_says (V := V) hc ih hr hp hrest hs
      rw [firstYes_no ha b hb] at this
      exact this v ws vs hv ho hvs hm'
  | yes w =>
    obtain ⟨b, hb, hw⟩ := firstYes_yes ha
    obtain ⟨us, hc, hs⟩ := hl b hb
    have := split_says (V := V) hc ih hr hp hrest hs
    rw [hw] at this
    exact this

/-- **The algorithm is right**: `no` says that nothing is left, and a witness says what is
(patterns.algorithm). -/
theorem useful_says (R : Reads D V) (hD : Decls.CtorsOnce D) : ∀ (n : Nat) {τs : List Ty}
    {rows : List (List Pat)} {q : List Pat}, RowsFit D rows τs → FitsAll D q τs →
    Says V τs rows q (useful D n τs rows q)
  | 0, _, _, _, _, _ => trivial
  | n + 1, τs, rows₀, q, hr₀, hq => by
    obtain ⟨hr, hf⟩ := hr₀.expand
    suffices h : Says V τs (expand rows₀) q (useful D (n + 1) τs rows₀ q) by
      generalize useful D (n + 1) τs rows₀ q = a at h
      cases a with
      | out => trivial
      | no => exact fun vs hvs hm => expand_matches.1 (h vs hvs hm)
      | yes w =>
        refine ⟨fun vs hvs hm => ⟨(h.1 vs hvs hm).1, fun r hr' => ?_⟩, h.2⟩
        rw [Bool.eq_false_iff]
        intro hrm
        obtain ⟨r', hr'', hrm'⟩ := expand_matches.2 ⟨r, hr', hrm⟩
        rw [(h.1 vs hvs hm).2 r' hr''] at hrm'
        exact nomatch hrm'
    have wild : (expand rows₀).any (·.all Pat.isWild) = true → Nothing V τs (expand rows₀) q := by
      intro hw vs hvs _
      obtain ⟨r, hr', hall⟩ := List.any_eq_true.1 hw
      exact ⟨r, hr', matchesAll_allWild hall ((hr r hr').length.trans hvs.length.symm)⟩
    have ih := fun {τs rows q} => useful_says R hD n (τs := τs) (rows := rows) (q := q)
    cases hq with
    | nil =>
      rw [useful_nil]
      split
      · exact wild ‹_›
      · rename_i hw
        refine ⟨fun vs hvs _ => ?_, rfl⟩
        cases hvs
        refine ⟨rfl, fun r hr' => absurd (List.any_eq_true.2 ⟨r, hr', ?_⟩) hw⟩
        cases hr r hr'; rfl
    | @cons p rest τ τs hp hrest =>
      rw [useful_cons]
      split
      · exact wild ‹_›
      clear wild hr₀
      generalize expand rows₀ = rows at hr hf ⊢
      have lists : p.isOr = false → τ.isList = true → Says V (τ :: τs) rows (p :: rest)
          (firstYes (split D n τ τs rows p rest) (listCases (longest rows p))) := by
        intro hno hlist
        cases τ <;> simp only [Ty.isList, Bool.false_eq_true] at hlist
        rename_i σ
        refine firstYes_says (g := id) ih hr hp hrest (fun c hc => ?_) fun v hv _ => ?_
        · rcases mem_listCases.1 hc with ⟨k, hk, rfl⟩ | rfl
          · exact ⟨_, .ctor .list, splitsColumn_ctor R .list hr hf hp hno⟩
          · exact ⟨_, .long, splitsColumn_long R hr hf hp hno (Nat.le_refl _)⟩
        · obtain ⟨vs, rfl, -⟩ := R.list hv
          by_cases hlt : vs.length < longest rows p
          · exact ⟨.len vs.length, mem_listCases.2 (.inl ⟨_, hlt, rfl⟩), vs, by simp [Ctor.opens]⟩
          · exact ⟨.atLeast (longest rows p), mem_listCases.2 (.inr rfl), vs.take (longest rows p), by
              simp [Ctor.opens]; omega⟩
      cases p with
      | or a b =>
        simp only [step]
        have hin : ∀ a' ∈ (Pat.or a b).alts, Says V (τ :: τs) rows (a' :: rest)
            (useful D n (τ :: τs) rows (a' :: rest)) :=
          fun a' ha' => ih hr (.cons (hp.alts a' ha').1 hrest)
        generalize ha : firstYes _ _ = r
        cases r with
        | out => trivial
        | no =>
          intro xs hxs hm
          cases hxs with
          | @cons v _ vs _ hv hvs =>
            simp only [matchesAll, Bool.and_eq_true] at hm
            obtain ⟨a', ha', hav⟩ := (Pat.alts_matches v (.or a b)).1 hm.1
            have := hin a' ha'
            rw [firstYes_no ha a' ha'] at this
            exact this _ (.cons hv hvs) (by simp [matchesAll, hav, hm.2])
        | yes w =>
          obtain ⟨a', ha', hw⟩ := firstYes_yes ha
          have := hin a' ha'
          simp only [hw] at this
          refine ⟨fun xs hxs hm => ?_, this.2⟩
          obtain ⟨h₁, h₂⟩ := this.1 xs hxs hm
          refine ⟨?_, h₂⟩
          cases hxs with
          | @cons v _ vs _ hv hvs =>
            simp only [matchesAll, Bool.and_eq_true] at h₁ ⊢
            exact ⟨(Pat.alts_matches v (.or a b)).2 ⟨a', ha', h₁.1⟩, h₁.2⟩
      | other ks => cases hp
      | «prefix» ps =>
        cases hp with
        | «prefix» h => simpa only [step, Ty.isList, ↓reduceIte] using lists rfl rfl
      | ctor c ps =>
        simp only [step]
        by_cases hlist : τ.isList = true
        · simpa only [hlist, ↓reduceIte] using lists rfl hlist
        simp only [hlist, Bool.false_eq_true, ↓reduceIte]
        have hp' := hp
        cases hp with
        | @ctor _ _ _ us hc hps =>
          have := firstYes_says (V := V) (g := id) (l := [c]) ih hr hp' hrest
            (fun c' hc' => by
              obtain rfl := List.mem_singleton.1 hc'
              exact ⟨us, .ctor hc, splitsColumn_ctor R hc hr hf hp' rfl⟩)
            (fun v _ hm => ⟨c, by simp, by
              simp only [Pat.matches] at hm
              split at hm
              · exact ⟨_, ‹_›⟩
              · exact nomatch hm⟩)
          simp only [firstYes, id] at this
          split at this
          · rename_i h; rw [h]; exact this
          · exact this
      | wild =>
        simp only [step]
        by_cases hlist : τ.isList = true
        · simpa only [hlist, ↓reduceIte] using lists rfl hlist
        simp only [hlist, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hcs
          cases hC : ctorsOf D τ with
          | none => simp [hC] at hcs
          | some cs =>
            simp only [Option.getD_some]
            refine firstYes_says (g := Prod.fst) ih hr hp hrest (fun c hc => ?_) fun v hv _ => R.shaped hv hC
            have := (ctorsOf_has hD hC hc).1
            exact ⟨c.2, .ctor this, splitsColumn_ctor R this hr hf hp rfl⟩
        · rename_i hcs
          exact defaults_says hD (by simpa using hlist) hr hf hcs (ih (defaults_fit hr) hrest)

end Stilt.Coverage
