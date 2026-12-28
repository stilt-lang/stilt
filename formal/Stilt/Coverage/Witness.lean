import Stilt.Coverage.Correct

/-!
# A witness is real

`useful_real` proves that some values of the types match the witness that the algorithm answers.
With `useful_says`, a message that names a missing pattern therefore names values that exist and
that no arm matches (patterns.non-exhaustive-matches).

It asks that the patterns hold fewer than 256 distinct integer literals, the values of the
smallest integer type. patterns.algorithm reads each integer type as having infinitely many
values, and the condition is where that is true enough: `Stilt.Coverage.Bytes` shows a `match` on
a `u8` with an arm for each of its 256 values, which the algorithm refuses though no value is
left.
-/

namespace Stilt.Coverage

variable {D : Decls} {V : Value → Ty → Prop} {G : Ty → Prop}

/-- What makes values of types: those of `G`, whose constructors make values from the values of
their fields, and which have a value when patterns.types-without-values says so. -/
structure Makes (D : Decls) (V : Value → Ty → Prop) (G : Ty → Prop) : Prop where
  made : ∀ {τ : Ty} {c : Ctor} {us : List Ty} {ws : List Value}, G τ → HasCtor D τ c us →
    All V ws us → ∃ v, V v τ ∧ c.opens v = some ws
  good : ∀ {τ : Ty} {c : Ctor} {us : List Ty}, G τ → HasCtor D τ c us → ∀ u ∈ us, G u
  some : ∀ {τ : Ty}, G τ → Ty.Inhabited D τ → ∃ v, V v τ
  int : ∀ {k : IntTy} {n : Int}, k.Contains n → V (.int n) (.int k)
  str : ∀ s : String, V (.str s) .str

theorem Makes.all (M : Makes D V G) : ∀ {us : List Ty}, (∀ u ∈ us, G u) →
    (∀ u ∈ us, Ty.Inhabited D u) → ∃ ws, All V ws us
  | [], _, _ => ⟨[], .nil⟩
  | u :: us, hg, hi => by
    obtain ⟨v, hv⟩ := M.some (hg u List.mem_cons_self) (hi u List.mem_cons_self)
    obtain ⟨vs, hvs⟩ := M.all (us := us) (fun u h => hg u (List.mem_cons_of_mem _ h))
      fun u h => hi u (List.mem_cons_of_mem _ h)
    exact ⟨v :: vs, .cons hv hvs⟩

/-- A listed constructor builds a value. -/
theorem Makes.listed (M : Makes D V G) (hD : Decls.CtorsOnce D) {τ : Ty} (hg : G τ)
    {cs : List (Ctor × List Ty)} (h : ctorsOf D τ = Option.some cs) {c : Ctor × List Ty} (hc : c ∈ cs) :
    ∃ v, V v τ ∧ (Pat.ctor c.1 (wilds c.2.length)).matches v = true := by
  obtain ⟨hh, hi⟩ := ctorsOf_has hD h hc
  obtain ⟨ws, hws⟩ := M.all (M.good hg hh) hi
  obtain ⟨v, hv, ho⟩ := M.made hg hh hws
  refine ⟨v, hv, ?_⟩
  simp only [Pat.matches, ho, ← hws.length]
  exact matchesAll_wilds ws

/-! ## Values that no pattern names -/

/-- Of the first `n + 1` values of an injective sequence, one is outside a list of `n`. -/
theorem fresh {α : Type} [DecidableEq α] {f : Nat → α} (hf : ∀ i j, f i = f j → i = j) :
    ∀ (n : Nat) (l : List α), l.length = n → ∃ i ≤ n, f i ∉ l
  | 0, l, h => ⟨0, Nat.le_refl _, by rw [List.length_eq_zero_iff.1 h]; simp⟩
  | n + 1, l, h => by
    by_cases hm : f (n + 1) ∈ l
    · obtain ⟨i, hi, hnot⟩ := fresh hf n (l.erase (f (n + 1))) (by
        rw [List.length_erase_of_mem hm, h]; rfl)
      refine ⟨i, Nat.le_succ_of_le hi, fun h' => hnot ?_⟩
      exact (List.mem_erase_of_ne fun he => by have := hf _ _ he; omega).2 h'
    · exact ⟨n + 1, Nat.le_refl _, hm⟩

/-- An integer type holds 256 integers from its least. -/
theorem contains_min (k : IntTy) {i : Nat} (h : i < 256) : k.Contains (k.min + i) := by
  have : k.min + 255 ≤ k.max := by cases k <;> decide
  exact ⟨by omega, by omega⟩

theorem fresh_int (k : IntTy) {l : List Int} (h : l.length < 256) : ∃ n, k.Contains n ∧ n ∉ l := by
  obtain ⟨i, hi, hnot⟩ := fresh (f := fun i : Nat => k.min + i) (fun i j h => by
    have : (i : Int) = j := by simpa using h
    exact Int.ofNat.inj this) _ l rfl
  exact ⟨_, contains_min k (by omega), hnot⟩

theorem fresh_str (l : List String) : ∃ s, s ∉ l := by
  obtain ⟨i, -, h⟩ := fresh (f := fun i : Nat => String.ofList (List.replicate i 'a')) (fun i j h => by
    have := congrArg String.toList h
    simpa using congrArg List.length this) _ l rfl
  exact ⟨_, h⟩

mutual

/-- The integer literals of a pattern. -/
def Pat.ints : Pat → List Int
  | .ctor (.int n) ps => n :: patsInts ps
  | .ctor _ ps | .prefix ps => patsInts ps
  | .or p q => p.ints ++ q.ints
  | .wild | .other _ => []

def patsInts : List Pat → List Int
  | [] => []
  | p :: ps => p.ints ++ patsInts ps

end

/-- Every integer literal of the rows is one of `l`. -/
def IntsIn (l : List Int) (rows : List (List Pat)) : Prop := ∀ r ∈ rows, ∀ n ∈ patsInts r, n ∈ l

theorem patsInts_append (ps qs : List Pat) : patsInts (ps ++ qs) = patsInts ps ++ patsInts qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [patsInts, ih]

theorem patsInts_wilds (n : Nat) : patsInts (wilds n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wilds, List.replicate_succ, patsInts]; exact ih

theorem Pat.ints_alts : ∀ {p a : Pat}, a ∈ p.alts → ∀ n ∈ a.ints, n ∈ p.ints
  | .or p q, a, h, n, hn => by
    simp only [Pat.ints, List.mem_append]
    exact (List.mem_append.1 h).imp (Pat.ints_alts · n hn) (Pat.ints_alts · n hn)
  | .wild, _, h, _, hn | .ctor _ _, _, h, _, hn | .prefix _, _, h, _, hn | .other _, _, h, _, hn => by
    obtain rfl := List.mem_singleton.1 h; exact hn

theorem specHead_ints {c : Ctor} {n : Nat} {p : Pat} {ps : List Pat} (h : specHead c n p = some ps) :
    ∀ m ∈ patsInts ps, m ∈ p.ints := by
  cases p <;> simp only [specHead, reduceCtorEq] at h
  · cases h; simp [patsInts_wilds]
  · rename_i c' ps'
    split at h <;> cases h
    intro m hm
    cases c' <;> simp only [Pat.ints] <;> first | exact hm | exact List.mem_cons_of_mem _ hm
  · split at h <;> cases h
    simp [patsInts_append, patsInts_wilds, Pat.ints]

theorem IntsIn.expand {l : List Int} {rows : List (List Pat)} (h : IntsIn l rows) :
    IntsIn l (expand rows) := by
  intro r hr n hn
  rcases mem_expand.1 hr with ⟨rfl, _⟩ | ⟨p, rest, h', a, ha, rfl⟩
  · exact nomatch hn
  · refine h _ h' n ?_
    simp only [patsInts, List.mem_append] at hn ⊢
    exact hn.imp (Pat.ints_alts ha n) id

theorem IntsIn.spec {l : List Int} {rows : List (List Pat)} (h : IntsIn l rows) (c : Ctor) (k : Nat) :
    IntsIn l (spec c k rows) := by
  intro r hr n hn
  obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr
  split at he
  · simp only [Option.map_eq_some_iff] at he
    obtain ⟨ps, hps, rfl⟩ := he
    refine h _ h' n ?_
    simp only [patsInts_append, patsInts, List.mem_append] at hn ⊢
    exact hn.imp (specHead_ints hps n) id
  · exact nomatch he

theorem IntsIn.defaults {l : List Int} {rows : List (List Pat)} (h : IntsIn l rows) :
    IntsIn l (defaults rows) := by
  intro r hr n hn
  obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr
  split at he <;> cases he
  exact h _ h' n (by simpa [patsInts, Pat.ints] using hn)

/-! ## The witness of each step -/

/-- What a witness needs to be real, of the answers of `useful` with `n` steps of fuel. -/
abbrev Real (D : Decls) (V : Value → Ty → Prop) (G : Ty → Prop) (l : List Int) (n : Nat) : Prop :=
  ∀ {τs : List Ty} {rows : List (List Pat)} {q w : List Pat}, RowsFit D rows τs → FitsAll D q τs →
    (∀ τ ∈ τs, G τ) → IntsIn l rows → useful D n τs rows q = .yes w →
    ∃ vs, All V vs τs ∧ matchesAll w vs = true

theorem split_real (M : Makes D V G) {l : List Int} {n : Nat} (ih : Real D V G l n) {τ : Ty}
    {τs : List Ty} {rows : List (List Pat)} {p : Pat} {rest : List Pat} {c : Ctor} {us : List Ty}
    (hc : Splitter D τ c us) (hr : RowsFit D rows (τ :: τs)) (hp : p.Fits D τ)
    (hrest : FitsAll D rest τs) (hg : ∀ σ ∈ τ :: τs, G σ) (hl : IntsIn l rows) {w : List Pat}
    (h : split D n τ τs rows p rest c = .yes w) : ∃ vs, All V vs (τ :: τs) ∧ matchesAll w vs = true := by
  rw [split, hc.fieldsOf] at h
  split at h
  · rename_i ps hsp
    have hgτ := hg τ List.mem_cons_self
    have hgu : ∀ u ∈ us, G u := by
      cases hc with
      | ctor hc => exact M.good hgτ hc
      | @long σ n =>
        intro u hu
        exact M.good hgτ (HasCtor.list (n := n)) u hu
    generalize ha : useful D n (us ++ τs) (spec c us.length rows) (ps ++ rest) = a at h
    cases a <;> simp only [Answer.rebuild, reduceCtorEq, Answer.yes.injEq] at h
    rename_i w'
    subst h
    obtain ⟨xs, hxs, hm⟩ := ih (hc.rows_fit hr) ((hc.head_fits hp hsp).append hrest)
      (fun σ hσ => (List.mem_append.1 hσ).elim (hgu σ) fun h => hg σ (List.mem_cons_of_mem _ h))
      (hl.spec c us.length) ha
    obtain ⟨ws, vs, rfl, hws, hvs⟩ := hxs.split
    have hlen := matchesAll_length hm
    rw [← List.take_append_drop us.length w', matchesAll_append _ _ (by
      rw [List.length_append] at hlen
      rw [List.length_take, hws.length]; have := hws.length; omega), Bool.and_eq_true] at hm
    have hv : ∃ v, V v τ ∧ c.opens v = some ws := by
      cases hc with
      | ctor hc => exact M.made hgτ hc hws
      | @long σ n =>
        obtain ⟨v, hv, ho⟩ := M.made hgτ (HasCtor.list (n := n)) hws
        refine ⟨v, hv, ?_⟩
        cases v <;> simp only [Ctor.opens, reduceCtorEq] at ho ⊢
        split at ho <;> cases ho
        rename_i hn
        simp [← hn]
    obtain ⟨v, hv, ho⟩ := hv
    exact ⟨v :: vs, .cons hv hvs, by simp [matchesAll, Pat.matches, ho, hm.1, hm.2]⟩
  · exact nomatch h

/-- The values that a witness of a settled column names exist. -/
theorem missing_real (M : Makes D V G) (hD : Decls.CtorsOnce D) {τ : Ty} (hg : G τ)
    (hlist : τ.isList = false) {τs : List Ty} {rows : List (List Pat)} (hr : RowsFit D rows (τ :: τs))
    {l : List Int} (hl : IntsIn l rows) (hlt : l.length < 256)
    (hcs : ¬ (ctorsOf D τ).any (fun cs => cs.all fun c => (heads rows).contains c.1) = true) :
    ∃ v, V v τ ∧ (missing (ctorsOf D τ) (heads rows)).matches v = true := by
  cases hC : ctorsOf D τ with
  | some cs =>
    simp only [hC, Option.any_some, List.all_eq_true, Classical.not_forall] at hcs
    obtain ⟨c, hc, hnot⟩ := hcs
    simp only [missing]
    split
    · obtain ⟨v, hv, -⟩ := M.listed hD hg hC hc
      exact ⟨v, hv, rfl⟩
    · split
      · rename_i c₀ hfind
        exact M.listed hD hg hC (List.mem_of_find?_eq_some hfind)
      · obtain ⟨v, hv, -⟩ := M.listed hD hg hC hc
        exact ⟨v, hv, rfl⟩
  | none =>
    simp only [missing]
    split
    · obtain ⟨v, hv⟩ := M.some hg (inhabited_of_ctorsOf hC)
      exact ⟨v, hv, rfl⟩
    · rename_i hne
      have named : ∀ c ∈ heads rows, ∃ us, HasCtor D τ c us ∧ ∀ n, c = .int n → n ∈ l := by
        intro c hc
        obtain ⟨r, hr', he⟩ := List.mem_filterMap.1 hc
        split at he <;> cases he
        rename_i ps rest
        cases hr _ hr' with
        | cons hp _ =>
          cases hp with
          | ctor hc _ =>
            refine ⟨_, hc, fun n hn => hl _ hr' n ?_⟩
            subst hn
            simp [patsInts, Pat.ints]
      cases τ <;> simp only [ctorsOf, reduceCtorEq] at hC <;>
        try (simp only [Ty.isList, reduceCtorEq] at hlist)
      case int k =>
        obtain ⟨n, hn, hnot⟩ := fresh_int k hlt
        refine ⟨.int n, M.int hn, ?_⟩
        simp only [Pat.matches, List.all_eq_true]
        intro c hc
        obtain ⟨us, hcτ, hin⟩ := named c hc
        cases hcτ with
        | @int _ m _ =>
          have : m ≠ n := fun h => hnot (h ▸ hin m rfl)
          simp [Ctor.opens, this]
      case str =>
        obtain ⟨s, hs⟩ := fresh_str ((heads rows).filterMap fun | .str s => some s | _ => none)
        refine ⟨.str s, M.str s, ?_⟩
        simp only [Pat.matches, List.all_eq_true]
        intro c hc
        obtain ⟨us, hcτ, -⟩ := named c hc
        cases hcτ with
        | @str t =>
          have : t ≠ s := fun h => hs (List.mem_filterMap.2 ⟨_, hc, by simp [h]⟩)
          simp [Ctor.opens, this]
      case record => split at hC <;> (try split at hC) <;> cases hC
      case variant => split at hC <;> (try split at hC) <;> cases hC
      all_goals
        exfalso
        cases hh : heads rows with
        | nil => rw [hh] at hne; exact hne rfl
        | cons c cs =>
          obtain ⟨us, hcτ, -⟩ := named c (by rw [hh]; exact List.mem_cons_self)
          cases hcτ

/-- **A witness is real**: some values of the types match it. -/
theorem useful_real (M : Makes D V G) (hD : Decls.CtorsOnce D) {l : List Int}
    (hlt : l.length < 256) : ∀ n : Nat, Real D V G l n
  | 0, _, _, _, _, _, _, _, _, h => nomatch h
  | n + 1, τs, rows₀, q, w, hr₀, hq, hg, hl₀, h => by
    obtain ⟨hr, hf⟩ := hr₀.expand
    have hl := hl₀.expand
    have ih : Real D V G l n := useful_real M hD hlt n
    cases hq with
    | nil =>
      rw [useful_nil] at h
      split at h <;> cases h
      exact ⟨[], .nil, rfl⟩
    | @cons p rest τ τs hp hrest =>
      rw [useful_cons] at h
      split at h
      · exact nomatch h
      clear hl₀ hr₀
      generalize expand rows₀ = rows at hr hf hl h
      have lists : τ.isList = true →
          firstYes (split D n τ τs rows p rest) (listCases (longest rows p)) = .yes w →
          ∃ vs, All V vs (τ :: τs) ∧ matchesAll w vs = true := by
        intro hlist h
        cases τ <;> simp only [Ty.isList, Bool.false_eq_true] at hlist
        obtain ⟨c, hc, hw⟩ := firstYes_yes h
        rcases mem_listCases.1 hc with ⟨k, hk, rfl⟩ | rfl
        · exact split_real M ih (.ctor .list) hr hp hrest hg hl hw
        · exact split_real M ih .long hr hp hrest hg hl hw
      cases p with
      | or a b =>
        obtain ⟨a', ha', hw⟩ := firstYes_yes h
        exact ih hr (.cons (hp.alts a' ha').1 hrest) hg hl hw
      | other ks => cases hp
      | «prefix» ps =>
        cases hp with
        | «prefix» _ => exact lists rfl (by simpa only [step, Ty.isList, ↓reduceIte] using h)
      | ctor c ps =>
        simp only [step] at h
        split at h
        · rename_i hlist; exact lists hlist h
        · have hp' := hp
          cases hp with
          | ctor hc _ => exact split_real M ih (.ctor hc) hr hp' hrest hg hl h
      | wild =>
        simp only [step] at h
        split at h
        · rename_i hlist; exact lists hlist h
        rename_i hlist
        split at h
        · obtain ⟨c, hc, hw⟩ := firstYes_yes h
          cases hC : ctorsOf D τ with
          | none => rw [hC] at hc; exact nomatch hc
          | some cs =>
            rw [hC] at hc
            exact split_real M ih (.ctor (ctorsOf_has hD hC hc).1) hr hp hrest hg hl hw
        · rename_i hcs
          obtain ⟨v, hv, hm⟩ := missing_real M hD (hg τ List.mem_cons_self) (by simpa using hlist) hr
            hl hlt hcs
          generalize ha : useful D n τs (defaults rows) rest = a at h
          cases a <;> simp only [Answer.after, reduceCtorEq, Answer.yes.injEq] at h
          subst h
          obtain ⟨vs, hvs, hm'⟩ := ih (defaults_fit hr) hrest
            (fun σ hσ => hg σ (List.mem_cons_of_mem _ hσ)) hl.defaults ha
          exact ⟨v :: vs, .cons hv hvs, by simp [matchesAll, hm, hm']⟩

end Stilt.Coverage
