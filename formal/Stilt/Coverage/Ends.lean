import Stilt.Coverage.Correct

/-!
# The algorithm ends

`useful_ends` proves that the algorithm answers within a number of steps that the sizes of the
patterns give, whatever their types, recursive ones among them: each step takes a constructor or
a column off what the patterns hold (patterns.algorithm).

The measure is of the columns, not of the rows: an or-pattern copies its row, so the rows grow as
the algorithm runs, but the patterns that a column can hold don't. A column's support `T` lists
those patterns, and `total` counts what is left to take apart.
-/

namespace Stilt.Coverage

variable {D : Decls}

mutual

/-- The size of a pattern: what the algorithm can take off it. -/
def Pat.size : Pat → Nat
  | .wild | .other _ => 0
  | .ctor _ ps | .prefix ps => 2 + patsSize ps
  | .or p q => 1 + p.size + q.size

/-- The size of patterns, each with its column. -/
def patsSize : List Pat → Nat
  | [] => 0
  | p :: ps => 2 + p.size + patsSize ps

end

/-- The sizes of a column's patterns together. -/
def sizes (T : List Pat) : Nat := (T.map Pat.size).sum

/-- What is left of columns whose patterns are among those of `S`. -/
def total (S : List (List Pat)) : Nat := (S.map fun T => 2 + sizes T).sum

/-- A row whose patterns are `_` or among those of their columns. -/
def Held : List (List Pat) → List Pat → Prop
  | [], [] => True
  | T :: S, p :: ps => (p = .wild ∨ p ∈ T) ∧ Held S ps
  | _, _ => False

@[simp] theorem sizes_nil : sizes [] = 0 := rfl
@[simp] theorem sizes_cons (p : Pat) (T : List Pat) : sizes (p :: T) = p.size + sizes T := by simp [sizes]
@[simp] theorem sizes_append (T U : List Pat) : sizes (T ++ U) = sizes T + sizes U := by simp [sizes]
@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (T : List Pat) (S : List (List Pat)) : total (T :: S) = 2 + sizes T + total S := by
  simp [total]
@[simp] theorem total_append (S U : List (List Pat)) : total (S ++ U) = total S + total U := by
  simp [total]

theorem Held.append : ∀ {S U : List (List Pat)} {ps qs : List Pat}, Held S ps → Held U qs →
    Held (S ++ U) (ps ++ qs)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-! ## Alternatives -/

theorem sizes_alts : ∀ p : Pat, sizes p.alts ≤ p.size
  | .or p q => by
    have := sizes_alts p; have := sizes_alts q
    simp only [Pat.alts, sizes_append, Pat.size]; omega
  | .wild | .ctor _ _ | .prefix _ | .other _ => by simp [Pat.alts]

theorem length_alts : ∀ p : Pat, p.alts.length ≤ p.size + 1
  | .or p q => by
    have := length_alts p; have := length_alts q
    simp only [Pat.alts, List.length_append, Pat.size]; omega
  | .wild | .ctor _ _ | .prefix _ | .other _ => by simp [Pat.alts]

/-- The support of the columns once the rows are split into their alternatives. -/
def flat : List (List Pat) → List (List Pat)
  | T :: S => T.flatMap Pat.alts :: S
  | [] => []

theorem sizes_flat (T : List Pat) : sizes (T.flatMap Pat.alts) ≤ sizes T := by
  induction T with
  | nil => exact Nat.le_refl _
  | cons p T ih =>
    have := sizes_alts p
    simp only [List.flatMap_cons, sizes_append, sizes_cons]; omega

theorem total_flat (S : List (List Pat)) : total (flat S) ≤ total S := by
  cases S with
  | nil => exact Nat.le_refl _
  | cons T S => have := sizes_flat T; simp only [flat, total_cons]; omega

theorem Held.alt {S : List (List Pat)} {p a : Pat} {rest : List Pat} (h : Held S (p :: rest))
    (ha : a ∈ p.alts) : Held (flat S) (a :: rest) := by
  cases S with
  | nil => exact h.elim
  | cons T S =>
    refine ⟨?_, h.2⟩
    rcases h.1 with rfl | hp
    · exact .inl (List.mem_singleton.1 ha)
    · exact .inr (List.mem_flatMap.2 ⟨p, hp, ha⟩)

theorem Held.expand {S : List (List Pat)} {rows : List (List Pat)} (h : ∀ r ∈ rows, Held S r) :
    ∀ r ∈ expand rows, Held (flat S) r := by
  intro r hr
  rcases mem_expand.1 hr with ⟨rfl, hn⟩ | ⟨p, rest, h', a, ha, rfl⟩
  · have := h _ hn
    cases S with
    | nil => trivial
    | cons _ _ => exact this.elim
  · exact (h _ h').alt ha

theorem Pat.alts_self {p : Pat} (h : p.isOr = false) : p ∈ p.alts := by
  cases p <;> simp_all [Pat.alts, Pat.isOr]

/-! ## The columns of a constructor's fields -/

/-- The first `k` columns of lists of patterns. -/
def cols : Nat → List (List Pat) → List (List Pat)
  | 0, _ => []
  | k + 1, L => L.filterMap List.head? :: cols k (L.map List.tail)

theorem patsSize_eq : ∀ ps : List Pat, patsSize ps = 2 * ps.length + sizes ps
  | [] => rfl
  | p :: ps => by simp only [patsSize, patsSize_eq ps, List.length_cons, sizes_cons]; omega

theorem held_cols : ∀ {k : Nat} {L : List (List Pat)} {ps : List Pat}, ps ∈ L → ps.length = k →
    Held (cols k L) ps
  | 0, _, [], _, _ => trivial
  | k + 1, L, p :: ps, h, hl => by
    refine ⟨.inr (List.mem_filterMap.2 ⟨_, h, rfl⟩), held_cols ?_ (by simpa using hl)⟩
    exact List.mem_map.2 ⟨_, h, rfl⟩

theorem held_wilds : ∀ {S : List (List Pat)}, Held S (wilds S.length)
  | [] => trivial
  | _ :: _ => ⟨.inl rfl, held_wilds⟩

theorem length_cols : ∀ (k : Nat) (L : List (List Pat)), (cols k L).length = k
  | 0, _ => rfl
  | k + 1, L => by simp [cols, length_cols k]

theorem total_cols : ∀ (k : Nat) (L : List (List Pat)),
    total (cols k L) ≤ 2 * k + (L.map sizes).sum
  | 0, L => by simp [cols]
  | k + 1, L => by
    have ih := total_cols k (L.map List.tail)
    have h : sizes (L.filterMap List.head?) + ((L.map List.tail).map sizes).sum = (L.map sizes).sum := by
      clear ih
      induction L with
      | nil => rfl
      | cons ps L ih =>
        cases ps with
        | nil => simpa [List.filterMap_cons] using ih
        | cons p ps => simp only [List.filterMap_cons, List.head?, sizes_cons, List.map_cons, List.tail,
            List.sum_cons] at ih ⊢; omega
    simp only [cols, total_cons]; omega

/-- The patterns of a constructor. -/
def Pat.fields : Pat → Option (List Pat)
  | .ctor _ ps | .prefix ps => some ps
  | _ => none

theorem Pat.size_fields {p : Pat} {ps : List Pat} (h : p.fields = some ps) :
    p.size = 2 + 2 * ps.length + sizes ps := by
  cases p <;> cases h <;> simp only [Pat.size, patsSize_eq] <;> omega

theorem sizes_wilds (n : Nat) : sizes (wilds n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wilds, List.replicate_succ, sizes_cons, ← wilds, ih]; rfl

theorem specHead_sizes {c : Ctor} {k : Nat} {p : Pat} {ps : List Pat} (h : specHead c k p = some ps) :
    sizes ps = ((p.fields.map sizes).getD 0) := by
  cases p <;> simp only [specHead, reduceCtorEq] at h
  · cases h; simp [sizes_wilds, Pat.fields]
  · split at h <;> cases h; rfl
  · split at h <;> cases h; simp [sizes_wilds, Pat.fields]

/-- Taking a constructor apart leaves less, when a pattern of the column has all but one of its
fields at least. -/
theorem total_spec {T : List Pat} {c : Ctor} {k : Nat}
    (h : k = 0 ∨ ∃ p ∈ T, ∃ ps, p.fields = some ps ∧ k ≤ ps.length + 1) :
    total (cols k (T.filterMap (specHead c k))) ≤ sizes T := by
  refine Nat.le_trans (total_cols _ _) ?_
  have le : ∀ T : List Pat, ((T.filterMap (specHead c k)).map sizes).sum ≤ sizes T := by
    intro T
    induction T with
    | nil => exact Nat.le_refl _
    | cons p T ih =>
      simp only [List.filterMap_cons, sizes_cons]
      split
      · omega
      · rename_i ps hps
        have := specHead_sizes hps
        cases hf : p.fields with
        | none => simp [hf] at this; simp only [List.map_cons, List.sum_cons]; omega
        | some qs =>
          have := Pat.size_fields hf
          simp only [hf, Option.map_some, Option.getD_some] at *
          simp only [List.map_cons, List.sum_cons]; omega
  rcases h with rfl | ⟨p, hp, ps, hf, hk⟩
  · simpa using le T
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have hA := le A
    have hB := le B
    have hs := Pat.size_fields hf
    simp only [List.filterMap_append, List.filterMap_cons, List.map_append, List.sum_append, sizes_append,
      sizes_cons]
    split
    · omega
    · rename_i qs hqs
      have := specHead_sizes hqs
      simp only [hf, Option.map_some, Option.getD_some] at this
      simp only [List.map_cons, List.sum_cons]; omega

theorem Held.spec {T : List Pat} {S : List (List Pat)} {c : Ctor} {k : Nat} {p : Pat} {rest ps : List Pat}
    (h : Held (T :: S) (p :: rest)) (hs : specHead c k p = some ps) (hl : ps.length = k) :
    Held (cols k (T.filterMap (specHead c k)) ++ S) (ps ++ rest) := by
  refine Held.append ?_ h.2
  rcases h.1 with rfl | hp
  · cases hs
    have := held_wilds (S := cols k (T.filterMap (specHead c k)))
    rwa [length_cols] at this
  · exact held_cols (List.mem_filterMap.2 ⟨p, hp, hs⟩) hl

theorem firstYes_ends {α : Type} {f : α → Answer} : ∀ {l : List α}, (∀ a ∈ l, f a ≠ .out) →
    firstYes f l ≠ .out
  | [], _ => nofun
  | a :: l, h => by
    simp only [firstYes]
    split
    · exact firstYes_ends fun b hb => h b (List.mem_cons_of_mem _ hb)
    · exact h a List.mem_cons_self

/-! ## Every step takes something off -/

/-- The most fields that a constructor of a column's split has is one more than those of a pattern
of the column. -/
theorem longest_held {T : List Pat} {rows : List (List Pat)} {q : Pat} {σ : Ty}
    (hT : ∀ p rest, p :: rest ∈ rows → p = .wild ∨ p ∈ T) (hq : q = .wild ∨ q ∈ T)
    (hr : ∀ p rest, p :: rest ∈ rows → p.Fits D (.list σ)) (hqf : q.Fits D (.list σ)) :
    longest rows q = 0 ∨ ∃ p ∈ T, ∃ ps, p.fields = some ps ∧ longest rows q ≤ ps.length + 1 := by
  have one : ∀ {p : Pat}, (p = .wild ∨ p ∈ T) → p.Fits D (.list σ) →
      p.reach = 0 ∨ ∃ p' ∈ T, ∃ ps, p'.fields = some ps ∧ p.reach ≤ ps.length + 1 := by
    intro p hp hf
    rcases hp with rfl | hp
    · exact .inl rfl
    · cases hf with
      | wild | or _ _ => exact .inl rfl
      | «prefix» _ => exact .inr ⟨_, hp, _, rfl, by simp [Pat.reach]⟩
      | ctor hc hps =>
        cases hc
        refine .inr ⟨_, hp, _, rfl, ?_⟩
        have := hps.length
        simp only [List.length_replicate] at this
        simp [Pat.reach, this]
  unfold longest
  induction rows with
  | nil => exact one hq hqf
  | cons r rows ih =>
    have ih := ih (fun p rest h => hT p rest (List.mem_cons_of_mem _ h))
      fun p rest h => hr p rest (List.mem_cons_of_mem _ h)
    simp only [List.foldr_cons]
    split
    · rename_i p rest
      have := one (hT p rest List.mem_cons_self) (hr p rest List.mem_cons_self)
      rw [Nat.max_def]
      split
      · exact ih
      · exact this
    · exact ih

theorem Held.head {S : List (List Pat)} {T : List Pat} {p : Pat} {rest : List Pat}
    (h : Held (T :: S) (p :: rest)) : p = .wild ∨ p ∈ T := h.1

/-- What the rows of `spec` are held by. -/
theorem held_rows_spec {T : List Pat} {S : List (List Pat)} {c : Ctor} {us : List Ty} {τ : Ty}
    {τs : List Ty} (hc : Splitter D τ c us) {rows : List (List Pat)} (hr : RowsFit D rows (τ :: τs))
    (h : ∀ r ∈ rows, Held (T :: S) r) :
    ∀ r ∈ spec c us.length rows, Held (cols us.length (T.filterMap (specHead c us.length)) ++ S) r := by
  intro r hr'
  obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr'
  split at he
  · obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 he
    cases hr _ h' with
    | cons hp _ => exact (h _ h').spec hps (hc.head_fits hp hps).length
  · exact nomatch he

/-- One step on a constructor with no more fields than a pattern of the column has, or one
more. -/
theorem split_ends {n : Nat} {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {p : Pat} {rest : List Pat}
    {c : Ctor} {us : List Ty} {T : List Pat} {S : List (List Pat)}
    (ih : ∀ {τs rows q S}, RowsFit D rows τs → FitsAll D q τs → (∀ r ∈ rows, Held S r) → Held S q →
      total S + 2 ≤ n → useful D n τs rows q ≠ .out)
    (hc : Splitter D τ c us) (hr : RowsFit D rows (τ :: τs)) (hp : p.Fits D τ) (hrest : FitsAll D rest τs)
    (hh : ∀ r ∈ rows, Held (T :: S) r) (hq : Held (T :: S) (p :: rest))
    (hk : us.length = 0 ∨ ∃ p ∈ T, ∃ ps, p.fields = some ps ∧ us.length ≤ ps.length + 1)
    (hn : total (T :: S) ≤ n) : split D n τ τs rows p rest c ≠ .out := by
  rw [split, hc.fieldsOf]
  split
  · rename_i ps hps
    have hlen := (hc.head_fits hp hps).length
    have hle := total_spec (c := c) hk
    have := ih (S := cols us.length (T.filterMap (specHead c us.length)) ++ S) (hc.rows_fit hr)
      ((hc.head_fits hp hps).append hrest) (held_rows_spec hc hr hh) (hq.spec hps hlen)
      (by simp only [total_append, total_cons] at hn ⊢; omega)
    generalize useful D n _ _ _ = a at this
    cases a <;> simp_all [Answer.rebuild]
  · nofun

/-- A head that a column's rows name is a pattern of its support, with the constructor's fields. -/
theorem mem_heads_held {τ : Ty} {τs : List Ty} {rows : List (List Pat)} {T : List Pat}
    {S : List (List Pat)} (hr : RowsFit D rows (τ :: τs)) (hh : ∀ r ∈ rows, Held (T :: S) r) {c : Ctor}
    (hc : c ∈ heads rows) : ∃ ps, .ctor c ps ∈ T ∧ ∀ us, HasCtor D τ c us → ps.length = us.length := by
  obtain ⟨r, hr', he⟩ := List.mem_filterMap.1 hc
  split at he <;> cases he
  rename_i ps rest
  refine ⟨ps, (hh _ hr').1.resolve_left nofun, fun us hus => ?_⟩
  cases hr _ hr' with
  | cons hp _ =>
    cases hp with
    | ctor hc' hps => rw [hus.types hc']; exact hps.length

/-- **The algorithm answers** when its fuel is over what the patterns hold: `total S` and two
steps, and one more for an or-pattern at the head of the row it asks about. -/
theorem useful_ends (hD : Decls.CtorsOnce D) : ∀ (n : Nat) {τs : List Ty} {rows : List (List Pat)}
    {q : List Pat} {S : List (List Pat)}, RowsFit D rows τs → FitsAll D q τs →
    (∀ r ∈ rows, Held S r) → Held S q →
    (total S + 2 ≤ n ∨ (total S + 1 ≤ n ∧ ∀ p rest, q = p :: rest → p.isOr = false)) →
    useful D n τs rows q ≠ .out
  | 0, _, _, _, _, _, _, _, _, hn => by omega
  | n + 1, τs, rows₀, q, S₀, hr₀, hq, hh₀, hqh₀, hn => by
    obtain ⟨hr, -⟩ := hr₀.expand
    have hh := Held.expand hh₀
    have ht := total_flat S₀
    have ih := fun {τs rows q S} hr hq hh hqh hn =>
      useful_ends hD n (τs := τs) (rows := rows) (q := q) (S := S) hr hq hh hqh (.inl hn)
    cases hq with
    | nil => rw [useful_nil]; split <;> nofun
    | @cons p rest τ τs hp hrest =>
      rw [useful_cons]
      split
      · nofun
      cases S₀ with
      | nil => exact hqh₀.elim
      | cons T₀ S =>
      generalize hT : T₀.flatMap Pat.alts = T
      simp only [flat, hT] at hh ht
      clear hr₀ hh₀
      generalize expand rows₀ = rows at hr hh ⊢
      by_cases hor : p.isOr = true
      · cases p <;> simp only [Pat.isOr, Bool.false_eq_true] at hor
        rename_i a b
        refine firstYes_ends fun a' ha' => ?_
        have hq' := hqh₀.alt ha'
        simp only [flat, hT] at hq'
        refine useful_ends hD n hr (.cons (hp.alts a' ha').1 hrest) hh hq' (.inr ⟨?_, ?_⟩)
        · rcases hn with hn | ⟨-, hn⟩
          · omega
          · exact nomatch hn _ _ rfl
        · intro p' rest' he
          cases he
          exact (hp.alts a' ha').2
      have hor : p.isOr = false := by simpa using hor
      have hq' := hqh₀.alt (Pat.alts_self hor)
      simp only [flat, hT] at hq'
      have hle : total (T :: S) ≤ n := by omega
      have hin : ∀ p' rest', p' :: rest' ∈ rows → p' = .wild ∨ p' ∈ T := fun _ _ h => (hh _ h).1
      have lists : τ.isList = true → firstYes (split D n τ τs rows p rest) (listCases (longest rows p)) ≠ .out := by
        intro hlist
        cases τ <;> simp only [Ty.isList, Bool.false_eq_true] at hlist
        have hl := longest_held hin hq'.1 (fun p' rest' h => by cases hr _ h; assumption) hp
        refine firstYes_ends fun c hc => ?_
        rcases mem_listCases.1 hc with ⟨k, hk, rfl⟩ | rfl
        · refine split_ends ih (.ctor .list) hr hp hrest hh hq' ?_ hle
          rcases hl with hl | ⟨p', h', ps, hf, hle⟩
          · omega
          · exact .inr ⟨p', h', ps, hf, by simp; omega⟩
        · refine split_ends ih .long hr hp hrest hh hq' ?_ hle
          simpa using hl
      cases p with
      | or a b => exact nomatch hor
      | other ks => cases hp
      | «prefix» ps =>
        cases hp with
        | «prefix» _ => simpa only [step, Ty.isList, ↓reduceIte] using lists rfl
      | ctor c ps =>
        simp only [step]
        split
        · exact lists ‹_›
        · have hp' := hp
          cases hp with
          | ctor hc hps =>
            refine split_ends ih (.ctor hc) hr hp' hrest hh hq' (.inr ⟨_, hq'.1.resolve_left nofun, ps, rfl, ?_⟩) hle
            have := hps.length
            omega
      | wild =>
        simp only [step]
        split
        · exact lists ‹_›
        split
        · rename_i hcs
          cases hC : ctorsOf D τ with
          | none => simp [hC] at hcs
          | some cs =>
            simp only [hC, Option.any_some, List.all_eq_true, List.contains_iff_mem] at hcs
            simp only [Option.getD_some]
            refine firstYes_ends fun c hc => ?_
            have hct := (ctorsOf_has hD hC hc).1
            obtain ⟨ps, hps, hl⟩ := mem_heads_held hr hh (hcs c hc)
            exact split_ends ih (.ctor hct) hr hp hrest hh hq' (.inr ⟨_, hps, ps, rfl, by
              have := hl _ hct; omega⟩) hle
        · have : useful D n τs (defaults rows) rest ≠ .out := by
            refine ih (S := S) (defaults_fit hr) hrest (fun r hr' => ?_) hq'.2 (by
              simp only [total_cons] at hle; omega)
            obtain ⟨r', h', he⟩ := List.mem_filterMap.1 hr'
            split at he <;> cases he
            exact (hh _ h').2
          generalize useful D n τs (defaults rows) rest = a at this
          cases a <;> simp_all [Answer.after]

/-! ## One column, as a `match` has -/

/-- Enough fuel for the arms of a `match`, by the size of their patterns. -/
def fuelFor (rows : List (List Pat)) (q : Pat) : Nat := q.size + sizes (rows.filterMap List.head?) + 4

theorem fuelFor_ends (hD : Decls.CtorsOnce D) {τ : Ty} {rows : List (List Pat)} {q : Pat}
    (hr : RowsFit D rows [τ]) (hq : q.Fits D τ) : useful D (fuelFor rows q) [τ] rows [q] ≠ .out := by
  refine useful_ends hD _ (S := [q :: rows.filterMap List.head?]) hr (.cons hq .nil) (fun r hr' => ?_)
    ⟨.inr List.mem_cons_self, trivial⟩ (.inl ?_)
  · cases hr r hr' with
    | cons _ h =>
      cases h
      exact ⟨.inr (List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, hr', rfl⟩)), trivial⟩
  · simp only [fuelFor, total_cons, total_nil, sizes_cons]; omega

end Stilt.Coverage
