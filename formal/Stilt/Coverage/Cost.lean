import Stilt.Coverage.Ends

/-!
# What the algorithm costs

`calls` counts the calls that `useful` makes. `calls_family` proves that they double with each
column on a family of `match`es: on a tuple of `n + 1` booleans whose `2n + 1` arms are, for each
`i`, `xᵢ = true` with the last `true`, `xᵢ = false` with the last `true`, and the last `false`, it
makes at least `2ⁿ` calls. Each step splits a column on both booleans, and each half keeps the
arms of every later column. So the calls have no bound that is polynomial in the size of a
`match`. The Reference states no limit for it. `Stilt.Coverage.Repeated` proves what lets an
implementation answer most of them once.

The other way, `fuelFor_ends` proves that the calls nest at most linearly in the size of the
patterns. How many calls there are at most is not proved here.
-/

namespace Stilt.Coverage

variable {D : Decls}

/-- The calls of trying `l` in order, up to the first answer that isn't `no`. -/
def untilYes {α : Type} (f : α → Answer) (g : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => g a + match f a with
    | .no => untilYes f g as
    | _ => 0

/-- The calls of `useful` for an answer, this one with them. -/
def calls (D : Decls) : Nat → List Ty → List (List Pat) → List Pat → Nat
  | 0, _, _, _ => 1
  | n + 1, τs, rows₀, q =>
    let rows := expand rows₀
    if rows.any (·.all Pat.isWild) then 1 else
    match τs, q with
    | τ :: τs, p :: rest =>
      let one (c : Ctor) : Nat :=
        let us := fieldsOf D τ c
        match specHead c us.length p with
        | some ps => calls D n (us ++ τs) (spec c us.length rows) (ps ++ rest)
        | none => 0
      1 + match p with
      | .or a b => untilYes (fun p' => useful D n (τ :: τs) rows (p' :: rest))
          (fun p' => calls D n (τ :: τs) rows (p' :: rest)) (Pat.or a b).alts
      | .other _ => 0
      | p =>
        if τ.isList then untilYes (split D n τ τs rows p rest) one (listCases (longest rows p)) else
        match p with
        | .ctor c _ => one c
        | .wild =>
          if (ctorsOf D τ).any fun cs => cs.all fun c => (heads rows).contains c.1 then
            untilYes (fun c => split D n τ τs rows p rest c.1) (fun c => one c.1) ((ctorsOf D τ).getD [])
          else calls D n τs (defaults rows) rest
        | _ => 0
    | _, _ => 1

/-! ## A family that doubles -/

/-- The pattern `true` or `false`. -/
def lit (b : Bool) : Pat := .ctor (.bool b) []

/-- The rows of the family but its last, for `n` columns and the last one: the `i`-th column
`true`, then `false`, each with the last column `true`. -/
def units : Nat → List (List Pat)
  | 0 => []
  | n + 1 => (lit true :: (wilds n ++ [lit true])) :: (lit false :: (wilds n ++ [lit true])) ::
      (units n).map (.wild :: ·)

/-- The rows of the family, for `n` columns and the last one. -/
def family (n : Nat) : List (List Pat) := units n ++ [wilds n ++ [lit false]]

theorem length_family (n : Nat) : (family n).length = 2 * n + 1 := by
  have : ∀ n, (units n).length = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [units, List.length_cons, List.length_map, ih]; omega
  simp [family, this]

/-- The rows that the algorithm meets on the family: those of its later columns, all of them,
with rows that only the last column tells apart. -/
structure Fam (n : Nat) (rows : List (List Pat)) : Prop where
  only : ∀ r ∈ rows, r ∈ units n ∨ ∃ b, r = wilds n ++ [lit b]
  units : ∀ r ∈ units n, r ∈ rows
  last : wilds n ++ [lit false] ∈ rows
  done : n = 0 → [lit true] ∈ rows

theorem notWild_last (n : Nat) (b : Bool) : (wilds n ++ [lit b]).all Pat.isWild = false := by
  simp [lit, Pat.isWild]

theorem notWild_units : ∀ {n : Nat} {r : List Pat}, r ∈ units n → r.all Pat.isWild = false
  | n + 1, r, h => by
    simp only [units, List.mem_cons, List.mem_map] at h
    rcases h with rfl | rfl | ⟨r, h, rfl⟩
    · simp [lit, Pat.isWild]
    · simp [lit, Pat.isWild]
    · simp [notWild_units h]

theorem units_head : ∀ {n : Nat} {r : List Pat}, r ∈ units n → ∃ p rest, r = p :: rest ∧ p.isOr = false
  | n + 1, r, h => by
    simp only [units, List.mem_cons, List.mem_map] at h
    rcases h with rfl | rfl | ⟨r, h, rfl⟩ <;> exact ⟨_, _, rfl, rfl⟩

theorem wilds_succ (n : Nat) : wilds (n + 1) = .wild :: wilds n := List.replicate_succ

theorem expand_flat : ∀ {rows : List (List Pat)},
    (∀ r ∈ rows, ∃ p rest, r = p :: rest ∧ p.isOr = false) → expand rows = rows
  | [], _ => rfl
  | r :: rows, h => by
    obtain ⟨p, rest, rfl, hp⟩ := h r List.mem_cons_self
    have ha : p.alts = [p] := by cases p <;> simp_all [Pat.isOr, Pat.alts]
    have := expand_flat fun r h' => h r (List.mem_cons_of_mem _ h')
    simp only [expand] at this ⊢
    simp [ha, this]

theorem Fam.expand {n : Nat} {rows : List (List Pat)} (h : Fam n rows) : expand rows = rows := by
  refine expand_flat fun r hr => ?_
  rcases h.only r hr with hr | ⟨b, rfl⟩
  · exact units_head hr
  · cases n with
    | zero => exact ⟨_, _, rfl, rfl⟩
    | succ n => exact ⟨_, _, by rw [wilds_succ]; rfl, rfl⟩

theorem Fam.notWild {n : Nat} {rows : List (List Pat)} (h : Fam n rows) :
    rows.any (·.all Pat.isWild) = false := by
  rw [List.any_eq_false]
  intro r hr
  rcases h.only r hr with hr | ⟨b, rfl⟩
  · simp [notWild_units hr]
  · simp [notWild_last n b]

theorem Fam.heads {n : Nat} {rows : List (List Pat)} (h : Fam n rows) (b : Bool) :
    .bool b ∈ Coverage.heads rows := by
  refine List.mem_filterMap.2 ?_
  cases n with
  | zero =>
    cases b
    · exact ⟨_, h.last, rfl⟩
    · exact ⟨_, h.done rfl, rfl⟩
  | succ n =>
    cases b
    · exact ⟨lit false :: (wilds n ++ [lit true]), h.units _ (by simp [Coverage.units]), rfl⟩
    · exact ⟨lit true :: (wilds n ++ [lit true]), h.units _ (by simp [Coverage.units]), rfl⟩

theorem mem_spec_bool {b : Bool} {rows : List (List Pat)} {r : List Pat} :
    r ∈ spec (.bool b) 0 rows ↔ .wild :: r ∈ rows ∨ lit b :: r ∈ rows ∨
      (∃ ps, ps ≠ [] ∧ ∃ rest, .ctor (.bool b) ps :: rest ∈ rows ∧ r = ps ++ rest) ∨
      .prefix [] :: r ∈ rows := by
  constructor
  · intro h
    obtain ⟨r', h', he⟩ := List.mem_filterMap.1 h
    split at he
    · rename_i p rest
      obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 he
      cases p <;> simp only [specHead, reduceCtorEq] at hps
      · cases hps; exact .inl h'
      · split at hps <;> cases hps
        rename_i hcb
        subst hcb
        cases ps with
        | nil => exact .inr (.inl h')
        | cons p' ps => exact .inr (.inr (.inl ⟨p' :: ps, List.cons_ne_nil _ _, rest, h', rfl⟩))
      · split at hps <;> cases hps
        rename_i ps hl
        obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
        exact .inr (.inr (.inr h'))
    · exact nomatch he
  · rintro (h | h | ⟨ps, -, rest, h, rfl⟩ | h) <;> exact List.mem_filterMap.2 ⟨_, h, by simp [specHead, lit, wilds]⟩

/-- Splitting the family's first column leaves the family of the others. -/
theorem Fam.spec {n : Nat} {rows : List (List Pat)} (h : Fam (n + 1) rows) (b : Bool) :
    Fam n (Coverage.spec (.bool b) 0 rows) where
  only := by
    intro r hr
    rcases mem_spec_bool.1 hr with hr | hr | ⟨ps, hne, rest, hr, -⟩ | hr <;>
      rcases h.only _ hr with hr | ⟨b', hr⟩ <;>
      simp only [Coverage.units, List.mem_cons, List.mem_map, List.cons.injEq, wilds_succ, List.cons_append,
        lit, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Pat.ctor.injEq] at hr
    · obtain ⟨r', hr', -, rfl⟩ := hr
      exact .inl hr'
    · exact .inr ⟨b', hr.2⟩
    · rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact .inr ⟨true, rfl⟩
    · rcases hr with ⟨⟨-, rfl⟩, -⟩ | ⟨⟨-, rfl⟩, -⟩ <;> exact absurd rfl hne
  units := fun r hr => mem_spec_bool.2 (.inl (h.units _ (by
    simp only [Coverage.units, List.mem_cons, List.mem_map]
    exact .inr (.inr ⟨r, hr, rfl⟩))))
  last := mem_spec_bool.2 (.inl (by have := h.last; rwa [wilds_succ] at this))
  done := by
    rintro rfl
    refine mem_spec_bool.2 (.inr (.inl (h.units _ ?_)))
    cases b <;> simp [Coverage.units, wilds]

/-- A split of the family on a boolean. -/
theorem split_bool (D : Decls) (n : Nat) (τs : List Ty) (rows : List (List Pat)) (rest : List Pat) (b : Bool) :
    split D n .bool τs rows .wild rest (.bool b) =
      (useful D n τs (Coverage.spec (.bool b) 0 rows) rest).rebuild (.bool b) 0 := by
  simp [split, fieldsOf, specHead, wilds]

theorem calls_bool {D : Decls} {n : Nat} {τs : List Ty} {rows : List (List Pat)} {rest : List Pat}
    (he : Coverage.expand rows = rows) (hw : rows.any (·.all Pat.isWild) = false)
    (hh : ∀ b, .bool b ∈ Coverage.heads rows)
    (hno : ∀ b, useful D n τs (Coverage.spec (.bool b) 0 rows) rest = .no) :
    useful D (n + 1) (.bool :: τs) rows (.wild :: rest) = .no ∧
      calls D (n + 1) (.bool :: τs) rows (.wild :: rest) =
        1 + (calls D n τs (Coverage.spec (.bool false) 0 rows) rest +
          calls D n τs (Coverage.spec (.bool true) 0 rows) rest) := by
  have hall : ((ctorsOf D .bool).any fun cs => cs.all fun c => (Coverage.heads rows).contains c.1) = true := by
    simp [ctorsOf, hh]
  constructor
  · rw [useful_cons, he, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, step, Ty.isList, hall]
    simp only [ctorsOf, Option.getD_some, firstYes, split_bool, hno, Answer.rebuild]
  · rw [calls]
    simp only [he, hw, Bool.false_eq_true, ↓reduceIte, Ty.isList, hall]
    simp [ctorsOf, untilYes, split_bool, hno, Answer.rebuild, fieldsOf, specHead, wilds]

/-- On rows of the family the answer is `no`, after a number of calls that doubles with each
column. -/
theorem Fam.calls {D : Decls} : ∀ {n fuel : Nat} {rows : List (List Pat)}, Fam n rows → n + 2 ≤ fuel →
    useful D fuel (List.replicate (n + 1) .bool) rows (wilds (n + 1)) = .no ∧
      2 ^ n ≤ Coverage.calls D fuel (List.replicate (n + 1) .bool) rows (wilds (n + 1))
  | n, fuel + 1, rows, h, hf => by
    have hall : ∀ b, useful D fuel (List.replicate n .bool) (Coverage.spec (.bool b) 0 rows) (wilds n) = .no ∧
        (∀ m, n = m + 1 → 2 ^ m ≤ Coverage.calls D fuel (List.replicate n .bool)
          (Coverage.spec (.bool b) 0 rows) (wilds n)) := by
      intro b
      cases n with
      | zero =>
        refine ⟨?_, fun m hm => nomatch hm⟩
        obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        have hin : [] ∈ Coverage.spec (.bool b) 0 rows := by
          refine mem_spec_bool.2 (.inr (.inl ?_))
          cases b
          · exact h.last
          · exact h.done rfl
        have : (Coverage.expand (Coverage.spec (.bool b) 0 rows)).any (·.all Pat.isWild) = true :=
          List.any_eq_true.2 ⟨[], mem_expand.2 (.inl ⟨rfl, hin⟩), rfl⟩
        rw [show wilds 0 = [] from rfl, show List.replicate 0 Ty.bool = [] from rfl, useful_nil, this]
        rfl
      | succ n =>
        have := (h.spec b).calls (D := D) (fuel := fuel) (by omega)
        exact ⟨this.1, fun m hm => by cases hm; exact this.2⟩
    obtain ⟨hno, hc⟩ := calls_bool (D := D) (n := fuel) (τs := List.replicate n .bool) (rest := wilds n)
      h.expand h.notWild h.heads fun b => (hall b).1
    rw [List.replicate_succ, wilds_succ]
    refine ⟨hno, ?_⟩
    rw [hc]
    cases n with
    | zero => simp
    | succ n =>
      have h₁ := (hall false).2 n rfl
      have h₂ := (hall true).2 n rfl
      rw [Nat.pow_succ]; omega

theorem fam_family {n : Nat} (hn : n ≠ 0) : Fam n (family n) where
  only r hr := by
    rcases List.mem_append.1 hr with hr | hr
    · exact .inl hr
    · exact .inr ⟨false, List.mem_singleton.1 hr⟩
  units r hr := List.mem_append_left _ hr
  last := List.mem_append_right _ (List.mem_singleton.2 rfl)
  done h := absurd h hn

/-- **The check can take a time exponential in the size of a `match`** (patterns.algorithm): on
`2n + 1` arms over `n + 1` booleans, which cover every value, it makes at least `2ⁿ` calls. -/
theorem calls_family (D : Decls) {n fuel : Nat} (hn : n ≠ 0) (hf : n + 2 ≤ fuel) :
    (family n).length = 2 * n + 1 ∧
      useful D fuel (List.replicate (n + 1) .bool) (family n) (wilds (n + 1)) = .no ∧
      2 ^ n ≤ calls D fuel (List.replicate (n + 1) .bool) (family n) (wilds (n + 1)) :=
  ⟨length_family n, (fam_family hn).calls hf⟩

end Stilt.Coverage
