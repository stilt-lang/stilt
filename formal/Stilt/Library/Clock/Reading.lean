import Stilt.Library.Clock.Times
import Stilt.Library.Loops
import Stilt.Library.Text

/-!
# The parts of an RFC 3339 time

`number`, `fraction` and `zone` of `std.clock` read the bytes of a text from an offset on. Each
is described here by the bytes that it accepts: `Digits`, `Fraction` and `Zone`
(std.rfc-3339).
-/

namespace Stilt.Library.Clock

/-- An ASCII digit. -/
def IsDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57

instance (c : Nat) : Decidable (IsDigit c) := by unfold IsDigit; infer_instance

/-- The number that digits write. -/
def value (ds : List Nat) : Int := ds.foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) 0

/-- `n` ASCII digits. -/
structure Digits (n : Nat) (ds : List Nat) : Prop where
  length : ds.length = n
  digits : ∀ c ∈ ds, IsDigit c

/-- `number(b, at, n)`. -/
def number (b : List Nat) (at' n : Nat) : Option Int := do
  let mut value : Int := 0
  for i in List.range' at' n do
    let digit ← b[i]?
    if digit < 48 ∨ digit > 57 then failure
    value := value * 10 + digit - 48
  return value

/-- The `loop` of `fraction`: the nanoseconds, the count of digits and the offset it leaves. -/
def fractionLoop (b : List Nat) (at' : Nat) (ns : Int) (digits : Nat) : Int × Nat × Nat :=
  match _h : b[at']? with
  | none => (ns, digits, at')
  | some digit =>
    if digit < 48 ∨ digit > 57 then (ns, digits, at')
    else fractionLoop b (at' + 1) (if digits < 9 then ns * 10 + digit - 48 else ns) (digits + 1)
termination_by b.length - at'
decreasing_by
  have := (List.getElem?_eq_some_iff.1 _h).1
  omega

/-- `fraction(b, i)`. -/
def fraction (b : List Nat) (i : Nat) : Option (Int × Nat) := do
  if b[i]? ≠ some 46 then return (0, i)
  let r := fractionLoop b (i + 1) 0 0
  if r.2.1 = 0 then failure
  let mut ns := r.1
  for _ in List.range (9 - r.2.1) do
    ns := ns * 10
  return (ns, r.2.2)

/-- `zone(b, i)`. -/
def zone (b : List Nat) (i : Nat) : Option (Int × Nat) := do
  let sign ← b[i]?
  if sign = 90 ∨ sign = 122 then return (0, i + 1)
  if sign ≠ 43 ∧ sign ≠ 45 then failure
  if b[i + 3]? ≠ some 58 then failure
  let hours ← number b (i + 1) 2
  let minutes ← number b (i + 4) 2
  if hours > 23 ∨ minutes > 59 then failure
  let seconds := (hours * 60 + minutes) * 60
  return (if sign = 45 then 0 - seconds else seconds, i + 6)

/-! ## Bytes at an offset -/

theorem at_iff {b : List Nat} {i c : Nat} : b[i]? = some c ↔ b.drop i = c :: b.drop (i + 1) := by
  constructor
  · intro h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact List.drop_eq_getElem_cons hi
  · intro h
    have := List.getElem?_drop (xs := b) (i := i) (j := 0)
    rw [h] at this; simpa using this.symm

theorem drop_of_append {b ds r : List Nat} {i n : Nat} (h : b.drop i = ds ++ r)
    (hl : ds.length = n) : b.drop (i + n) = r := by
  rw [← List.drop_drop, h, ← hl, List.drop_left]

theorem value_nonneg {ds : List Nat} (h : ∀ c ∈ ds, IsDigit c) :
    0 ≤ value ds ∧ value ds < 10 ^ ds.length := by
  have loop : ∀ (ds : List Nat) (v : Int) (k : Nat), (∀ c ∈ ds, IsDigit c) → 0 ≤ v → v < 10 ^ k →
      0 ≤ ds.foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) v ∧
        ds.foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) v < 10 ^ (k + ds.length) := by
    intro ds
    induction ds with
    | nil => intro v k _ h0 h1; exact ⟨h0, h1⟩
    | cons d ds ih =>
      intro v k h h0 h1
      have hd := h d (by simp)
      unfold IsDigit at hd
      have := ih (v * 10 + d - 48) (k + 1) (fun c hc => h c (by simp [hc])) (by omega)
        (by rw [Int.pow_succ]; omega)
      rw [List.foldl_cons, List.length_cons, show k + (ds.length + 1) = k + 1 + ds.length by omega]
      exact this
  have := loop ds 0 0 h (Int.le_refl 0) (by decide)
  rwa [Nat.zero_add] at this

/-- `number(b, at, n)` reads `n` digits, and nothing else. -/
theorem number_iff {b : List Nat} {i n : Nat} {v : Int} :
    number b i n = some v ↔
      ∃ ds, Digits n ds ∧ v = value ds ∧ b.drop i = ds ++ b.drop (i + n) := by
  have loop : ∀ (f : Nat → Int → Option (ForInStep Int)),
      (∀ i s, f i s = (b[i]?).bind fun d =>
        if IsDigit d then some (.yield (s * 10 + d - 48)) else none) →
      ∀ (n i : Nat) (s v : Int), forIn (List.range' i n) s f = some v ↔
        ∃ ds, Digits n ds ∧ v = ds.foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) s ∧
          b.drop i = ds ++ b.drop (i + n) := by
    intro f hf n
    induction n with
    | zero =>
      intro i s v
      constructor
      · intro h; cases h; exact ⟨[], ⟨rfl, by simp⟩, rfl, rfl⟩
      · rintro ⟨ds, ⟨hl, -⟩, rfl, -⟩
        obtain rfl := List.length_eq_zero_iff.1 hl; rfl
    | succ n ih =>
      intro i s v
      rw [List.range'_succ, List.forIn_cons, hf]
      constructor
      · intro h
        cases hb : b[i]? with
        | none => rw [hb] at h; cases h
        | some d =>
          rw [hb] at h
          by_cases hd : IsDigit d
          · simp only [Option.bind_some, hd, ↓reduceIte, Option.bind_eq_bind] at h
            obtain ⟨ds, ⟨hl, hds⟩, rfl, hr⟩ := (ih _ _ _).1 h
            refine ⟨d :: ds, ⟨by simp [hl], ?_⟩, rfl, ?_⟩
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · exact hd
              · exact hds c hc
            · rw [at_iff.1 hb, hr, show i + 1 + n = i + (n + 1) by omega]; rfl
          · simp only [Option.bind_some, hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_none] at h
            cases h
      · rintro ⟨ds, ⟨hl, hds⟩, rfl, hr⟩
        cases ds with
        | nil => simp at hl
        | cons d ds =>
          have hd := hds d (by simp)
          have h1 : b.drop (i + 1) = ds ++ b.drop (i + (n + 1)) :=
            drop_of_append (ds := [d]) (by simpa using hr) rfl
          have hb : b[i]? = some d := at_iff.2 (by rw [h1, hr]; rfl)
          rw [hb]
          simp only [Option.bind_some, hd, ↓reduceIte, Option.bind_eq_bind]
          refine (ih _ _ _).2 ⟨ds, ⟨by simpa using hl, fun c hc => hds c (by simp [hc])⟩, rfl, ?_⟩
          rw [h1, show i + 1 + n = i + (n + 1) by omega]
  unfold number value
  rw [bind_pure]
  refine loop _ (fun i s => ?_) n i 0 v
  cases b[i]? with
  | none => rfl
  | some d =>
    by_cases hd : IsDigit d
    · simp only [Option.bind_some, hd, ↓reduceIte]
      unfold IsDigit at hd
      have : ¬ (d < 48 ∨ d > 57) := by omega
      simp only [Option.bind_eq_bind, Option.bind_some, this, ↓reduceIte]; rfl
    · simp only [Option.bind_some, hd, ↓reduceIte]
      unfold IsDigit at hd
      have : d < 48 ∨ d > 57 := by omega
      simp only [Option.bind_eq_bind, Option.bind_some, this, ↓reduceIte]; rfl

/-! ## A fraction of a second -/

/-- The nanoseconds of a fraction's digits, of which the first nine count. -/
def nanos (ds : List Nat) : Int := value (ds.take 9) * 10 ^ (9 - ds.length)

/-- The bytes of a fraction, and its nanoseconds: none, or a `.` and at least one digit. -/
def Fraction (text : List Nat) (ns : Int) : Prop :=
  text = [] ∧ ns = 0 ∨
    ∃ ds, ds ≠ [] ∧ (∀ c ∈ ds, IsDigit c) ∧ text = 46 :: ds ∧ ns = nanos ds

theorem nanos_bound {ds : List Nat} (h : ∀ c ∈ ds, IsDigit c) (hn : ds ≠ []) :
    0 ≤ nanos ds ∧ nanos ds ≤ 999999999 := by
  have hv := value_nonneg (ds := ds.take 9) fun c hc => h c (List.mem_of_mem_take hc)
  have hl := List.length_pos_iff.2 hn
  unfold nanos
  generalize value (ds.take 9) = v at *
  rw [List.length_take] at hv
  have hk : ∀ k, k < 9 → 0 ≤ v → v < 10 ^ (9 - k) → 0 ≤ v * 10 ^ k ∧ v * 10 ^ k ≤ 999999999 := by
    intro k hk h0 h1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1 ⊢ <;> omega
  exact hk _ (by omega) hv.1 (by rw [show 9 - (9 - ds.length) = min 9 ds.length by omega]; exact hv.2)

theorem Fraction.bound {text : List Nat} {ns : Int} (h : Fraction text ns) :
    0 ≤ ns ∧ ns ≤ 999999999 := by
  rcases h with ⟨-, rfl⟩ | ⟨ds, h1, h2, -, rfl⟩
  · omega
  · exact nanos_bound h2 h1

/-- The loop takes every digit from its offset, and none after them. -/
theorem fractionLoop_eq {b ds r : List Nat} {i : Nat} (hb : b.drop i = ds ++ r)
    (hd : ∀ c ∈ ds, IsDigit c) (hr : ∀ c ∈ r.head?, ¬ IsDigit c) (ns : Int) (k : Nat) :
    fractionLoop b i ns k =
      ((ds.take (9 - k)).foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) ns, k + ds.length, i + ds.length) := by
  induction ds generalizing i ns k with
  | nil =>
    rw [fractionLoop]
    have hh : b[i]? = r.head? := by
      have := List.getElem?_drop (xs := b) (i := i) (j := 0)
      rw [hb, List.nil_append] at this
      rw [List.head?_eq_getElem?, this, Nat.add_zero]
    split
    · simp
    · rename_i d h
      have := hr d (by rw [← hh, h]; rfl)
      unfold IsDigit at this
      rw [ite_eq_left (by omega)]; simp
  | cons d ds ih =>
    have h1 : b.drop (i + 1) = ds ++ r := drop_of_append (ds := [d]) (by simpa using hb) rfl
    have h0 : b[i]? = some d := at_iff.2 (by rw [h1, hb]; rfl)
    have hd0 := hd d (by simp)
    unfold IsDigit at hd0
    rw [fractionLoop]
    split
    · rename_i h; rw [h0] at h; cases h
    · rename_i d' h
      rw [h0] at h; cases h
      rw [ite_eq_right (by omega), ih h1 fun c hc => hd c (by simp [hc])]
      by_cases h9 : k < 9
      · rw [ite_eq_left h9, show 9 - k = 9 - (k + 1) + 1 by omega, List.take_succ_cons,
          List.foldl_cons, List.length_cons]
        simp only [Prod.mk.injEq, true_and]; omega
      · rw [ite_eq_right h9, show 9 - k = 0 by omega, show 9 - (k + 1) = 0 by omega]
        simp only [List.take_zero, List.foldl_nil, List.length_cons, Prod.mk.injEq, true_and]; omega

/-- A list is its first digits and what comes after them. -/
theorem split_digits (l : List Nat) :
    ∃ ds r, l = ds ++ r ∧ (∀ c ∈ ds, IsDigit c) ∧ ∀ c ∈ r.head?, ¬ IsDigit c := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons c l ih =>
    by_cases hc : IsDigit c
    · obtain ⟨ds, r, rfl, h1, h2⟩ := ih
      exact ⟨c :: ds, r, rfl, by simpa [hc] using h1, h2⟩
    · exact ⟨[], c :: l, rfl, by simp, by simpa using hc⟩

/-- `fraction(b, i)` reads a fraction that is there, or nothing, and fails on a `.` without a
digit. -/
theorem fraction_iff {b : List Nat} {i j : Nat} {ns : Int} :
    fraction b i = some (ns, j) ↔
      ∃ text r, b.drop i = text ++ r ∧ Fraction text ns ∧ j = i + text.length ∧
        (text = [] → r.head? ≠ some 46) ∧ (text ≠ [] → ∀ c ∈ r.head?, ¬ IsDigit c) := by
  have pad : ∀ (n : Nat) (s : Int), (List.range n).foldl (fun s _ => s * 10) s = s * 10 ^ n := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Int.pow_succ,
        Int.mul_assoc]
  have hh : b[i]? = (b.drop i).head? := by
    rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  by_cases h46 : b[i]? = some 46
  · obtain ⟨ds, r, hs, hd, hr⟩ := split_digits (b.drop (i + 1))
    have hb := at_iff.1 h46
    rw [hs] at hb
    have hrun : fraction b i = if ds.length = 0 then none else some (nanos ds, i + 1 + ds.length) := by
      unfold fraction
      rw [ite_eq_right (not_not_intro h46), fractionLoop_eq hs hd hr]
      simp only [Nat.zero_add]
      by_cases h0 : ds.length = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
        rw [Stilt.Library.forIn_fold (m := Option) (fun s _ => pure (s * 10)) (by intro x s; rfl)]
        simp only [List.foldlM_pure, pad, nanos, value, Nat.sub_zero]; rfl
    rw [hrun]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i h0
        cases h
        exact ⟨46 :: ds, r, hb, .inr ⟨ds, fun h => h0 (by simp [h]), hd, rfl, rfl⟩,
          by simp only [List.length_cons]; omega, by simp, fun _ => hr⟩
    · rintro ⟨text, r', hb', hf, rfl, h1, h2⟩
      rw [hb] at hb'
      rcases hf with ⟨rfl, rfl⟩ | ⟨ds', hn, hd', rfl, rfl⟩
      · rw [List.nil_append] at hb'
        exact absurd (by rw [← hb']; rfl) (h1 rfl)
      · simp only [List.cons_append, List.cons.injEq, true_and] at hb'
        have : ds = ds' := by
          clear hs hb hrun hn h1
          induction ds generalizing ds' with
          | nil =>
            cases ds' with
            | nil => rfl
            | cons c ds' =>
              rw [List.nil_append] at hb'
              exact absurd (hd' c List.mem_cons_self) (hr c (by rw [hb']; rfl))
          | cons c ds ih =>
            cases ds' with
            | nil =>
              rw [List.nil_append] at hb'
              exact absurd (hd c List.mem_cons_self) (h2 (by simp) c (by rw [← hb']; rfl))
            | cons c' ds' =>
              simp only [List.cons_append, List.cons.injEq] at hb'
              rw [hb'.1, ih (fun c hc => hd c (List.mem_cons_of_mem _ hc)) ds'
                (fun c hc => hd' c (List.mem_cons_of_mem _ hc)) (fun _ => h2 (by simp)) hb'.2]
        subst this
        rw [ite_eq_right fun h => hn (List.length_eq_zero_iff.1 h)]
        simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · have hrun : fraction b i = some (0, i) := by
      unfold fraction; rw [ite_eq_left h46]; rfl
    rw [hrun]
    constructor
    · intro h; cases h
      exact ⟨[], b.drop i, rfl, .inl ⟨rfl, rfl⟩, rfl, fun _ => by rw [← hh]; exact h46, by simp⟩
    · rintro ⟨text, r, hb, hf, rfl, h1, h2⟩
      rcases hf with ⟨rfl, rfl⟩ | ⟨ds, -, -, rfl, -⟩
      · rfl
      · rw [hh, hb] at h46; exact absurd rfl h46

/-! ## An offset from UTC -/

/-- The bytes of a zone, and its offset from UTC in seconds. -/
def Zone (text : List Nat) (offset : Int) : Prop :=
  (text = [90] ∨ text = [122]) ∧ offset = 0 ∨
    ∃ sign h mi, (sign = 43 ∨ sign = 45) ∧ Digits 2 h ∧ Digits 2 mi ∧ value h ≤ 23 ∧
      value mi ≤ 59 ∧ text = sign :: h ++ 58 :: mi ∧
      offset = if sign = 45 then 0 - (value h * 60 + value mi) * 60
        else (value h * 60 + value mi) * 60

theorem Zone.bound {text : List Nat} {offset : Int} (h : Zone text offset) :
    -86340 ≤ offset ∧ offset ≤ 86340 := by
  rcases h with ⟨-, rfl⟩ | ⟨sign, h, mi, -, hh, hm, h1, h2, -, rfl⟩
  · omega
  · have := (value_nonneg hh.digits).1
    have := (value_nonneg hm.digits).1
    split <;> omega

/-- `zone(b, i)` reads a zone, and nothing else. -/
theorem zone_iff {b : List Nat} {i j : Nat} {offset : Int} :
    zone b i = some (offset, j) ↔
      ∃ text, b.drop i = text ++ b.drop j ∧ Zone text offset ∧ j = i + text.length := by
  constructor
  · intro h
    unfold zone at h
    cases hs : b[i]? with
    | none => rw [hs] at h; cases h
    | some sign =>
      rw [hs] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      have h0 := at_iff.1 hs
      by_cases hz : sign = 90 ∨ sign = 122
      · rw [ite_eq_left hz] at h; cases h
        exact ⟨[sign], h0, .inl ⟨by rcases hz with rfl | rfl <;> simp, rfl⟩, rfl⟩
      · rw [ite_eq_right hz] at h
        by_cases hpm : sign ≠ 43 ∧ sign ≠ 45
        · rw [ite_eq_left hpm] at h; cases h
        · rw [ite_eq_right hpm] at h
          by_cases hc : b[i + 3]? ≠ some 58
          · simp only [Option.pure_def] at h
            rw [ite_eq_left hc] at h; cases h
          · simp only [Option.pure_def] at h
            rw [ite_eq_right hc] at h
            have hc := at_iff.1 (Decidable.not_not.1 hc)
            cases hh : number b (i + 1) 2 with
            | none => rw [hh] at h; cases h
            | some hours =>
              cases hm : number b (i + 4) 2 with
              | none => rw [hh, hm] at h; cases h
              | some minutes =>
                rw [hh, hm] at h
                simp only [Option.bind_some] at h
                by_cases hr : hours > 23 ∨ minutes > 59
                · rw [ite_eq_left hr] at h; cases h
                · rw [ite_eq_right hr] at h
                  cases h
                  obtain ⟨ds, h1, rfl, h2⟩ := number_iff.1 hh
                  obtain ⟨ds', h3, rfl, h4⟩ := number_iff.1 hm
                  refine ⟨sign :: ds ++ 58 :: ds', ?_, .inr ⟨sign, ds, ds', by omega, h1, h3,
                    by omega, by omega, rfl, rfl⟩, ?_⟩
                  · rw [h0, h2, show i + 1 + 2 = i + 3 by omega, hc,
                      show i + 3 + 1 = i + 4 by omega, h4, show i + 4 + 2 = i + 6 by omega]
                    simp
                  · simp [h1.length, h3.length]
  · rintro ⟨text, hb, hz, rfl⟩
    rcases hz with ⟨hz, rfl⟩ | ⟨sign, h, mi, hs, hh, hm, h1, h2, rfl, rfl⟩
    · have : ∃ c, (c = 90 ∨ c = 122) ∧ text = [c] := by
        rcases hz with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      obtain ⟨c, hc, rfl⟩ := this
      have h0 : b[i]? = some c := at_iff.2 hb
      simp only [zone, h0, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_left hc]; rfl
    · have hl : (sign :: h ++ 58 :: mi).length = 6 := by simp [hh.length, hm.length]
      rw [hl] at hb ⊢
      rw [List.cons_append, List.cons_append] at hb
      have e1 : b.drop (i + 1) = h ++ 58 :: mi ++ b.drop (i + 6) :=
        drop_of_append (ds := [sign]) hb rfl
      rw [List.append_assoc] at e1
      have e3 : b.drop (i + 1 + 2) = 58 :: mi ++ b.drop (i + 6) :=
        drop_of_append e1 hh.length
      have e4 : b.drop (i + 1 + 2 + 1) = mi ++ b.drop (i + 6) :=
        drop_of_append (ds := [58]) e3 rfl
      have h0 : b[i]? = some sign := at_iff.2 (by rw [e1, hb, List.append_assoc])
      have h3 : b[i + 3]? = some 58 := at_iff.2 (by rw [e4]; exact e3)
      have n1 : number b (i + 1) 2 = some (value h) :=
        number_iff.2 ⟨h, hh, rfl, by rw [e3]; exact e1⟩
      have n2 : number b (i + 4) 2 = some (value mi) :=
        number_iff.2 ⟨mi, hm, rfl, e4⟩
      simp only [zone, h0, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [Option.pure_def, Option.bind_some, h3, n1, n2, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [ite_eq_right (by omega)]

end Stilt.Library.Clock
