import Stilt.Library.Base

/-!
# The calendar

`std.clock` counts days by Howard Hinnant's two functions, in eras of 400 years that start on
March 1. `next` is the calendar itself: the day after a date, by the lengths of the months.
`daysFromCivil` counts 0 on 1970-01-01 and one more from each day to the next, which makes it
the number of days since then, and `civilFromDays` is its inverse (std.date-times).

The arithmetic is on integers: what an `i64` can't hold is `Times.lean`'s.
-/

namespace Stilt.Library.Clock

/-- `is_leap(y)`. -/
def isLeap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- `days_in_month(y, m)`. -/
def daysInMonth (y m : Int) : Int :=
  if m = 2 then if isLeap y then 29 else 28
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- `days_from_civil(y, m, d)`. -/
def daysFromCivil (y m d : Int) : Int :=
  let year := if m ≤ 2 then y - 1 else y
  let era := year / 400
  let yoe := year - era * 400
  let doy := (153 * ((m + 9) % 12) + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- `civil_from_days(z)`. -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let days := z + 719468
  let era := days / 146097
  let doe := days - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- A date of the Gregorian calendar, extended to every year. -/
structure Valid (y m d : Int) : Prop where
  month : 1 ≤ m ∧ m ≤ 12
  day : 1 ≤ d ∧ d ≤ daysInMonth y m

/-- The day after a date. -/
def next (y m d : Int) : Int × Int × Int :=
  if d < daysInMonth y m then (y, m, d + 1)
  else if m < 12 then (y, m + 1, 1)
  else (y + 1, 1, 1)

theorem isLeap_iff (y : Int) :
    isLeap y = true ↔ y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0) := by
  simp [isLeap]

theorem month_cases {m : Int} (h : 1 ≤ m ∧ m ≤ 12) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
      m = 11 ∨ m = 12 := by omega

theorem next_valid {y m d : Int} (h : Valid y m d) :
    Valid (next y m d).1 (next y m d).2.1 (next y m d).2.2 := by
  obtain ⟨hm, hd⟩ := h
  unfold next
  have pos : ∀ y m : Int, 1 ≤ daysInMonth y m := by
    intro y m; unfold daysInMonth; split <;> split <;> omega
  split
  · exact ⟨hm, by simp only; omega⟩
  · split
    · exact ⟨by simp only; omega, by have := pos y (m + 1); simp only; omega⟩
    · exact ⟨by simp, by have := pos (y + 1) 1; simp only; omega⟩

/-- 1970-01-01 is day 0. -/
theorem epoch : daysFromCivil 1970 1 1 = 0 := by decide

/-- Each day is one more than the day before it. -/
theorem daysFromCivil_next {y m d : Int} (h : Valid y m d) :
    daysFromCivil (next y m d).1 (next y m d).2.1 (next y m d).2.2 = daysFromCivil y m d + 1 := by
  obtain ⟨hm, hd⟩ := h
  unfold next
  split
  · simp only [daysFromCivil]; omega
  · rename_i hlast
    have hd : d = daysInMonth y m := by omega
    subst hd
    have hl := isLeap_iff y
    rcases month_cases hm with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [daysInMonth, daysFromCivil] <;> simp <;>
      (try cases hy : isLeap y <;> simp [hy] at hl ⊢) <;> omega

/-- 365 times the year of the era that the day `doe` is in, and a part of a year. -/
def scaled (doe : Int) : Int := doe - doe / 1460 + doe / 36524 - doe / 146096

theorem scaled_le {a b : Int} (h : a ≤ b) : scaled a ≤ scaled b := by
  have step : ∀ (n : Nat) (a : Int), scaled a ≤ scaled (a + n) := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      have := ih a
      have : scaled (a + n) ≤ scaled (a + n + 1) := by simp only [scaled]; omega
      rw [Int.natCast_add, ← Int.add_assoc]
      exact Int.le_trans (ih a) this
  have := step (b - a).toNat a
  rwa [show a + ((b - a).toNat : Int) = b by omega] at this

/-- The last day of the year `yoe` of an era, from its first. -/
def lastDay (yoe : Int) : Int :=
  if (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ (yoe + 1) % 400 = 0) then 365 else 364

/-- The days of an era before its year `yoe`. -/
def firstDay (yoe : Int) : Int := 365 * yoe + yoe / 4 - yoe / 100

/-- The first and the last day of each of the 400 years of an era are in it. -/
theorem ends : ∀ n < 400, scaled (firstDay (n : Nat)) / 365 = (n : Int) ∧
    scaled (firstDay (n : Nat) + lastDay (n : Nat)) / 365 = (n : Int) := by
  decide +kernel

/-- The year `yoe + 1` starts the day after the last of `yoe`. -/
theorem firstDay_succ {yoe : Int} (h : 0 ≤ yoe ∧ yoe < 399) :
    firstDay (yoe + 1) = firstDay yoe + lastDay yoe + 1 := by
  have h4 : (yoe + 1) / 4 = yoe / 4 + if (yoe + 1) % 4 = 0 then 1 else 0 := by split <;> omega
  have h100 : (yoe + 1) / 100 = yoe / 100 + if (yoe + 1) % 100 = 0 then 1 else 0 := by
    split <;> omega
  have h400 : (yoe + 1) % 400 ≠ 0 := by omega
  simp only [firstDay, lastDay, h4, h100, h400, or_false]
  by_cases a : (yoe + 1) % 4 = 0 <;> by_cases b : (yoe + 1) % 100 = 0 <;> simp [a, b] <;> omega

theorem year_of_era {doe : Int} (h0 : 0 ≤ doe) (h1 : doe < 146097) :
    0 ≤ scaled doe / 365 ∧ scaled doe / 365 < 400 ∧ 0 ≤ doe - firstDay (scaled doe / 365) ∧
      doe - firstDay (scaled doe / 365) ≤ lastDay (scaled doe / 365) := by
  have lo : 0 ≤ scaled doe := scaled_le h0
  have hi : scaled doe ≤ scaled 146096 := scaled_le (by omega)
  have hi' : scaled 146096 = 145999 := by decide
  have hy0 : 0 ≤ scaled doe / 365 := by omega
  have hy1 : scaled doe / 365 < 400 := by omega
  generalize hy : scaled doe / 365 = y at *
  refine ⟨hy0, hy1, ?_, ?_⟩
  · by_cases h : y = 0
    · subst h; simp only [firstDay]; omega
    · by_cases hlt : doe < firstDay y
      · have he := (ends (y - 1).toNat (by omega)).2
        rw [show ((y - 1).toNat : Int) = y - 1 by omega] at he
        have hs := firstDay_succ (yoe := y - 1) (by omega)
        rw [Int.sub_add_cancel] at hs
        have : doe ≤ firstDay (y - 1) + lastDay (y - 1) := by omega
        have := scaled_le this
        omega
      · omega
  · by_cases h : y = 399
    · subst h; simp only [firstDay, lastDay]; omega
    · by_cases hlt : firstDay y + lastDay y < doe
      · have he := (ends (y + 1).toNat (by omega)).1
        rw [show ((y + 1).toNat : Int) = y + 1 by omega] at he
        have hs := firstDay_succ (yoe := y) (by omega)
        have : firstDay (y + 1) ≤ doe := by omega
        have := scaled_le this
        omega
      · omega

/-- The date of a day of a year that starts in March, `doy` from 0. -/
theorem date_of_day {era yoe doy : Int} (hy : 0 ≤ yoe ∧ yoe < 400) (h0 : 0 ≤ doy)
    (h1 : doy ≤ lastDay yoe) :
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
    Valid y m d ∧ daysFromCivil y m d =
      era * 146097 + firstDay yoe + doy - 719468 := by
  have hl := isLeap_iff (yoe + era * 400 + 1)
  unfold lastDay at h1
  have h366 : doy ≤ 365 := by split at h1 <;> omega
  simp only []
  generalize hmp : (5 * doy + 2) / 153 = mp
  have : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨ mp = 6 ∨ mp = 7 ∨ mp = 8 ∨
      mp = 9 ∨ mp = 10 ∨ mp = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨⟨by simp, ?_⟩, ?_⟩ <;>
    simp only [daysInMonth, daysFromCivil, firstDay] <;> simp <;>
    (try (cases hc : isLeap (yoe + era * 400 + 1) <;> simp [hc] at hl ⊢)) <;>
    (try split at h1) <;> omega

/-- `civil_from_days` gives a date of the calendar, and `days_from_civil` counts back to its
day. -/
theorem civilFromDays_spec (z : Int) :
    Valid (civilFromDays z).1 (civilFromDays z).2.1 (civilFromDays z).2.2 ∧
      daysFromCivil (civilFromDays z).1 (civilFromDays z).2.1 (civilFromDays z).2.2 = z := by
  have h0 : 0 ≤ z + 719468 - (z + 719468) / 146097 * 146097 := by omega
  have h1 : z + 719468 - (z + 719468) / 146097 * 146097 < 146097 := by omega
  obtain ⟨hy0, hy1, hd0, hd1⟩ := year_of_era h0 h1
  have := date_of_day (era := (z + 719468) / 146097) ⟨hy0, hy1⟩ hd0 hd1
  refine ⟨this.1, this.2.trans ?_⟩
  omega

/-! ## Order -/

/-- The days before March 1 of the year `y`, from a fixed day. -/
def yearStart (y : Int) : Int := 365 * y + y / 4 - y / 100 + y / 400

theorem daysFromCivil_eq (y m d : Int) :
    daysFromCivil y m d = yearStart (if m ≤ 2 then y - 1 else y) +
      (153 * ((m + 9) % 12) + 2) / 5 + d - 1 - 719468 := by
  simp only [daysFromCivil, yearStart]
  generalize (if m ≤ 2 then y - 1 else y) = year
  omega

/-- A day of a year that starts in March comes before the next one starts. -/
theorem day_of_year {y m d : Int} (h : Valid y m d) :
    0 ≤ (153 * ((m + 9) % 12) + 2) / 5 + d - 1 ∧
      yearStart (if m ≤ 2 then y - 1 else y) + (153 * ((m + 9) % 12) + 2) / 5 + d - 1 <
        yearStart ((if m ≤ 2 then y - 1 else y) + 1) := by
  obtain ⟨hm, hd⟩ := h
  have hl := isLeap_iff y
  rcases month_cases hm with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [daysInMonth, yearStart] at hd ⊢ <;> simp at hd ⊢ <;>
    (try cases hy : isLeap y <;> simp [hy] at hl hd) <;> omega

theorem yearStart_le {y y' : Int} (h : y ≤ y') : yearStart y ≤ yearStart y' := by
  simp only [yearStart]; omega

/-- `(y, m, d)` comes before `(y', m', d')` in the structural order of their records. -/
def Before (y m d y' m' d' : Int) : Prop := y < y' ∨ y = y' ∧ (m < m' ∨ m = m' ∧ d < d')

/-- An earlier date in the order of the fields is an earlier day, so dates order
chronologically. -/
theorem daysFromCivil_lt {y m d y' m' d' : Int} (h : Valid y m d) (h' : Valid y' m' d')
    (hb : Before y m d y' m' d') : daysFromCivil y m d < daysFromCivil y' m' d' := by
  have hy := day_of_year h
  have hy' := day_of_year h'
  rw [daysFromCivil_eq, daysFromCivil_eq]
  obtain ⟨hm, hd⟩ := h
  obtain ⟨hm', hd'⟩ := h'
  by_cases hyear : (if m ≤ 2 then y - 1 else y) < if m' ≤ 2 then y' - 1 else y'
  · have := yearStart_le (y := (if m ≤ 2 then y - 1 else y) + 1)
      (y' := if m' ≤ 2 then y' - 1 else y') hyear
    omega
  · have he : (if m ≤ 2 then y - 1 else y) = if m' ≤ 2 then y' - 1 else y' := by
      unfold Before at hb
      by_cases h1 : m ≤ 2 <;> by_cases h2 : m' ≤ 2 <;>
        simp only [h1, h2, ↓reduceIte] at hyear ⊢ <;> omega
    rw [← he]
    have hmp : (m + 9) % 12 < (m' + 9) % 12 ∨ m = m' ∧ d < d' := by
      unfold Before at hb
      by_cases h1 : m ≤ 2 <;> by_cases h2 : m' ≤ 2 <;>
        simp only [h1, h2, ↓reduceIte] at he <;> omega
    rcases hmp with hmp | ⟨rfl, hdd⟩
    · have hlen : (153 * ((m + 9) % 12) + 2) / 5 + d ≤ (153 * ((m + 9) % 12 + 1) + 2) / 5 := by
        clear hy hy' he hb hyear hd'
        have h12 : (m' + 9) % 12 < 12 := by omega
        rcases month_cases hm with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp only [daysInMonth] at hd <;> simp at hd ⊢ <;>
          (try cases hl : isLeap y <;> simp [hl] at hd) <;> omega
      omega
    · omega

theorem daysFromCivil_inj {y m d y' m' d' : Int} (h : Valid y m d) (h' : Valid y' m' d')
    (he : daysFromCivil y m d = daysFromCivil y' m' d') : y = y' ∧ m = m' ∧ d = d' := by
  have h1 := fun hb => daysFromCivil_lt h h' hb
  have h2 := fun hb => daysFromCivil_lt h' h hb
  unfold Before at h1 h2
  omega

/-- `civil_from_days` gives back the date whose day `days_from_civil` counts. -/
theorem civilFromDays_daysFromCivil {y m d : Int} (h : Valid y m d) :
    civilFromDays (daysFromCivil y m d) = (y, m, d) := by
  have hs := civilFromDays_spec (daysFromCivil y m d)
  have := daysFromCivil_inj hs.1 h hs.2
  exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

end Stilt.Library.Clock
