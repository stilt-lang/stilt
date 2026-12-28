import Stilt.Library.Clock.Calendar

/-!
# Dates and times

The methods of `DateTime` (std.date-times), with every operation of the source that can leave
`i64` checked. A time is `Valid` when its fields are in the ranges that `of` takes, and
`count` is the seconds from 1970-01-01T00:00:00Z to it, exact.

A method panics exactly when what it gives doesn't fit: `scaled` keeps every step on the way in
range. `Stilt.Library.Clock.Intervals` has what `plus` and `since` give.
-/

namespace Stilt.Library.Clock

/-- `DateTime`. -/
structure DateTime where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Int
  nanosecond : Int
  deriving DecidableEq, Repr

/-- An `i64` operation. -/
abbrev i64 (n : Int) : Except Panic Int := IntTy.i64.checked n

/-- `days_from_civil(y, m, d)`, with the operations that a year or a field can overflow
checked. `%` of integers takes the sign of its left operand. -/
def days (y m d : Int) : Except Panic Int := do
  let year ← if m ≤ 2 then i64 (y - 1) else pure y
  let era := year / 400
  let yoe := year - (← i64 (era * 400))
  let doy ← i64 ((153 * (← i64 (m + 9)).tmod 12 + 2).tdiv 5 + d)
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + (doy - 1)
  i64 ((← i64 ((← i64 (era * 146097)) + doe)) - 719468)

/-- `scaled(n, unit, rest)`: `n * unit + rest`, for a `rest` below `unit`. -/
def scaledBy (n unit rest : Int) : Except Panic Int :=
  if n < 0 then do i64 ((← i64 ((← i64 ((n + 1) * unit)) + rest)) - unit)
  else do i64 ((← i64 (n * unit)) + rest)

/-- `at(s, ns)`. No operation overflows: the days of an `i64` of seconds are few. -/
def «at» (s ns : Int) : DateTime :=
  let date := civilFromDays (s / 86400)
  let rest := s % 86400
  { year := date.1, month := date.2.1, day := date.2.2, hour := rest / 3600,
    minute := rest % 3600 / 60, second := rest % 60, nanosecond := ns }

/-- `DateTime.from_unix_seconds(s)`. -/
def fromUnixSeconds (s : Int) : DateTime := «at» s 0

/-- `DateTime.from_unix_ms(ms)`. -/
def fromUnixMs (ms : Int) : DateTime := «at» (ms / 1000) (ms % 1000 * 1000000)

/-- `DateTime.of(year, month, day, hour, minute, second)`. -/
def of (year month day hour minute second : Int) : Option DateTime :=
  if month < 1 ∨ month > 12 ∨ day < 1 ∨ day > daysInMonth year month then none
  else if hour < 0 ∨ hour > 23 ∨ minute < 0 ∨ minute > 59 ∨ second < 0 ∨ second > 59 then none
  else some { year, month, day, hour, minute, second, nanosecond := 0 }

namespace DateTime

/-- `t.unix_seconds()`. -/
def unixSeconds (t : DateTime) : Except Panic Int := do
  let day ← days t.year t.month t.day
  let minute ← i64 ((← i64 (t.hour * 3600)) + (← i64 (t.minute * 60)))
  scaledBy day 86400 (← i64 (minute + t.second))

/-- `t.unix_ms()`. -/
def unixMs (t : DateTime) : Except Panic Int := do
  scaledBy (← t.unixSeconds) 1000 (t.nanosecond.tdiv 1000000)

/-- `t.weekday()`. -/
def weekday (t : DateTime) : Except Panic Int := do
  return (← i64 ((← days t.year t.month t.day) + 3)) % 7 + 1

/-- `t.plus(d)`. -/
def plus (t : DateTime) (d : Int) : Except Panic DateTime := do
  let ns ← i64 (t.nanosecond + d % 1000000000)
  let whole ← i64 (d / 1000000000 + ns.tdiv 1000000000)
  return «at» (← i64 ((← t.unixSeconds) + whole)) (ns.tmod 1000000000)

/-- `t.since(earlier)`. The nanoseconds of a time are an `i64`, so that no operation on them
overflows. -/
def since (t earlier : DateTime) : Except Panic Int := do
  let ns := t.nanosecond % 1000000000 - earlier.nanosecond % 1000000000
  let whole := t.nanosecond / 1000000000 - earlier.nanosecond / 1000000000 + ns / 1000000000
  let s ← i64 ((← t.unixSeconds) - (← earlier.unixSeconds))
  scaledBy (← i64 (s + whole)) 1000000000 (ns % 1000000000)

/-- Fields in range: what `of` takes, and nanoseconds below a second. -/
structure Valid (t : DateTime) : Prop where
  date : Clock.Valid t.year t.month t.day
  hour : 0 ≤ t.hour ∧ t.hour ≤ 23
  minute : 0 ≤ t.minute ∧ t.minute ≤ 59
  second : 0 ≤ t.second ∧ t.second ≤ 59
  nanosecond : 0 ≤ t.nanosecond ∧ t.nanosecond ≤ 999999999

/-- The seconds from 1970-01-01T00:00:00Z to a time, rounded down. -/
def count (t : DateTime) : Int :=
  daysFromCivil t.year t.month t.day * 86400 + t.hour * 3600 + t.minute * 60 + t.second

end DateTime

open DateTime

/-- `of` gives the time of its fields and no nanoseconds exactly when they are in range
(std.date-times). -/
theorem of_eq (y m d h mi s : Int) (t : DateTime) :
    of y m d h mi s = some t ↔
      t = { year := y, month := m, day := d, hour := h, minute := mi, second := s,
            nanosecond := 0 } ∧ t.Valid := by
  unfold of
  split
  · rename_i hn
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl ⟨⟨h1, h2⟩, -, -, -, -⟩
    simp only at h1 h2; omega
  · split
    · rename_i hn
      simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl ⟨-, h1, h2, h3, -⟩
      simp only at h1 h2 h3; omega
    · rename_i h1 h2
      simp only [Option.some.injEq]
      refine ⟨?_, fun h => h.1.symm⟩
      rintro rfl
      exact ⟨rfl, ⟨by simp only; omega, by simp only; omega⟩, by simp only; omega,
        by simp only; omega, by simp only; omega, by simp⟩

/-- `at(s, ns)` is a valid time, and the time that `s` seconds and `ns` nanoseconds count to
(std.date-times).

Missing from std.date-times: `DateTime.now()`, which reads the clock. -/
theorem at_spec (s : Int) {ns : Int} (h : 0 ≤ ns ∧ ns ≤ 999999999) :
    («at» s ns).Valid ∧ («at» s ns).count = s := by
  have hc := civilFromDays_spec (s / 86400)
  refine ⟨⟨hc.1, ?_, ?_, ?_, h⟩, ?_⟩
  · simp only [«at»]; omega
  · simp only [«at»]; omega
  · simp only [«at»]; omega
  · simp only [count, «at», hc.2]; omega

/-- Every valid time is the one that its count gives, so the two are inverse. -/
theorem at_count {t : DateTime} (h : t.Valid) : «at» t.count t.nanosecond = t := by
  obtain ⟨y, m, d, hh, mi, s, ns⟩ := t
  obtain ⟨hd, h1, h2, h3, -⟩ := h
  simp only [count] at *
  have e1 : (daysFromCivil y m d * 86400 + hh * 3600 + mi * 60 + s) / 86400 =
      daysFromCivil y m d := by omega
  have e2 : (daysFromCivil y m d * 86400 + hh * 3600 + mi * 60 + s) % 86400 =
      hh * 3600 + mi * 60 + s := by omega
  simp only [«at», e1, e2, civilFromDays_daysFromCivil hd, DateTime.mk.injEq, true_and, and_true]
  omega

/-! ## The panics of a count -/

theorem i64_ok {n : Int} (h : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    i64 n = .ok n := IntTy.checked_ok (i64_contains.2 h)

theorem i64_error {n : Int} (h : ¬ IntTy.i64.Contains n) : i64 n = .error ⟨.overflow, none⟩ :=
  IntTy.checked_error h

/-- `scaledBy` gives its result when it fits in an `i64`, and panics when it doesn't. -/
theorem scaledBy_eq {n unit rest : Int} (hu : unit ≤ 1000000000) (hr : 0 ≤ rest ∧ rest < unit) :
    scaledBy n unit rest = i64 (n * unit + rest) := by
  unfold scaledBy
  split
  · rename_i hn
    have h1 : (n + 1) * unit = n * unit + unit := by rw [Int.add_mul, Int.one_mul]
    have h2 : (n + 1) * unit ≤ 0 * unit :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.zero_mul] at h2
    rw [h1] at h2 ⊢
    generalize n * unit = p at *
    simp only [bind, Except.bind]
    by_cases h : IntTy.i64.Contains (p + unit)
    · have h' := i64_contains.1 h
      rw [i64_ok h']
      simp only []
      rw [i64_ok (by omega)]
      simp only []
      rw [show p + unit + rest - unit = p + rest by omega]
    · rw [i64_error h, i64_error (n := p + rest)]
      intro h'
      rw [i64_contains] at h h'
      omega
  · rename_i hn
    have h2 : 0 ≤ n * unit := Int.mul_nonneg (by omega) (by omega)
    generalize n * unit = p at *
    simp only [bind, Except.bind]
    by_cases h : IntTy.i64.Contains p
    · rw [i64_ok (i64_contains.1 h)]
    · rw [i64_error h, i64_error (n := p + rest)]
      intro h'
      rw [i64_contains] at h h'
      omega

theorem i64_step {n : Int} {f : Int → Except Panic Int} {r : Int}
    (h : f n = .ok r ∨ f n = .error ⟨.overflow, none⟩) :
    (i64 n >>= f) = .ok r ∨ (i64 n >>= f) = .error ⟨.overflow, none⟩ := by
  by_cases hn : IntTy.i64.Contains n
  · rw [i64_ok (i64_contains.1 hn)]; exact h
  · rw [i64_error hn]; exact .inr rfl

theorem days_ok {y m d : Int} (h : Clock.Valid y m d)
    (hy : -20000000000000000 ≤ y ∧ y ≤ 20000000000000000) :
    days y m d = .ok (daysFromCivil y m d) := by
  obtain ⟨hm, hd⟩ := h
  have hd1 := hd.1
  have hd' : d ≤ 31 := by
    have := hd.2; unfold daysInMonth at this; split at this <;> split at this <;> omega
  have hmod : (m + 9).tmod 12 = (m + 9) % 12 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hdiv : (153 * ((m + 9) % 12) + 2).tdiv 5 = (153 * ((m + 9) % 12) + 2) / 5 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  have ok := @i64_ok
  unfold days daysFromCivil
  by_cases hm2 : m ≤ 2
  · have hr : -20000000000000001 ≤ y - 1 ∧ y - 1 ≤ 20000000000000000 := by omega
    simp only [hm2, ↓reduceIte, ok (n := y - 1) (by omega)]
    generalize y - 1 = year at hr ⊢
    simp only [bind, Except.bind]
    rw [ok (n := year / 400 * 400) (by omega), ok (n := m + 9) (by omega)]
    simp only [hmod, hdiv]
    rw [ok (n := _ + d) (by omega), ok (n := year / 400 * 146097) (by omega)]
    simp only []
    rw [ok (by omega)]
    simp only []
    rw [ok (by omega)]
  · have hr : -20000000000000001 ≤ y ∧ y ≤ 20000000000000000 := by omega
    simp only [hm2, ↓reduceIte]
    clear hd
    generalize y = year at hr ⊢
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ok (n := year / 400 * 400) (by omega), ok (n := m + 9) (by omega)]
    simp only [hmod, hdiv]
    rw [ok (n := _ + d) (by omega), ok (n := year / 400 * 146097) (by omega)]
    simp only []
    rw [ok (by omega)]
    simp only []
    rw [ok (by omega)]

/-- The days of a date, or a panic with `overflow` for a year far enough from 1970. -/
theorem days_or {y m d : Int} (h : Clock.Valid y m d) :
    days y m d = .ok (daysFromCivil y m d) ∨ days y m d = .error ⟨.overflow, none⟩ := by
  obtain ⟨hm, hd⟩ := h
  have hd1 := hd.1
  have hmod : (m + 9).tmod 12 = (m + 9) % 12 := Int.tmod_eq_emod_of_nonneg (by omega)
  have hdiv : (153 * ((m + 9) % 12) + 2).tdiv 5 = (153 * ((m + 9) % 12) + 2) / 5 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  have last : ∀ n : Int, i64 n = .ok n ∨ i64 n = .error ⟨.overflow, none⟩ := fun n => by
    by_cases hn : IntTy.i64.Contains n
    · exact .inl (i64_ok (i64_contains.1 hn))
    · exact .inr (i64_error hn)
  have rest : ∀ (year : Int) (r : Except Panic Int), r = (do
      let era := year / 400
      let yoe := year - (← i64 (era * 400))
      let doy ← i64 ((153 * (← i64 (m + 9)).tmod 12 + 2).tdiv 5 + d)
      let doe := yoe * 365 + yoe / 4 - yoe / 100 + (doy - 1)
      i64 ((← i64 ((← i64 (era * 146097)) + doe)) - 719468)) →
      r = .ok (year / 400 * 146097 + ((year - year / 400 * 400) * 365 +
          (year - year / 400 * 400) / 4 - (year - year / 400 * 400) / 100 +
          ((153 * ((m + 9) % 12) + 2) / 5 + d - 1)) - 719468) ∨ r = .error ⟨.overflow, none⟩ := by
    rintro year r rfl
    refine i64_step (i64_step ?_)
    rw [hmod, hdiv]
    exact i64_step (i64_step (i64_step (last _)))
  unfold days daysFromCivil
  by_cases hm2 : m ≤ 2
  · simp only [hm2, ↓reduceIte]
    exact i64_step (rest (y - 1) _ rfl)
  · simp only [hm2, ↓reduceIte]
    exact rest y _ rfl

/-- The year of an `i64` of seconds is small. -/
theorem year_bound {t : DateTime} (h : t.Valid)
    (hc : -9223372036854775808 ≤ t.count ∧ t.count ≤ 9223372036854775807) :
    -20000000000000000 ≤ t.year ∧ t.year ≤ 20000000000000000 := by
  obtain ⟨hd, h1, h2, h3, -⟩ := h
  have hy := day_of_year hd
  have he := daysFromCivil_eq t.year t.month t.day
  simp only [count] at hc
  have hs : ∀ y : Int, yearStart y ≥ 365 * y - 1 ∧ yearStart y ≤ 366 * y + 1 ∨ y < 0 ∧
      yearStart y ≤ 365 * y + 1 ∧ yearStart y ≥ 366 * y - 1 := by
    intro y; simp only [yearStart]; omega
  have ha := hs (if t.month ≤ 2 then t.year - 1 else t.year)
  have hb := hs ((if t.month ≤ 2 then t.year - 1 else t.year) + 1)
  have hr : t.year - 1 ≤ (if t.month ≤ 2 then t.year - 1 else t.year) ∧
      (if t.month ≤ 2 then t.year - 1 else t.year) ≤ t.year := by split <;> omega
  generalize (if t.month ≤ 2 then t.year - 1 else t.year) = year at *
  omega

/-- `unix_seconds()` is the seconds from 1970-01-01T00:00:00Z to the time, rounded down, and
panics with `overflow` exactly when they don't fit in an `i64` (std.date-times). -/
theorem unixSeconds_eq {t : DateTime} (h : t.Valid) : t.unixSeconds = i64 t.count := by
  have hd := days_or h.date
  have hy := fun hc => year_bound h hc
  have hk := fun hy => days_ok h.date hy
  obtain ⟨-, h1, h2, h3, -⟩ := h
  have hs : ∀ day : Int, days t.year t.month t.day = .ok day →
      t.unixSeconds = i64 (day * 86400 + (t.hour * 3600 + t.minute * 60 + t.second)) := by
    intro day hday
    unfold unixSeconds
    rw [hday, i64_ok (n := t.hour * 3600) (by omega), i64_ok (n := t.minute * 60) (by omega)]
    simp only [bind, Except.bind]
    rw [i64_ok (by omega)]
    simp only []
    rw [i64_ok (by omega)]
    exact scaledBy_eq (by omega) (by omega)
  have he : daysFromCivil t.year t.month t.day * 86400 +
      (t.hour * 3600 + t.minute * 60 + t.second) = t.count := by simp only [count]; omega
  by_cases hc : IntTy.i64.Contains t.count
  · rw [hs _ (hk (hy (i64_contains.1 hc))), he]
  · rcases hd with hd | hd
    · rw [hs _ hd, he]
    · rw [i64_error hc]; unfold unixSeconds; rw [hd]; rfl

/-- `from_unix_seconds(s).unix_seconds()` is `s`, for every `i64` (std.date-times). -/
theorem unixSeconds_fromUnixSeconds {s : Int} (hs : IntTy.i64.Contains s) :
    (fromUnixSeconds s).unixSeconds = .ok s := by
  have := at_spec s (ns := 0) (by omega)
  unfold fromUnixSeconds
  rw [unixSeconds_eq this.1, this.2, i64_ok (i64_contains.1 hs)]

/-- `unix_ms()` is the milliseconds from 1970-01-01T00:00:00Z to the time, rounded down, and
panics with `overflow` exactly when they don't fit in an `i64` (std.date-times). -/
theorem unixMs_eq {t : DateTime} (h : t.Valid) :
    t.unixMs = i64 ((t.count * 1000000000 + t.nanosecond) / 1000000) := by
  have hn := h.nanosecond
  unfold unixMs
  rw [unixSeconds_eq h, Int.tdiv_eq_ediv_of_nonneg hn.1]
  have he : (t.count * 1000000000 + t.nanosecond) / 1000000 =
      t.count * 1000 + t.nanosecond / 1000000 := by omega
  rw [he]
  by_cases hc : IntTy.i64.Contains t.count
  · rw [i64_ok (i64_contains.1 hc)]
    exact scaledBy_eq (by omega) (by omega)
  · rw [i64_error hc, i64_error]
    · rfl
    · intro h'; rw [i64_contains] at hc h'; omega

/-- `from_unix_ms(ms).unix_ms()` is `ms`, for every `i64` (std.date-times). -/
theorem unixMs_fromUnixMs {ms : Int} (h : IntTy.i64.Contains ms) :
    (fromUnixMs ms).unixMs = .ok ms := by
  have hs := at_spec (ms / 1000) (ns := ms % 1000 * 1000000) (by omega)
  have hn : (fromUnixMs ms).nanosecond = ms % 1000 * 1000000 := rfl
  have hc : (fromUnixMs ms).count = ms / 1000 := hs.2
  have hu : (fromUnixMs ms).unixMs =
      i64 (((fromUnixMs ms).count * 1000000000 + (fromUnixMs ms).nanosecond) / 1000000) :=
    unixMs_eq hs.1
  rw [hu, hn, hc, show (ms / 1000 * 1000000000 + ms % 1000 * 1000000) / 1000000 = ms by
    omega, i64_ok (i64_contains.1 h)]

/-! ## The day of the week -/

/-- 1970-01-01 was a Thursday, and each day is followed by the next of the week, Monday after
Sunday (std.date-times). -/
theorem weekday_spec {t : DateTime} (h : t.Valid)
    (hy : -20000000000000000 ≤ t.year ∧ t.year ≤ 20000000000000000) :
    t.weekday = .ok ((daysFromCivil t.year t.month t.day + 3) % 7 + 1) := by
  have hb : -9000000000000000000 ≤ daysFromCivil t.year t.month t.day ∧
      daysFromCivil t.year t.month t.day ≤ 9000000000000000000 := by
    have h1 := day_of_year h.date
    have he := daysFromCivil_eq t.year t.month t.day
    have hr : t.year - 1 ≤ (if t.month ≤ 2 then t.year - 1 else t.year) ∧
        (if t.month ≤ 2 then t.year - 1 else t.year) ≤ t.year := by split <;> omega
    generalize (if t.month ≤ 2 then t.year - 1 else t.year) = year at *
    simp only [yearStart] at *
    omega
  unfold weekday
  rw [days_ok h.date hy]
  simp only [bind, Except.bind]
  rw [i64, IntTy.checked_ok (i64_contains.2 (by omega))]; rfl

theorem weekday_next (y m d : Int) (h : Clock.Valid y m d) :
    (daysFromCivil 1970 1 1 + 3) % 7 + 1 = 4 ∧
    (daysFromCivil (next y m d).1 (next y m d).2.1 (next y m d).2.2 + 3) % 7 + 1 =
      ((daysFromCivil y m d + 3) % 7 + 1) % 7 + 1 := by
  rw [daysFromCivil_next h, epoch]; omega

end Stilt.Library.Clock
