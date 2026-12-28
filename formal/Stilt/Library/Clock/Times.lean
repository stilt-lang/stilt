import Stilt.Library.Clock.Calendar

/-!
# Dates and times

The methods of `DateTime` (std.date-times), with every operation of the source that can leave
`i64` checked. A time is `Valid` when its fields are in the ranges that `of` takes, and
`count` is the seconds from 1970-01-01T00:00:00Z to it, exact.

Some of these methods panic where the paragraph names no panic: `unix_seconds` for a time
within a day of the first that an `i64` counts, whose day starts before it
(`unixSeconds_at`), and `unix_ms` alike.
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
  let day ← i64 ((← days t.year t.month t.day) * 86400)
  let hour ← i64 (day + (← i64 (t.hour * 3600)))
  let minute ← i64 (hour + (← i64 (t.minute * 60)))
  i64 (minute + t.second)

/-- `t.unix_ms()`. -/
def unixMs (t : DateTime) : Except Panic Int := do
  i64 ((← i64 ((← t.unixSeconds) * 1000)) + t.nanosecond.tdiv 1000000)

/-- `t.weekday()`. -/
def weekday (t : DateTime) : Except Panic Int := do
  return (← i64 ((← days t.year t.month t.day) + 3)) % 7 + 1

/-- `t.plus(d)`. -/
def plus (t : DateTime) (d : Int) : Except Panic DateTime := do
  let ns ← i64 (t.nanosecond + d % 1000000000)
  let s ← i64 ((← t.unixSeconds) + d / 1000000000)
  return «at» (← i64 (s + ns.tdiv 1000000000)) (ns.tmod 1000000000)

/-- `t.since(earlier)`. -/
def since (t earlier : DateTime) : Except Panic Int := do
  let s ← i64 ((← t.unixSeconds) - (← earlier.unixSeconds))
  let ns ← i64 ((← i64 (s * 1000000000)) + t.nanosecond)
  i64 (ns - earlier.nanosecond)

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
  have ok : ∀ n : Int, -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 → i64 n = .ok n :=
    fun n hn => IntTy.checked_ok (i64_contains.2 hn)
  unfold days daysFromCivil
  by_cases hm2 : m ≤ 2
  · have hr : -20000000000000001 ≤ y - 1 ∧ y - 1 ≤ 20000000000000000 := by omega
    simp only [hm2, ↓reduceIte, ok (y - 1) (by omega)]
    generalize y - 1 = year at hr ⊢
    simp only [bind, Except.bind]
    rw [ok (year / 400 * 400) (by omega), ok (m + 9) (by omega)]
    simp only [hmod, hdiv]
    rw [ok (_ + d) (by omega), ok (year / 400 * 146097) (by omega)]
    simp only []
    rw [ok _ (by omega)]
    simp only []
    rw [ok _ (by omega)]
  · have hr : -20000000000000001 ≤ y ∧ y ≤ 20000000000000000 := by omega
    simp only [hm2, ↓reduceIte]
    clear hd
    generalize y = year at hr ⊢
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ok (year / 400 * 400) (by omega), ok (m + 9) (by omega)]
    simp only [hmod, hdiv]
    rw [ok (_ + d) (by omega), ok (year / 400 * 146097) (by omega)]
    simp only []
    rw [ok _ (by omega)]
    simp only []
    rw [ok _ (by omega)]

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

/-- The seconds of a time count back to it, for every time whose count is an `i64` and whose day
starts at one. On the first day that an `i64` of seconds reaches, whose start it doesn't,
`unix_seconds()` panics with `overflow` though its result fits (std.date-times). -/
theorem unixSeconds_eq {t : DateTime} (h : t.Valid) (hc : IntTy.i64.Contains t.count) :
    t.unixSeconds = if IntTy.i64.Contains (t.count / 86400 * 86400) then .ok t.count
      else .error ⟨.overflow, none⟩ := by
  have hy := year_bound h (i64_contains.1 hc)
  have hday : t.count / 86400 = daysFromCivil t.year t.month t.day := by
    obtain ⟨-, h1, h2, h3, -⟩ := h; simp only [count]; omega
  rw [hday]
  unfold unixSeconds
  rw [days_ok h.date hy]
  obtain ⟨-, h1, h2, h3, -⟩ := h
  rw [i64_contains] at hc
  simp only [bind, Except.bind]
  by_cases hd : IntTy.i64.Contains (daysFromCivil t.year t.month t.day * 86400)
  · rw [ite_eq_left hd]
    rw [i64_contains] at hd
    simp only [count] at hc ⊢
    have ok : ∀ n : Int, -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 → i64 n = .ok n :=
      fun n hn => IntTy.checked_ok (i64_contains.2 hn)
    rw [ok _ hd, ok (t.hour * 3600) (by omega), ok (t.minute * 60) (by omega)]
    simp only []
    rw [ok _ (by omega)]
    simp only []
    rw [ok _ (by omega)]
    simp only []
    rw [ok _ (by omega)]
  · have he : i64 (daysFromCivil t.year t.month t.day * 86400) = .error ⟨.overflow, none⟩ :=
      IntTy.checked_error hd
    rw [ite_eq_right hd, he]

/-- `from_unix_seconds(s).unix_seconds()` is `s`, but on that first day. -/
theorem unixSeconds_at {s ns : Int} (hs : IntTy.i64.Contains s) (h : 0 ≤ ns ∧ ns ≤ 999999999) :
    («at» s ns).unixSeconds = if IntTy.i64.Contains (s / 86400 * 86400) then .ok s
      else .error ⟨.overflow, none⟩ := by
  have := at_spec s h
  rw [unixSeconds_eq this.1 (by rw [this.2]; exact hs), this.2]

/-- The program of the counterexample: `DateTime.from_unix_seconds(i64.MIN).unix_seconds()`. -/
example : (fromUnixSeconds (-9223372036854775808)).unixSeconds = .error ⟨.overflow, none⟩ := by
  decide

/-- `from_unix_ms(ms).unix_ms()` is `ms`, but in the first second that an `i64` of milliseconds
reaches (std.date-times). -/
theorem unixMs_fromUnixMs {ms : Int} (h : IntTy.i64.Contains ms) :
    (fromUnixMs ms).unixMs = if IntTy.i64.Contains (ms / 1000 * 1000) then .ok ms
      else .error ⟨.overflow, none⟩ := by
  rw [i64_contains] at h
  unfold unixMs fromUnixMs
  rw [unixSeconds_at (i64_contains.2 (by omega)) (by omega),
    ite_eq_left (i64_contains.2 (by omega))]
  have hn : («at» (ms / 1000) (ms % 1000 * 1000000)).nanosecond.tdiv 1000000 = ms % 1000 := by
    show (ms % 1000 * 1000000).tdiv 1000000 = _
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  simp only [bind, Except.bind, hn]
  by_cases hm : IntTy.i64.Contains (ms / 1000 * 1000)
  · rw [ite_eq_left hm, i64, IntTy.checked_ok hm]
    simp only []
    rw [i64, IntTy.checked_ok (i64_contains.2 (by omega))]
    congr 1; omega
  · rw [ite_eq_right hm, i64, IntTy.checked_error hm]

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

/-! ## `plus` and `since` -/

/-- `plus(d)` is the time `d` nanoseconds later, and panics with `overflow` exactly when a count
of seconds, on the way or at the end, isn't an `i64` (std.date-times). -/
theorem plus_eq {s ns d : Int} (hs : IntTy.i64.Contains s) (h : 0 ≤ ns ∧ ns ≤ 999999999)
    (hd : IntTy.i64.Contains (s / 86400 * 86400)) :
    («at» s ns).plus d =
      if IntTy.i64.Contains (s + d / 1000000000) ∧
          IntTy.i64.Contains (s + d / 1000000000 + (ns + d % 1000000000) / 1000000000) then
        .ok («at» ((s * 1000000000 + ns + d) / 1000000000) ((s * 1000000000 + ns + d) % 1000000000))
      else .error ⟨.overflow, none⟩ := by
  unfold DateTime.plus
  rw [unixSeconds_at hs h, ite_eq_left hd]
  have hn : («at» s ns).nanosecond = ns := rfl
  rw [hn, i64, IntTy.checked_ok (i64_contains.2 (by omega))]
  simp only [bind, Except.bind]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
  by_cases h1 : IntTy.i64.Contains (s + d / 1000000000)
  · rw [i64, IntTy.checked_ok h1]
    simp only []
    by_cases h2 : IntTy.i64.Contains (s + d / 1000000000 + (ns + d % 1000000000) / 1000000000)
    · rw [ite_eq_left ⟨h1, h2⟩, i64, IntTy.checked_ok h2]
      have e1 : (s * 1000000000 + ns + d) / 1000000000 =
          s + d / 1000000000 + (ns + d % 1000000000) / 1000000000 := by omega
      have e2 : (s * 1000000000 + ns + d) % 1000000000 = (ns + d % 1000000000) % 1000000000 := by
        omega
      rw [e1, e2]; rfl
    · rw [ite_eq_right fun h => h2 h.2, i64, IntTy.checked_error h2]
  · rw [ite_eq_right fun h => h1 h.1, i64, IntTy.checked_error h1]

/-- `since(earlier)` is the nanoseconds between the two times. It panics with `overflow` when
the seconds between them, as nanoseconds, aren't an `i64`, even where the nanoseconds of the two
times bring the duration back in range (std.date-times). -/
theorem since_eq {s ns s' ns' : Int} (hs : IntTy.i64.Contains s) (h : 0 ≤ ns ∧ ns ≤ 999999999)
    (hd : IntTy.i64.Contains (s / 86400 * 86400)) (hs' : IntTy.i64.Contains s')
    (h' : 0 ≤ ns' ∧ ns' ≤ 999999999) (hd' : IntTy.i64.Contains (s' / 86400 * 86400)) :
    («at» s ns).since («at» s' ns') =
      if IntTy.i64.Contains ((s - s') * 1000000000) ∧
          IntTy.i64.Contains ((s - s') * 1000000000 + ns) ∧
          IntTy.i64.Contains ((s - s') * 1000000000 + ns - ns') then
        .ok ((s * 1000000000 + ns) - (s' * 1000000000 + ns'))
      else .error ⟨.overflow, none⟩ := by
  unfold DateTime.since
  rw [unixSeconds_at hs h, ite_eq_left hd, unixSeconds_at hs' h', ite_eq_left hd']
  have hn : («at» s ns).nanosecond = ns ∧ («at» s' ns').nanosecond = ns' := ⟨rfl, rfl⟩
  rw [hn.1, hn.2]
  simp only [bind, Except.bind]
  by_cases h1 : IntTy.i64.Contains ((s - s') * 1000000000)
  · have h0 : IntTy.i64.Contains (s - s') := by rw [i64_contains] at h1 ⊢; omega
    rw [i64, IntTy.checked_ok h0]
    simp only []
    rw [i64, IntTy.checked_ok h1]
    simp only []
    by_cases h2 : IntTy.i64.Contains ((s - s') * 1000000000 + ns)
    · rw [i64, IntTy.checked_ok h2]
      simp only []
      by_cases h3 : IntTy.i64.Contains ((s - s') * 1000000000 + ns - ns')
      · rw [ite_eq_left ⟨h1, h2, h3⟩, i64, IntTy.checked_ok h3]
        congr 1; omega
      · rw [ite_eq_right fun h => h3 h.2.2, i64, IntTy.checked_error h3]
    · rw [ite_eq_right fun h => h2 h.2.1, i64, IntTy.checked_error h2]
  · rw [ite_eq_right fun h => h1 h.1]
    by_cases h0 : IntTy.i64.Contains (s - s')
    · rw [i64, IntTy.checked_ok h0]
      simp only []
      rw [i64, IntTy.checked_error h1]
    · rw [i64, IntTy.checked_error h0]

/-- The program of the counterexample:
`from_unix_ms(200).since(from_unix_seconds(9223372037))` panics, though the duration, of
-9223372036.8 seconds, is an `i64` of nanoseconds. -/
example : (fromUnixMs 200).since (fromUnixSeconds 9223372037) = .error ⟨.overflow, none⟩ ∧
    IntTy.i64.Contains (200000000 - 9223372037 * 1000000000) := by decide

/-! ## Chronological order -/

/-- The structural order of two records: the first field that differs decides. -/
def DateTime.Before (t u : DateTime) : Prop :=
  Clock.Before t.year t.month t.day u.year u.month u.day ∨
    (t.year = u.year ∧ t.month = u.month ∧ t.day = u.day) ∧
      (t.hour < u.hour ∨ t.hour = u.hour ∧ (t.minute < u.minute ∨ t.minute = u.minute ∧
        (t.second < u.second ∨ t.second = u.second ∧ t.nanosecond < u.nanosecond)))

/-- Times whose fields are in range order chronologically (std.date-times). -/
theorem before_iff {t u : DateTime} (ht : t.Valid) (hu : u.Valid) :
    t.Before u ↔ t.count * 1000000000 + t.nanosecond < u.count * 1000000000 + u.nanosecond := by
  have mono : ∀ {t u : DateTime}, t.Valid → u.Valid → t.Before u →
      t.count * 1000000000 + t.nanosecond < u.count * 1000000000 + u.nanosecond := by
    intro t u ht hu hb
    obtain ⟨htd, h1, h2, h3, h4⟩ := ht
    obtain ⟨hud, h1', h2', h3', h4'⟩ := hu
    rcases hb with hb | ⟨⟨hy, hm, hd⟩, hb⟩
    · have := daysFromCivil_lt htd hud hb
      simp only [count]; omega
    · simp only [count, hy, hm, hd]; omega
  refine ⟨mono ht hu, fun hlt => ?_⟩
  have back := mono hu ht
  by_cases h : t.Before u
  · exact h
  · by_cases h' : u.Before t
    · have := back h'; omega
    · exfalso
      unfold DateTime.Before Clock.Before at h h'
      have e : t.year = u.year ∧ t.month = u.month ∧ t.day = u.day ∧ t.hour = u.hour ∧
          t.minute = u.minute ∧ t.second = u.second ∧ t.nanosecond = u.nanosecond := by omega
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
      simp only [count, e1, e2, e3, e4, e5, e6, e7] at hlt; omega

end Stilt.Library.Clock
