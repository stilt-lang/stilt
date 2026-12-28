import Stilt.Library.Clock.Times

/-!
# The time between two times

What `plus` and `since` give, and that times are ordered chronologically (std.date-times). Both
panic exactly when what they give doesn't fit, or when the seconds from 1970 to one of the times
don't.
-/

namespace Stilt.Library.Clock

open DateTime

/-! ## `plus` and `since` -/

/-- The nanoseconds from 1970-01-01T00:00:00Z to a time, exact. -/
def DateTime.nanoseconds (t : DateTime) : Int := t.count * 1000000000 + t.nanosecond

/-- `plus(d)` is the time `d` nanoseconds later, and panics with `overflow` exactly when the
seconds from 1970 to the time or to the result don't fit in an `i64` (std.date-times). -/
theorem plus_eq {t : DateTime} (h : t.Valid) {d : Int} (hd : IntTy.i64.Contains d) :
    t.plus d =
      if IntTy.i64.Contains t.count ∧
          IntTy.i64.Contains ((t.nanoseconds + d) / 1000000000) then
        .ok («at» ((t.nanoseconds + d) / 1000000000) ((t.nanoseconds + d) % 1000000000))
      else .error ⟨.overflow, none⟩ := by
  have hn := h.nanosecond
  rw [i64_contains] at hd
  unfold DateTime.plus nanoseconds
  rw [unixSeconds_eq h, i64_ok (n := _ + _ % _) (by omega)]
  simp only [bind, Except.bind]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega),
    i64_ok (n := d / _ + _) (by omega)]
  simp only []
  have e1 : (t.count * 1000000000 + t.nanosecond + d) / 1000000000 =
      t.count + (d / 1000000000 + (t.nanosecond + d % 1000000000) / 1000000000) := by omega
  have e2 : (t.count * 1000000000 + t.nanosecond + d) % 1000000000 =
      (t.nanosecond + d % 1000000000) % 1000000000 := by omega
  rw [e1, e2]
  by_cases h1 : IntTy.i64.Contains t.count
  · rw [i64_ok (i64_contains.1 h1)]
    simp only []
    by_cases h2 : IntTy.i64.Contains
        (t.count + (d / 1000000000 + (t.nanosecond + d % 1000000000) / 1000000000))
    · rw [ite_eq_left ⟨h1, h2⟩, i64_ok (i64_contains.1 h2)]; rfl
    · rw [ite_eq_right fun h => h2 h.2, i64_error h2]
  · rw [ite_eq_right fun h => h1 h.1, i64_error h1]

/-- `plus_eq` for the time `ns` nanoseconds after `s` seconds. -/
theorem at_plus {s ns d : Int} (h : 0 ≤ ns ∧ ns ≤ 999999999) (hd : IntTy.i64.Contains d) :
    («at» s ns).plus d =
      if IntTy.i64.Contains s ∧ IntTy.i64.Contains ((s * 1000000000 + ns + d) / 1000000000) then
        .ok («at» ((s * 1000000000 + ns + d) / 1000000000) ((s * 1000000000 + ns + d) % 1000000000))
      else .error ⟨.overflow, none⟩ := by
  have hs := at_spec s h
  have hp := plus_eq hs.1 hd
  rw [nanoseconds, hs.2] at hp
  exact hp

/-- `since(earlier)` is the nanoseconds between the two times, and panics with `overflow`
exactly when they don't fit in an `i64`, or the seconds from 1970 to one of the times don't
(std.date-times). -/
theorem since_eq {t u : DateTime} (h : t.Valid) (h' : u.Valid) :
    t.since u =
      if IntTy.i64.Contains t.count ∧ IntTy.i64.Contains u.count ∧
          IntTy.i64.Contains (t.nanoseconds - u.nanoseconds) then
        .ok (t.nanoseconds - u.nanoseconds)
      else .error ⟨.overflow, none⟩ := by
  have hn := h.nanosecond
  have hn' := h'.nanosecond
  unfold DateTime.since nanoseconds
  rw [unixSeconds_eq h, unixSeconds_eq h']
  generalize t.count = s at *
  generalize u.count = s' at *
  generalize t.nanosecond = a at *
  generalize u.nanosecond = b at *
  have e1 : a / 1000000000 = 0 ∧ b / 1000000000 = 0 ∧ a % 1000000000 = a ∧ b % 1000000000 = b := by
    omega
  rw [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2]
  simp only [bind, Except.bind]
  by_cases h1 : IntTy.i64.Contains s
  · rw [i64_ok (i64_contains.1 h1)]
    simp only []
    by_cases h2 : IntTy.i64.Contains s'
    · rw [i64_ok (i64_contains.1 h2)]
      simp only []
      have hbound : (a - b) / 1000000000 = 0 ∨ (a - b) / 1000000000 = -1 := by omega
      have e2 : s * 1000000000 + a - (s' * 1000000000 + b) =
          (s - s' + (0 - 0 + (a - b) / 1000000000)) * 1000000000 + (a - b) % 1000000000 := by omega
      rw [e2]
      by_cases h3 : IntTy.i64.Contains (s - s')
      · rw [i64_ok (i64_contains.1 h3)]
        simp only []
        by_cases h4 : IntTy.i64.Contains (s - s' + (0 - 0 + (a - b) / 1000000000))
        · rw [i64_ok (i64_contains.1 h4)]
          simp only []
          rw [scaledBy_eq (by omega) (by omega)]
          split
          · rename_i hc; exact i64_ok (i64_contains.1 hc.2.2)
          · rename_i hc; exact i64_error fun h5 => hc ⟨h1, h2, h5⟩
        · rw [i64_error h4, ite_eq_right]
          rintro ⟨-, -, h5⟩
          rw [i64_contains] at h4 h5; omega
      · rw [i64_error h3, ite_eq_right]
        rintro ⟨-, -, h5⟩
        rw [i64_contains] at h3 h5; omega
    · rw [i64_error h2, ite_eq_right fun h => h2 h.2.1]
  · rw [i64_error h1, ite_eq_right fun h => h1 h.1]

/-- A duration that fits, though the seconds between the two times alone don't as nanoseconds. -/
example : (fromUnixMs 200).since (fromUnixSeconds 9223372037) = .ok (-9223372036800000000) := by
  decide

/-- The first day of an `i64` of seconds starts before the first of them. -/
example : (fromUnixSeconds (-9223372036854775808)).unixSeconds = .ok (-9223372036854775808) := by
  decide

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
