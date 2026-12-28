import Stilt.Library.Text

/-!
# Durations and instants

A `Duration` and an `Instant` are records of one `i64`, `ns`, so each is an integer here
(std.durations, std.instants). Reading the clock and waiting are natives: `sleep` is modeled
by what it asks of `sleep_ms`.
-/

namespace Stilt.Library.Clock

open Text

/-- `Duration.from_us(n)`. -/
def fromUs (n : Int) : Except Panic Int := IntTy.i64.checked (n * 1000)

/-- `Duration.from_ms(n)`. -/
def fromMs (n : Int) : Except Panic Int := IntTy.i64.checked (n * 1000000)

/-- `Duration.from_seconds(n)`. -/
def fromSeconds (n : Int) : Except Panic Int := IntTy.i64.checked (n * 1000000000)

/-- `Duration.from_minutes(n)`. -/
def fromMinutes (n : Int) : Except Panic Int := do fromSeconds (← IntTy.i64.checked (n * 60))

/-- `Duration.from_hours(n)`. -/
def fromHours (n : Int) : Except Panic Int := do fromSeconds (← IntTy.i64.checked (n * 3600))

/-- `d.whole_ms()`. -/
def wholeMs (ns : Int) : Int := ns.tdiv 1000000

/-- `d.whole_seconds()`. -/
def wholeSeconds (ns : Int) : Int := ns.tdiv 1000000000

/-- `plus(other)` and `minus(other)` of a duration, and `plus(d)` and `since(earlier)` of an
instant. -/
def plus (ns other : Int) : Except Panic Int := IntTy.i64.checked (ns + other)

def minus (ns other : Int) : Except Panic Int := IntTy.i64.checked (ns - other)

/-- The milliseconds that `clock.sleep(d)` asks of `sleep_ms`. -/
def sleepMs (ns : Int) : Int :=
  let ms := ns.tdiv 1000000
  if ns.tmod 1000000 > 0 then ms + 1 else ms

/-- A unit's constructor: `n` of a unit of `size` nanoseconds. -/
def Unit (make : Int → Except Panic Int) (size : Int) : Prop :=
  ∀ n, make n = if IntTy.i64.Contains (n * size) then .ok (n * size) else .error ⟨.overflow, none⟩

/-- Each constructor gives `n` of its unit, and panics with `overflow` exactly when that isn't
an `i64` of nanoseconds. The two whose source multiplies twice lose nothing by it: a product
that overflows on the way overflows at the end (std.durations). -/
theorem units : Unit fromUs 1000 ∧ Unit fromMs 1000000 ∧ Unit fromSeconds 1000000000 ∧
    Unit fromMinutes 60000000000 ∧ Unit fromHours 3600000000000 := by
  have twice : ∀ k : Int, 0 < k → Unit (fun n => do fromSeconds (← IntTy.i64.checked (n * k)))
      (k * 1000000000) := by
    intro k hk n
    have ha : n * (k * 1000000000) = n * k * 1000000000 := (Int.mul_assoc _ _ _).symm
    rw [ha]
    by_cases h : IntTy.i64.Contains (n * k)
    · simp only [IntTy.checked_ok h]; rfl
    · rw [ite_eq_right]
      · simp only [IntTy.checked_error h]; rfl
      · rw [i64_contains] at h ⊢; omega
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, twice 60 (by decide), twice 3600 (by decide)⟩

/-- `plus` and `minus` give the sum and the difference, and panic with `overflow` exactly when
it isn't an `i64` of nanoseconds (std.durations). -/
theorem plus_panics (a b : Int) (p : Panic) :
    (plus a b = .error p ↔ ¬ IntTy.i64.Contains (a + b) ∧ p = ⟨.overflow, none⟩) ∧
    (minus a b = .error p ↔ ¬ IntTy.i64.Contains (a - b) ∧ p = ⟨.overflow, none⟩) := by
  constructor <;> (simp only [plus, minus, IntTy.checked]; split <;> simp_all [eq_comm])

/-- `whole_ms()` and `whole_seconds()` round toward zero: the whole units are no further from
zero than the duration, on its side, and one more would be (std.durations). -/
theorem whole (ns : Int) :
    (0 ≤ ns → wholeMs ns * 1000000 ≤ ns ∧ ns < (wholeMs ns + 1) * 1000000) ∧
    (ns ≤ 0 → ns ≤ wholeMs ns * 1000000 ∧ (wholeMs ns - 1) * 1000000 < ns) ∧
    (0 ≤ ns → wholeSeconds ns * 1000000000 ≤ ns ∧ ns < (wholeSeconds ns + 1) * 1000000000) ∧
    (ns ≤ 0 → ns ≤ wholeSeconds ns * 1000000000 ∧ (wholeSeconds ns - 1) * 1000000000 < ns) := by
  have neg : ∀ k : Int, (-ns).tdiv k = -(ns.tdiv k) := fun k => Int.neg_tdiv ns k
  simp only [wholeMs, wholeSeconds]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg h]; omega
  · have := neg 1000000; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at this; omega
  · rw [Int.tdiv_eq_ediv_of_nonneg h]; omega
  · have := neg 1000000000; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at this; omega

/-- `sleep(d)` asks for the least number of milliseconds that is at least `d`, which is positive
exactly when `d` is, so that it returns at once otherwise (std.instants).

Missing from std.instants: `now` and `elapsed`, which read the clock, and that a sleep waits. -/
theorem sleep_rounds (ns : Int) :
    ns ≤ sleepMs ns * 1000000 ∧ (sleepMs ns - 1) * 1000000 < ns ∧ (0 < sleepMs ns ↔ 0 < ns) := by
  unfold sleepMs
  by_cases h : 0 ≤ ns
  · rw [Int.tdiv_eq_ediv_of_nonneg h, Int.tmod_eq_emod_of_nonneg h]
    simp only []
    split <;> omega
  · have hd := Int.neg_tdiv ns 1000000
    have hm := Int.neg_tmod ns 1000000
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hd
    rw [Int.tmod_eq_emod_of_nonneg (by omega)] at hm
    simp only []
    split <;> omega

/-! ## `Show` -/

/-- The `Show` of a duration of `ns` nanoseconds. -/
def «show» (ns : Int) : List Char :=
  let size := ns.natAbs
  let sign := if ns < 0 then ['-'] else []
  if size ≥ 1000000000 then sign ++ decimal size 1000000000 9 ++ ['s']
  else if size ≥ 1000000 then sign ++ decimal size 1000000 6 ++ ['m', 's']
  else if size ≥ 1000 then sign ++ decimal size 1000 3 ++ ['µ', 's']
  else sign ++ digits size ++ ['n', 's']

/-- The source computes the length's absolute value as a `u64`, `(0 -% n).wrap_to_u64()` below
zero, which is exact for every `i64`, `i64.MIN` among them. -/
theorem size_exact {ns : Int} (h : IntTy.i64.Contains ns) :
    IntTy.u64.wrap (if ns < 0 then IntTy.u64.wrap (IntTy.i64.wrap (0 - ns)) else ns) =
      ns.natAbs := by
  have u : ∀ n, IntTy.u64.wrap n = n % 18446744073709551616 := by
    intro n
    simp only [IntTy.wrap, IntTy.ofBits, IntTy.toBits, IntTy.signed, IntTy.bits,
      BitVec.toNat_ofInt, Bool.false_eq_true, ↓reduceIte]
    omega
  have i : ∀ n, IntTy.i64.wrap n = n.bmod 18446744073709551616 := by
    intro n
    simp only [IntTy.wrap, IntTy.ofBits, IntTy.toBits, IntTy.signed, IntTy.bits,
      BitVec.toInt_ofInt, ↓reduceIte]
  have hmin : IntTy.i64.min = -9223372036854775808 := by decide
  have hmax : IntTy.i64.max = 9223372036854775807 := by decide
  obtain ⟨h1, h2⟩ := h
  rw [hmin] at h1; rw [hmax] at h2
  simp only [u, i, Int.bmod]
  split
  · split <;> omega
  · omega

/-- The units, from the largest, and their nanoseconds. -/
def unitSizes : List (Nat × List Char) :=
  [(1000000000, ['s']), (1000000, ['m', 's']), (1000, ['µ', 's']), (1, ['n', 's'])]

/-- A duration shows as a `-` when it is negative, then its length as a decimal without trailing
zeros of the largest unit that it reaches, then the unit's name; one below a nanosecond, a zero,
shows in `ns` (std.durations).

Missing from std.durations: `seconds()`, and the structural impls. -/
theorem show_writes (ns : Int) :
    ∃ size unit text, (size, unit) ∈ unitSizes ∧
      «show» ns = (if ns < 0 then ['-'] else []) ++ text ++ unit ∧
      Writes text ns.natAbs size ∧
      (size ≤ ns.natAbs ∨ size = 1) ∧
      ∀ s ∈ unitSizes, s.1 ≤ ns.natAbs → s.1 ≤ size := by
  unfold «show»
  simp only []
  split
  · exact ⟨_, _, _, by simp [unitSizes], rfl, decimal_writes _ (width := 9) (by decide),
      .inl (by omega), by simp [unitSizes]⟩
  · split
    · exact ⟨_, _, _, by simp [unitSizes], rfl, decimal_writes _ (width := 6) (by decide),
        .inl (by omega), by simp [unitSizes]; omega⟩
    · split
      · exact ⟨_, _, _, by simp [unitSizes], rfl, decimal_writes _ (width := 3) (by decide),
          .inl (by omega), by simp [unitSizes]; omega⟩
      · refine ⟨1, ['n', 's'], digits ns.natAbs, by simp [unitSizes], rfl, ⟨digits ns.natAbs, [],
          fun c hc => isDigit_digits hc, by simp, by simp, by simp, ?_⟩, .inr rfl,
          by simp [unitSizes]; omega⟩
        rw [read_digits]; simp [Text.read]

/-- The examples of the paragraph. -/
example : «show» 1500000000 = "1.5s".toList ∧ «show» 250000 = "250µs".toList ∧
    «show» 0 = "0ns".toList ∧ «show» (-9223372036854775808) = "-9223372036.854775808s".toList := by
  decide

end Stilt.Library.Clock
