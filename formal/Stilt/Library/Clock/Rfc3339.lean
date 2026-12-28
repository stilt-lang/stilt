import Stilt.Library.Clock.Reading
import Stilt.Library.Clock.Durations

/-!
# RFC 3339

`to_rfc3339` and `DateTime.from_rfc3339` (std.rfc-3339). A text is written as characters, all
ASCII, and read as bytes. `fromRfc3339_iff` says which texts are read, and as which time, and
`fromRfc3339_toRfc3339` that a time of the years 0 to 9999 is read back from what it writes.
-/

namespace Stilt.Library.Clock

open Text

/-! ## Reading -/

/-- `DateTime.from_rfc3339(text)`, up to the time that the text writes before its offset. -/
def readParts (b : List Nat) : Option (DateTime × Int × Int) :=
  if b[4]? ≠ some 45 ∨ b[7]? ≠ some 45 ∨ b[13]? ≠ some 58 ∨ b[16]? ≠ some 58 then none
  else if b[10]? ≠ some 84 ∧ b[10]? ≠ some 116 then none
  else do
    let year ← number b 0 4
    let month ← number b 5 2
    let day ← number b 8 2
    let hour ← number b 11 2
    let minute ← number b 14 2
    let second ← number b 17 2
    let (ns, after) ← fraction b 19
    let (offset, end') ← zone b after
    if end' ≠ b.length then none
    else do
      let local' ← of year month day hour minute second
      return (local', ns, offset)

/-- `DateTime.from_rfc3339(text)`. -/
def fromRfc3339 (b : List Nat) : Except Panic (Option DateTime) :=
  match readParts b with
  | none => .ok none
  | some (t, ns, offset) => do
    return some (← (← t.plus ns).plus (← fromSeconds (0 - offset)))

/-- The bytes of an RFC 3339 `date-time`, and what each part of them writes. -/
structure Written (b : List Nat) (t : DateTime) (ns offset : Int) : Prop where
  parts : ∃ y mo d sep h mi s frac zone,
    Digits 4 y ∧ Digits 2 mo ∧ Digits 2 d ∧ (sep = 84 ∨ sep = 116) ∧ Digits 2 h ∧ Digits 2 mi ∧
    Digits 2 s ∧ Fraction frac ns ∧ Zone zone offset ∧
    b = y ++ (45 :: (mo ++ (45 :: (d ++ (sep :: (h ++ (58 :: (mi ++ (58 :: (s ++ (frac ++ zone)))))))))))
      ∧ of (value y) (value mo) (value d) (value h) (value mi) (value s) = some t

theorem Zone.head {text : List Nat} {offset : Int} (h : Zone text offset) :
    ∀ c ∈ text.head?, c ≠ 46 ∧ ¬ IsDigit c := by
  intro c hc
  unfold IsDigit
  rcases h with ⟨rfl | rfl, -⟩ | ⟨sign, h, mi, hs, -, -, -, -, rfl, -⟩
  · cases hc; omega
  · cases hc; omega
  · cases hc; omega

/-- What `from_rfc3339` reads is exactly an RFC 3339 `date-time` whose fields are in range. -/
theorem readParts_iff {b : List Nat} {t : DateTime} {ns offset : Int} :
    readParts b = some (t, ns, offset) ↔ Written b t ns offset := by
  constructor
  · intro h
    unfold readParts at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        have h4 : b[4]? = some 45 := Decidable.byContradiction fun h => h1 (.inl h)
        have h7 : b[7]? = some 45 := Decidable.byContradiction fun h => h1 (.inr (.inl h))
        have h13 : b[13]? = some 58 := Decidable.byContradiction fun h => h1 (.inr (.inr (.inl h)))
        have h16 : b[16]? = some 58 := Decidable.byContradiction fun h => h1 (.inr (.inr (.inr h)))
        have h10 : ∃ sep, (sep = 84 ∨ sep = 116) ∧ b[10]? = some sep := by
          by_cases h84 : b[10]? = some 84
          · exact ⟨84, .inl rfl, h84⟩
          · exact ⟨116, .inr rfl, Decidable.byContradiction fun h => h2 ⟨h84, h⟩⟩
        obtain ⟨sep, hsep, h10⟩ := h10
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨vy, ny, vmo, nmo, vd, nd, vh, nh, vmi, nmi, vs, nsec, ⟨ns', after⟩, hf, ⟨off, e⟩, hz,
          h⟩ := h
        obtain ⟨y, dy, rfl, ey⟩ := number_iff.1 ny
        obtain ⟨mo, dmo, rfl, emo⟩ := number_iff.1 nmo
        obtain ⟨d, dd, rfl, ed⟩ := number_iff.1 nd
        obtain ⟨hh, dh, rfl, eh⟩ := number_iff.1 nh
        obtain ⟨mi, dmi, rfl, emi⟩ := number_iff.1 nmi
        obtain ⟨s, ds, rfl, es⟩ := number_iff.1 nsec
        obtain ⟨frac, r, er, hfr, rfl, -, -⟩ := fraction_iff.1 hf
        obtain ⟨zone, ez, hzo, rfl⟩ := zone_iff.1 hz
        split at h
        · cases h
        · rename_i hend
          have hend := Decidable.not_not.1 hend
          obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          have hr : r = b.drop (19 + frac.length) := (drop_of_append er rfl).symm
          dsimp only at hend ez
          rw [hend, List.drop_length, List.append_nil] at ez
          refine ⟨y, mo, d, sep, hh, mi, s, frac, zone, dy, dmo, dd, hsep, dh, dmi, ds, hfr, hzo, ?_, hl⟩
          have e0 : b = y ++ b.drop 4 := by simpa using ey
          rw [← ez, ← hr, ← er, ← es, ← at_iff.1 h16, ← emi, ← at_iff.1 h13, ← eh, ← at_iff.1 h10, ← ed,
            ← at_iff.1 h7, ← emo, ← at_iff.1 h4]
          exact e0
  · rintro ⟨y, mo, d, sep, h, mi, s, frac, zone, dy, dmo, dd, hsep, dh, dmi, ds, hf, hz, hb, ht⟩
    have e0 : b.drop 0 = _ := hb
    have e4 := drop_of_append e0 dy.length
    have e5 := drop_of_append (ds := [45]) (n := 1) e4 rfl
    have e7 := drop_of_append e5 dmo.length
    have e8 := drop_of_append (ds := [45]) (n := 1) e7 rfl
    have e10 := drop_of_append e8 dd.length
    have e11 := drop_of_append (ds := [sep]) (n := 1) e10 rfl
    have e13 := drop_of_append e11 dh.length
    have e14 := drop_of_append (ds := [58]) (n := 1) e13 rfl
    have e16 := drop_of_append e14 dmi.length
    have e17 := drop_of_append (ds := [58]) (n := 1) e16 rfl
    have e19 := drop_of_append e17 ds.length
    have eend := drop_of_append (n := frac.length) e19 rfl
    simp only [Nat.zero_add, Nat.reduceAdd] at e4 e5 e7 e8 e10 e11 e13 e14 e16 e17 e19 eend
    have n1 : number b 0 4 = some (value y) := number_iff.2 ⟨y, dy, rfl, by rw [Nat.zero_add, e4]; exact e0⟩
    have n2 : number b 5 2 = some (value mo) := number_iff.2 ⟨mo, dmo, rfl, by rw [e7]; exact e5⟩
    have n3 : number b 8 2 = some (value d) := number_iff.2 ⟨d, dd, rfl, by rw [e10]; exact e8⟩
    have n4 : number b 11 2 = some (value h) := number_iff.2 ⟨h, dh, rfl, by rw [e13]; exact e11⟩
    have n5 : number b 14 2 = some (value mi) := number_iff.2 ⟨mi, dmi, rfl, by rw [e16]; exact e14⟩
    have n6 : number b 17 2 = some (value s) := number_iff.2 ⟨s, ds, rfl, by rw [e19]; exact e17⟩
    have n7 : fraction b 19 = some (ns, 19 + frac.length) :=
      fraction_iff.2 ⟨frac, zone, e19, hf, rfl, fun _ h => (hz.head _ h).1 rfl,
        fun _ c hc => (hz.head c hc).2⟩
    have hlen : 19 + frac.length + zone.length = b.length := by
      have := congrArg List.length e19
      rw [List.length_drop, List.length_append] at this
      have h19 : 19 ≤ b.length := by
        rcases Nat.lt_or_ge b.length 19 with hlt | hge
        · have := congrArg List.length (show b.drop 17 = s ++ (frac ++ zone) from e17)
          rw [List.length_drop, List.length_append, ds.length] at this; omega
        · exact hge
      omega
    have n8 : Clock.zone b (19 + frac.length) = some (offset, b.length) :=
      zone_iff.2 ⟨zone, by rw [List.drop_length, List.append_nil]; exact eend, hz, hlen.symm⟩
    have g4 : b[4]? = some 45 := at_iff.2 (by rw [e5]; exact e4)
    have g7 : b[7]? = some 45 := at_iff.2 (by rw [e8]; exact e7)
    have g10 : b[10]? = some sep := at_iff.2 (by rw [e11]; exact e10)
    have g13 : b[13]? = some 58 := at_iff.2 (by rw [e14]; exact e13)
    have g16 : b[16]? = some 58 := at_iff.2 (by rw [e17]; exact e16)
    unfold readParts
    rw [ite_eq_right (by simp [g4, g7, g13, g16]), ite_eq_right (by
      rw [g10]; rcases hsep with rfl | rfl <;> simp)]
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, ht, Option.bind_eq_bind, Option.bind_some, ne_eq,
      not_true_eq_false, ↓reduceIte, Option.pure_def]

/-- The days from 1970-01-01 of a date in a year of four digits. -/
theorem days_bound {y m d : Int} (h : Clock.Valid y m d) (hy : 0 ≤ y ∧ y ≤ 9999) :
    -800000 ≤ daysFromCivil y m d ∧ daysFromCivil y m d ≤ 3000000 := by
  have h1 := day_of_year h
  have he := daysFromCivil_eq y m d
  have hr : y - 1 ≤ (if m ≤ 2 then y - 1 else y) ∧ (if m ≤ 2 then y - 1 else y) ≤ y := by
    split <;> omega
  generalize (if m ≤ 2 then y - 1 else y) = year at *
  simp only [yearStart] at *
  omega

/-- `from_rfc3339(text)` gives a time exactly when `text` is a `date-time` whose fields are in
range: the time that it writes, its offset subtracted (std.rfc-3339). -/
theorem fromRfc3339_iff {b : List Nat} {t : DateTime} :
    fromRfc3339 b = .ok (some t) ↔
      ∃ l ns offset, Written b l ns offset ∧ t = «at» (l.count - offset) ns := by
  have run : ∀ {l ns offset}, Written b l ns offset →
      fromRfc3339 b = .ok (some («at» (l.count - offset) ns)) := by
    intro l ns offset hw
    have hr := readParts_iff.2 hw
    obtain ⟨y, mo, d, sep, h, mi, s, frac, zone, dy, dmo, dd, -, dh, dmi, ds, hf, hz, -, ht⟩ := hw
    obtain ⟨rfl, hv⟩ := (of_eq _ _ _ _ _ _ _).1 ht
    have hy := value_nonneg dy.digits
    rw [dy.length] at hy
    have hd := days_bound hv.date ⟨hy.1, by have := hy.2; simp only; omega⟩
    have hns := hf.bound
    have hoff := hz.bound
    have hat := at_count hv
    obtain ⟨-, b1, b2, b3, -⟩ := hv
    unfold fromRfc3339
    rw [hr]
    generalize hl : (⟨value y, value mo, value d, value h, value mi, value s, 0⟩ : DateTime) =
      l at *
    have hn : l.nanosecond = 0 := by rw [← hl]
    have hc : -9000000000000 ≤ l.count ∧ l.count ≤ 9000000000000 := by
      simp only [DateTime.count]; omega
    rw [hn] at hat
    have hs : fromSeconds (0 - offset) = .ok ((0 - offset) * 1000000000) :=
      IntTy.checked_ok (i64_contains.2 (by omega))
    simp only []
    rw [← hat, plus_eq (i64_contains.2 (by omega)) (by omega) (i64_contains.2 (by omega)),
      ite_eq_left ⟨i64_contains.2 (by omega), i64_contains.2 (by omega)⟩, hs]
    simp only [bind, Except.bind]
    rw [plus_eq (i64_contains.2 (by omega)) (by omega) (i64_contains.2 (by omega)),
      ite_eq_left ⟨i64_contains.2 (by omega), i64_contains.2 (by omega)⟩]
    have hcount : («at» l.count 0).count = l.count := (at_spec _ (by omega)).2
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, hcount]
    congr 1 <;> omega
  constructor
  · intro h
    cases hr : readParts b with
    | none => unfold fromRfc3339 at h; rw [hr] at h; cases h
    | some p =>
      obtain ⟨l, ns, offset⟩ := p
      have hw := readParts_iff.1 hr
      rw [run hw] at h
      cases h
      exact ⟨l, ns, offset, hw, rfl⟩
  · rintro ⟨l, ns, offset, hw, rfl⟩
    exact run hw

/-- `from_rfc3339` never panics. -/
theorem fromRfc3339_total (b : List Nat) : ∃ r, fromRfc3339 b = .ok r := by
  cases hr : readParts b with
  | none => exact ⟨none, by unfold fromRfc3339; rw [hr]⟩
  | some p =>
    obtain ⟨l, ns, offset⟩ := p
    exact ⟨_, fromRfc3339_iff.2 ⟨l, ns, offset, readParts_iff.1 hr, rfl⟩⟩

/-! ## Writing -/

/-- `"{n:0>2}"` of a number from 0 up. -/
def two (n : Int) : List Char := padStart 2 (digits n.toNat)

/-- `year_text(y)`. -/
def yearText (y : Int) : List Char :=
  if 0 ≤ y ∧ y ≤ 9999 then padStart 4 (digits y.toNat)
  else if y < 0 then '-' :: digits y.natAbs else digits y.natAbs

/-- `text.strip_prefix("0") else ""`. -/
def dropZero : List Char → List Char
  | '0' :: rest => rest
  | _ => []

/-- `t.to_rfc3339()`. -/
def toRfc3339 (t : DateTime) : List Char :=
  let date := yearText t.year ++ '-' :: two t.month ++ '-' :: two t.day
  let time := two t.hour ++ ':' :: two t.minute ++ ':' :: two t.second
  if t.nanosecond = 0 then date ++ 'T' :: time ++ ['Z']
  else date ++ 'T' :: time ++ dropZero (decimal t.nanosecond.toNat 1000000000 9) ++ ['Z']

/-- The bytes of an ASCII text. -/
def bytes (text : List Char) : List Nat := text.map Char.toNat

theorem isDigit_toNat {c : Char} (h : c.isDigit = true) : IsDigit c.toNat := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  exact h

/-- The digits of a text, as bytes, write the same number. -/
theorem value_bytes {text : List Char} (h : ∀ c ∈ text, c.isDigit = true) :
    value (bytes text) = (read text : Nat) := by
  have loop : ∀ (text : List Char) (n : Nat), (∀ c ∈ text, c.isDigit = true) →
      (bytes text).foldl (fun (v : Int) (d : Nat) => v * 10 + d - 48) (n : Int) =
        ((Nat.ofDigitChars 10 text n : Nat) : Int) := by
    intro text
    induction text with
    | nil => intro n _; rfl
    | cons c text ih =>
      intro n h
      have hc := isDigit_toNat (h c (by simp))
      unfold IsDigit at hc
      have := ih (10 * n + (c.toNat - 48)) fun c hc => h c (List.mem_cons_of_mem _ hc)
      rw [Nat.ofDigitChars_cons]
      show (bytes text).foldl _ ((n : Int) * 10 + (c.toNat : Int) - 48) = _
      rw [show (n : Int) * 10 + (c.toNat : Int) - 48 = ((10 * n + (c.toNat - 48) : Nat) : Int) by omega]
      exact this
  exact loop text 0 h

theorem digits_bytes {text : List Char} (h : ∀ c ∈ text, c.isDigit = true) {n : Nat}
    (hl : text.length = n) : Digits n (bytes text) :=
  ⟨by rw [bytes, List.length_map, hl], fun c hc => by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc; exact isDigit_toNat (h c hc')⟩

/-- A field of `width` digits. -/
theorem field {n : Int} {width : Nat} (h0 : 0 ≤ n) (h1 : n.toNat < 10 ^ width) (hw : 0 < width) :
    Digits width (bytes (padStart width (digits n.toNat))) ∧
      value (bytes (padStart width (digits n.toNat))) = n := by
  have hd : ∀ c ∈ padStart width (digits n.toNat), c.isDigit = true :=
    fun c hc => isDigit_padStart (fun c hc => isDigit_digits hc) hc
  refine ⟨digits_bytes hd (length_padStart (length_digits h1 hw)), ?_⟩
  rw [value_bytes hd, read_padStart, read_digits]; omega

/-- The fraction that a time writes is a `.` and its nanoseconds without the zeros at their
end. -/
theorem fraction_text {n : Nat} (h0 : n ≠ 0) (h1 : n < 1000000000) :
    ∃ ds : List Char, dropZero (decimal n 1000000000 9) = '.' :: ds ∧ ds.getLast? ≠ some '0' ∧
      Fraction (bytes ('.' :: ds)) n := by
  have hlen := length_padStart (length_digits (width := 9) (n := n) (by simpa using h1) (by decide))
  have hread := read_stripZeros (padStart 9 (digits n))
  rw [read_padStart, read_digits, hlen] at hread
  have hd : ∀ c ∈ stripZeros (padStart 9 (digits n)), c.isDigit = true := fun c hc =>
    isDigit_stripZeros (fun c hc => isDigit_padStart (fun c hc => isDigit_digits hc) hc) hc
  have hle : (stripZeros (padStart 9 (digits n))).length ≤ 9 := by
    obtain ⟨k, hk⟩ := stripZeros_append (padStart 9 (digits n))
    have := congrArg List.length hk
    rw [List.length_append, hlen] at this; omega
  refine ⟨stripZeros (padStart 9 (digits n)), ?_, getLast?_stripZeros _, .inr
    ⟨bytes (stripZeros (padStart 9 (digits n))), ?_, (digits_bytes hd rfl).digits, rfl, ?_⟩⟩
  · unfold decimal
    simp only []
    rw [Nat.mod_eq_of_lt h1, ite_eq_right h0, Nat.div_eq_of_lt h1]; rfl
  · intro h
    have : stripZeros (padStart 9 (digits n)) = [] := List.map_eq_nil_iff.1 h
    rw [this] at hread
    have hz : read [] = 0 := rfl
    rw [hz, Nat.zero_mul] at hread; exact h0 hread.symm
  · unfold nanos
    have hl : (bytes (stripZeros (padStart 9 (digits n)))).length =
        (stripZeros (padStart 9 (digits n))).length := List.length_map _
    rw [List.take_of_length_le (by omega), value_bytes hd, hl]
    generalize stripZeros (padStart 9 (digits n)) = ds at *
    have := congrArg (Nat.cast (R := Int)) hread
    rw [Int.natCast_mul, Int.natCast_pow] at this
    exact this.symm

/-- A time of the years 0 to 9999 is written as an RFC 3339 `date-time` in UTC (std.rfc-3339).

Missing from std.rfc-3339: a theorem on the text of a year below 0 or above 9999. -/
theorem toRfc3339_written {t : DateTime} (h : t.Valid) (hy : 0 ≤ t.year ∧ t.year ≤ 9999) :
    Written (bytes (toRfc3339 t)) { t with nanosecond := 0 } t.nanosecond 0 := by
  obtain ⟨⟨hm, hd⟩, h1, h2, h3, h4⟩ := h
  have hd' : t.day ≤ 31 := by
    have := hd.2; unfold daysInMonth at this; split at this <;> split at this <;> omega
  obtain ⟨dy, vy⟩ := field (n := t.year) (width := 4) hy.1 (by omega) (by decide)
  obtain ⟨dm, vm⟩ := field (n := t.month) (width := 2) (by omega) (by omega) (by decide)
  obtain ⟨dd, vd⟩ := field (n := t.day) (width := 2) (by omega) (by omega) (by decide)
  obtain ⟨dh, vh⟩ := field (n := t.hour) (width := 2) (by omega) (by omega) (by decide)
  obtain ⟨dmi, vmi⟩ := field (n := t.minute) (width := 2) (by omega) (by omega) (by decide)
  obtain ⟨ds, vs⟩ := field (n := t.second) (width := 2) (by omega) (by omega) (by decide)
  have hof : of t.year t.month t.day t.hour t.minute t.second = some { t with nanosecond := 0 } :=
    (of_eq _ _ _ _ _ _ _).2 ⟨rfl, ⟨hm, hd⟩, h1, h2, h3, by simp⟩
  obtain ⟨frac, hf, htext⟩ : ∃ frac, Fraction (bytes frac) t.nanosecond ∧
      toRfc3339 t = yearText t.year ++ ('-' :: (two t.month ++ ('-' :: (two t.day ++ ('T' ::
        (two t.hour ++ (':' :: (two t.minute ++ (':' :: (two t.second ++ (frac ++ ['Z'])))))))))))
      := by
    by_cases h0 : t.nanosecond = 0
    · exact ⟨[], .inl ⟨rfl, h0⟩, by simp [toRfc3339, h0]⟩
    · obtain ⟨frac, he, -, hf⟩ := fraction_text (n := t.nanosecond.toNat) (by omega) (by omega)
      rw [Int.toNat_of_nonneg h4.1] at hf
      exact ⟨_, hf, by simp [toRfc3339, h0, he]⟩
  have hyt : yearText t.year = padStart 4 (digits t.year.toNat) := by
    unfold yearText; rw [ite_eq_left hy]
  refine ⟨_, _, _, 84, _, _, _, _, [90], dy, dm, dd, .inl rfl, dh, dmi, ds, hf,
    .inl ⟨.inl rfl, rfl⟩, ?_, by rw [vy, vm, vd, vh, vmi, vs]; exact hof⟩
  rw [htext, hyt]
  simp [bytes, two]

/-- What `to_rfc3339` writes, `from_rfc3339` reads back, for every time of the years 0 to 9999
(std.rfc-3339). -/
theorem fromRfc3339_toRfc3339 {t : DateTime} (h : t.Valid) (hy : 0 ≤ t.year ∧ t.year ≤ 9999) :
    fromRfc3339 (bytes (toRfc3339 t)) = .ok (some t) := by
  refine fromRfc3339_iff.2 ⟨_, _, _, toRfc3339_written h hy, ?_⟩
  have := at_count h
  rw [Int.sub_zero]; exact this.symm

/-- An example of the source. -/
example : toRfc3339 («at» 1763199000 250000000) = "2025-11-15T09:30:00.25Z".toList ∧
    toRfc3339 («at» (-1) 0) = "1969-12-31T23:59:59Z".toList := by decide

/-! The other examples of the source, then texts that the paragraph leaves out, run rather than
proved: a leap second, a space for the `T`, a day that its month doesn't have, no digit after
the `.`, an hour of 24, and an offset out of range. -/

#guard fromRfc3339 (bytes "2025-11-15T10:30:00.250+01:00".toList) =
  .ok (some («at» 1763199000 250000000))
#guard fromRfc3339 (bytes "2025-11-15t09:30:00z".toList) = .ok (some («at» 1763199000 0))
#guard fromRfc3339 (bytes "2025-11-15T09:30:60Z".toList) = .ok none
#guard fromRfc3339 (bytes "2025-11-15 09:30:00Z".toList) = .ok none
#guard fromRfc3339 (bytes "2025-02-29T09:30:00Z".toList) = .ok none
#guard fromRfc3339 (bytes "2025-11-15T09:30:00.Z".toList) = .ok none
#guard fromRfc3339 (bytes "2025-11-15T24:00:00Z".toList) = .ok none
#guard fromRfc3339 (bytes "2025-11-15T09:30:00+24:00".toList) = .ok none

end Stilt.Library.Clock
