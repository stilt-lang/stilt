/-!
# Versions as numbers

A version is a tag `vMAJOR.MINOR.PATCH`, three decimal numbers without leading zeros,
ordered by the first number that differs (packages.versions, packages.dependencies). This
file proves that the order is total, so a list of versions has one highest, and that a text
gives one version and a version one text (`parse_render`, `render_parse`): the rule on
leading zeros is what makes two tags two versions, so a highest version is one tag.
-/

namespace Stilt.Names

/-- A version of a package (packages.versions). -/
structure Version where
  major : Nat
  minor : Nat
  patch : Nat
  deriving DecidableEq, Repr

namespace Version

/-- Versions are ordered by their major number, then their minor, then their patch
(packages.versions). -/
def le (a b : Version) : Bool :=
  a.major < b.major ||
    (a.major == b.major && (a.minor < b.minor || (a.minor == b.minor && a.patch ≤ b.patch)))

instance : LE Version := ⟨fun a b => a.le b = true⟩
instance (a b : Version) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.le b = true))

theorem le_iff {a b : Version} : a ≤ b ↔ a.major < b.major ∨
    a.major = b.major ∧ (a.minor < b.minor ∨ a.minor = b.minor ∧ a.patch ≤ b.patch) := by
  show a.le b = true ↔ _
  simp [le]

theorem le_refl (a : Version) : a ≤ a := by simp [le_iff]

theorem le_trans {a b c : Version} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  rw [le_iff] at *; omega

theorem le_total (a b : Version) : a ≤ b ∨ b ≤ a := by
  rw [le_iff, le_iff]; omega

theorem le_antisymm {a b : Version} (h : a ≤ b) (h' : b ≤ a) : a = b := by
  rw [le_iff] at *
  cases a; cases b
  simp only [mk.injEq] at *
  omega

/-- The higher of two versions. -/
def max (a b : Version) : Version := if a ≤ b then b else a

theorem max_le {a b c : Version} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold max
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact ⟨fun h' => ⟨le_trans h h', h'⟩, fun h' => h'.2⟩
  · rw [ite_eq_right h]
    have := (le_total a b).resolve_left h
    exact ⟨fun h' => ⟨h', le_trans this h'⟩, fun h' => h'.1⟩

/-- The highest of some versions, none of none. -/
def highest : List Version → Option Version
  | [] => none
  | v :: vs => some (vs.foldl max v)

theorem foldl_max (vs : List Version) (v : Version) :
    vs.foldl max v ∈ v :: vs ∧ ∀ w ∈ v :: vs, w ≤ vs.foldl max v := by
  induction vs generalizing v with
  | nil => simp [le_refl]
  | cons u vs ih =>
      obtain ⟨hm, hle⟩ := ih (max v u)
      have hvu := max_le.mp (hle (max v u) (by simp))
      constructor
      · rcases List.mem_cons.mp hm with h | h
        · rw [List.foldl_cons, h]
          unfold max; split <;> simp
        · simp [h]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hvu.1
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hvu.2
          · exact hle w (by simp [hw])

/-- The highest of a list is one of it that no other is above, and there is one such
version, whatever order the list is in. -/
theorem highest_iff {vs : List Version} {v : Version} :
    highest vs = some v ↔ v ∈ vs ∧ ∀ w ∈ vs, w ≤ v := by
  cases vs with
  | nil => simp [highest]
  | cons u vs =>
      obtain ⟨hm, hle⟩ := foldl_max vs u
      simp only [highest, Option.some.injEq]
      exact ⟨fun e => e ▸ ⟨hm, hle⟩, fun ⟨hv, h⟩ => le_antisymm (h _ hm) (hle v hv)⟩

theorem highest_isSome {vs : List Version} (h : vs ≠ []) : ∃ v, highest vs = some v := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => exact ⟨_, rfl⟩

/-! ## Text -/

/-- A digit's value: `0` to `9` are the characters 48 to 57. -/
def digit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

/-- The digits of a number, without leading zeros, `0` as one digit. -/
def digits (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else digits (n / 10) ++ [Char.ofNat (48 + n % 10)]

/-- The number that digits write, when they are digits and don't start with a zero that
another digit follows (packages.dependencies). -/
def number? (cs : List Char) : Option Nat :=
  if cs = [] ∨ (cs.head? = some '0' ∧ cs.length ≠ 1) then none
  else cs.foldl (fun n c => do let n ← n; let d ← digit? c; pure (10 * n + d)) (some 0)

/-- A version as a manifest writes it. -/
def render (v : Version) : List Char :=
  digits v.major ++ '.' :: (digits v.minor ++ '.' :: digits v.patch)

/-- The version that a text writes: three numbers with a `.` between them, none with a
leading zero. Any other text is E0600 in a manifest, and a tag that is no version
(packages.dependencies, packages.versions).

Missing from packages.dependencies: every key of an entry but `version`, and which keys go
together.

Missing from packages.versions: the `v` of a tag, and the tree that a tag gives. -/
def parse (cs : List Char) : Option Version :=
  let a := cs.takeWhile (· ≠ '.')
  let r := cs.dropWhile (· ≠ '.')
  let b := r.tail.takeWhile (· ≠ '.')
  let r' := r.tail.dropWhile (· ≠ '.')
  if r = [] ∨ r' = [] then none
  else do
    let x ← number? a
    let y ← number? b
    let z ← number? r'.tail
    pure ⟨x, y, z⟩

theorem digit_ofNat {d : Nat} (h : d < 10) : digit? (Char.ofNat (48 + d)) = some d := by
  have : ∀ d < 10, digit? (Char.ofNat (48 + d)) = some d := by decide
  exact this d h

theorem digit_some {c : Char} {d : Nat} (h : digit? c = some d) :
    d < 10 ∧ c = Char.ofNat (48 + d) := by
  unfold digit? at h
  split at h
  · next hc =>
      simp only [Option.some.injEq] at h
      refine ⟨by omega, ?_⟩
      rw [show 48 + d = c.toNat by omega, Char.ofNat_toNat]
  · simp at h

/-- What the digits of a number are: one or more digits, that start with a zero only for 0. -/
theorem digits_spec (n : Nat) : digits n ≠ [] ∧ (∀ c ∈ digits n, ∃ d, digit? c = some d) ∧
    ((digits n).head? = some '0' → n = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold digits
      split
      · next h =>
          refine ⟨by simp, ?_, ?_⟩
          · intro c hc
            exact ⟨n, by rw [List.mem_singleton.mp hc]; exact digit_ofNat h⟩
          · have : ∀ n < 10, [Char.ofNat (48 + n)].head? = some '0' → n = 0 := by decide
            exact this n h
      · next h =>
          obtain ⟨h1, h2, h3⟩ := ih (n / 10) (by omega)
          refine ⟨by simp, ?_, ?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with hc | hc
            · exact h2 c hc
            · exact ⟨n % 10, by rw [List.mem_singleton.mp hc]; exact digit_ofNat (by omega)⟩
          · intro hh
            have : (digits (n / 10)).head? = some '0' := by
              rcases hd : digits (n / 10) with _ | ⟨c, cs⟩
              · exact absurd hd h1
              · rw [hd] at hh; simpa using hh
            have := h3 this
            omega

/-- The value of digits, most significant first. -/
def value (cs : List Char) : Option Nat :=
  cs.foldl (fun n c => do let n ← n; let d ← digit? c; pure (10 * n + d)) (some 0)

theorem value_append (cs : List Char) (c : Char) :
    value (cs ++ [c]) = (do let n ← value cs; let d ← digit? c; pure (10 * n + d)) := by
  simp [value, List.foldl_append]

theorem value_digits (n : Nat) : value (digits n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold digits
      split
      · next h =>
          have := value_append [] (Char.ofNat (48 + n))
          rw [List.nil_append] at this
          rw [this, digit_ofNat h]
          simp [value]
      · next h =>
          rw [value_append, ih (n / 10) (by omega), digit_ofNat (by omega)]
          simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
          omega

theorem number_digits (n : Nat) : number? (digits n) = some n := by
  obtain ⟨h1, _, h3⟩ := digits_spec n
  unfold number?
  rw [ite_eq_right]
  · exact value_digits n
  · rintro (h | ⟨h, hl⟩)
    · exact h1 h
    · rw [h3 h] at hl; exact hl (by simp [digits])

/-- Digits without a leading zero are the digits of their value. -/
theorem digits_number {cs : List Char} {n : Nat} (h : number? cs = some n) :
    digits n = cs := by
  suffices ∀ k (cs : List Char), cs.length = k → ∀ n, number? cs = some n → digits n = cs from
    this _ cs rfl n h
  intro k
  induction k with
  | zero =>
      intro cs hk n h
      simp [number?, List.length_eq_zero_iff.mp hk] at h
  | succ k ih =>
      intro cs hk n h
      rcases List.eq_nil_or_concat cs with rfl | ⟨cs', c, rfl⟩
      · simp at hk
      · simp only [List.concat_eq_append] at h hk ⊢
        unfold number? at h
        split at h
        · simp at h
        · next hz =>
            rw [not_or] at hz
            have hv : value (cs' ++ [c]) = some n := h
            rw [value_append] at hv
            by_cases he : cs' = []
            · subst he
              cases hd : digit? c with
              | none => simp [hd, value] at hv
              | some d =>
                  obtain ⟨hlt, hc⟩ := digit_some hd
                  simp only [value, List.foldl_nil, hd, Option.pure_def, Option.bind_eq_bind,
                    Option.bind_some, Option.some.injEq] at hv
                  rw [← hv, hc]
                  simp [digits, hlt]
            · have hhead : (cs' ++ [c]).head? = cs'.head? := by
                cases cs' with
                | nil => exact absurd rfl he
                | cons a l => rfl
              have hlen : (cs' ++ [c]).length ≠ 1 := by
                have := List.length_pos_iff.mpr he
                simp; omega
              have hne : cs'.head? ≠ some '0' := fun e =>
                hz.2 ⟨by rw [hhead, e], hlen⟩
              cases hm : value cs' with
              | none => simp [hm] at hv
              | some m =>
                  have hnum : number? cs' = some m := by
                    unfold number?
                    rw [ite_eq_right]
                    · exact hm
                    · rintro (e | ⟨e, _⟩)
                      · exact he e
                      · exact hne e
                  have hdm := ih cs' (by simpa using hk) m hnum
                  have hpos : m ≠ 0 := fun e => by
                    apply hne; rw [← hdm, e]; simp [digits]
                  cases hd : digit? c with
                  | none => simp [hm, hd] at hv
                  | some d =>
                      obtain ⟨hlt, hc⟩ := digit_some hd
                      simp only [hm, hd, Option.pure_def, Option.bind_eq_bind,
                        Option.bind_some, Option.some.injEq] at hv
                      unfold digits
                      rw [ite_eq_right (by omega), show n / 10 = m by omega,
                        show n % 10 = d by omega, hdm, hc]

theorem dot_not_digit {cs : List Char} (h : ∀ c ∈ cs, ∃ d, digit? c = some d) :
    '.' ∉ cs := fun hm => by
  obtain ⟨d, hd⟩ := h '.' hm
  exact absurd hd (by simp [show digit? '.' = none by decide])

theorem take_dot {a r : List Char} (h : '.' ∉ a) :
    (a ++ '.' :: r).takeWhile (· ≠ '.') = a ∧ (a ++ '.' :: r).dropWhile (· ≠ '.') = '.' :: r := by
  have h' : ∀ c ∈ a, decide (c ≠ '.') = true := fun c hc => by
    simpa using fun e : c = '.' => h (e ▸ hc)
  rw [List.takeWhile_append_of_pos h', List.dropWhile_append_of_pos h']
  simp

/-- A version's text gives the version back. -/
theorem parse_render (v : Version) : parse (render v) = some v := by
  have a := dot_not_digit (digits_spec v.major).2.1
  have b := dot_not_digit (digits_spec v.minor).2.1
  unfold parse render
  simp only [(take_dot a).1, (take_dot a).2, List.tail_cons, (take_dot b).1, (take_dot b).2]
  simp [number_digits]

/-- One text writes each version, so two tags are two versions: a text that is a version is
the version's own text (packages.versions). -/
theorem render_parse {cs : List Char} {v : Version} (h : parse cs = some v) :
    render v = cs := by
  unfold parse at h
  simp only at h
  split at h
  · simp at h
  · next hr =>
      rw [not_or] at hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
      have cut : ∀ l : List Char, l.dropWhile (· ≠ '.') ≠ [] →
          l = l.takeWhile (· ≠ '.') ++ '.' :: (l.dropWhile (· ≠ '.')).tail := by
        intro l hl
        have hd := List.head_dropWhile_not (p := fun c : Char => decide (c ≠ '.')) hl
        conv => lhs; rw [← List.takeWhile_append_dropWhile (p := (· ≠ '.')) (l := l)]
        congr 1
        rw [← List.cons_head_tail hl]
        simp only [List.tail_cons]
        congr 1
        simpa using hd
      unfold render
      rw [digits_number hx, digits_number hy, digits_number hz]
      rw [← cut _ hr.2, ← cut _ hr.1]

/-! ## Examples -/

example : parse "2.10.3".toList = some ⟨2, 10, 3⟩ := by decide
example : ["1.02.0", "1.2", "1.2.3.4", "1..2", "v1.2.3", "1.2.3-rc"].map (parse ·.toList)
    = [none, none, none, none, none, none] := by decide
/-- `1.10.0` is above `1.9.9`: numbers are compared, and not their text. -/
example : highest [⟨1, 9, 9⟩, ⟨1, 10, 0⟩, ⟨0, 99, 0⟩] = some ⟨1, 10, 0⟩ := by decide

end Version

end Stilt.Names
