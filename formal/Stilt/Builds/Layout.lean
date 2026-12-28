/-!
# How C holds a record

`align`, `size` and `offsets` are the rule of c.records, for a target whose addresses are `w` bytes
wide. The theorems: each field stands at the first multiple of its alignment after the one before
it (`offsets_first`, `offsets_next`), so no two overlap (`offsets_apart`) and each is in the record
(`offsets_at`); a record's size is the first multiple of its alignment that holds its fields
(`size_record`), so the elements of an array stand one after another, each aligned
(`align_dvd_size`, `Aligned.element`).
-/

namespace Stilt

namespace Builds

/-- A number, a `bool` or an address. `c.Ptr<T>` and `c.Str` are addresses, whatever `T` is, so a
record may hold one to its own type (c.records). -/
inductive Scalar where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | f32 | f64 | bool | address
deriving DecidableEq, Repr

/-- A type as C holds it: one of the above, an `Array<T, n>`, or a record with its fields' types in
their order. -/
inductive CType where
  | one (s : Scalar)
  | array (t : CType) (n : Nat)
  | record (fields : List CType)

/-- The bytes of a scalar on a target whose addresses take `w`. -/
def Scalar.size (w : Nat) : Scalar → Nat
  | .i8 | .u8 | .bool => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 | .f32 => 4
  | .i64 | .u64 | .f64 => 8
  | .address => w

/-- The first multiple of `a` that is `o` or more. -/
def up (o a : Nat) : Nat := (o + (a - 1)) / a * a

mutual

/-- The alignment of a scalar is its size, an array's its element's, and a record's the greatest of
its fields' (c.records). -/
def align (w : Nat) : CType → Nat
  | .one s => s.size w
  | .array t _ => align w t
  | .record fs => aligns w fs

def aligns (w : Nat) : List CType → Nat
  | [] => 1
  | f :: fs => max (align w f) (aligns w fs)

/-- The size of a type: a record's is the first multiple of its alignment that holds its fields. -/
def size (w : Nat) : CType → Nat
  | .one s => s.size w
  | .array t n => n * size w t
  | .record fs => up (ends w 0 fs) (aligns w fs)

/-- Where fields end that stand from `o` on. -/
def ends (w o : Nat) : List CType → Nat
  | [] => o
  | f :: fs => ends w (up o (align w f) + size w f) fs

end

/-- Where each field stands, for fields from `o` on: at the first multiple of its alignment after
the field before it. -/
def offsets (w o : Nat) : List CType → List Nat
  | [] => []
  | f :: fs => up o (align w f) :: offsets w (up o (align w f) + size w f) fs

mutual

/-- The shapes that C holds: an array of 1 element or more, and a record of 1 field or more, of
types that C holds. A record with no field is a handle type, which C doesn't show. -/
def CType.shaped : CType → Bool
  | .one _ => true
  | .array t n => 1 ≤ n && t.shaped
  | .record fs => !fs.isEmpty && shapedAll fs

def shapedAll : List CType → Bool
  | [] => true
  | f :: fs => f.shaped && shapedAll fs

end

/-- The types that C holds: those shapes of less than 2^63 bytes, with addresses counted as 8 bytes
wide (c.records).

Missing from c.records: which declared types are C records, and handle types. -/
def CType.Held (t : CType) : Prop := t.shaped = true ∧ size 8 t < 2 ^ 63

instance (t : CType) : Decidable t.Held := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The first multiple -/

theorem up_dvd (o a : Nat) : a ∣ up o a := Nat.dvd_mul_left a _

theorem le_up (o : Nat) {a : Nat} (ha : 0 < a) : o ≤ up o a := by
  have h₁ := Nat.div_add_mod (o + (a - 1)) a
  have h₂ := Nat.mod_lt (o + (a - 1)) ha
  rw [Nat.mul_comm] at h₁
  unfold up
  omega

/-- **`up o a` is the first multiple of `a` that is `o` or more.** -/
theorem up_least {o a k : Nat} (ha : 0 < a) (hk : a ∣ k) (h : o ≤ k) : up o a ≤ k := by
  obtain ⟨j, rfl⟩ := hk
  unfold up
  rw [Nat.mul_comm a j] at h ⊢
  refine Nat.mul_le_mul_right a (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).2 ?_))
  rw [Nat.succ_mul]
  omega

/-! ## Alignments -/

/-- What an alignment can be. -/
def Width (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

theorem Width.pos {n : Nat} (h : Width n) : 0 < n := by unfold Width at h; omega

theorem Width.dvd {a b : Nat} (ha : Width a) (hb : Width b) (h : a ≤ b) : a ∣ b := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | decide | omega

theorem Width.max {a b : Nat} (ha : Width a) (hb : Width b) : Width (max a b) := by
  rw [Nat.max_def]; split <;> assumption

/-- The widths of addresses: 8 bytes, and 4 for WebAssembly. -/
def Address (w : Nat) : Prop := w = 4 ∨ w = 8

theorem Scalar.width {w : Nat} (hw : Address w) (s : Scalar) : Width (s.size w) := by
  cases s with
  | address => exact hw.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
  | _ => simp [Width, Scalar.size]

mutual

theorem align_width {w : Nat} (hw : Address w) : (t : CType) → Width (align w t)
  | .one s => by rw [align]; exact s.width hw
  | .array t _ => by rw [align]; exact align_width hw t
  | .record fs => by rw [align]; exact aligns_width hw fs

theorem aligns_width {w : Nat} (hw : Address w) : (fs : List CType) → Width (aligns w fs)
  | [] => .inl (by rw [aligns])
  | f :: fs => by rw [aligns]; exact (align_width hw f).max (aligns_width hw fs)

end

/-- A record's alignment is a multiple of each field's. -/
theorem align_dvd_aligns {w : Nat} (hw : Address w) {fs : List CType} {f : CType} (hf : f ∈ fs) :
    align w f ∣ aligns w fs := by
  induction fs with
  | nil => cases hf
  | cons g fs ih =>
    rw [aligns]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (align_width hw f).dvd ((align_width hw f).max (aligns_width hw fs))
        (Nat.le_max_left _ _)
    · exact Nat.dvd_trans (ih hf) ((aligns_width hw fs).dvd
        ((align_width hw g).max (aligns_width hw fs)) (Nat.le_max_right _ _))

/-- **The size of a type is a multiple of its alignment**, so elements that follow each other are
each aligned. -/
theorem align_dvd_size {w : Nat} : (t : CType) → align w t ∣ size w t
  | .one s => by rw [align, size]; exact Nat.dvd_refl _
  | .array t n => by rw [align, size]; exact Nat.dvd_trans (align_dvd_size t) (Nat.dvd_mul_left _ _)
  | .record fs => by rw [align, size]; exact up_dvd _ _

/-! ## Fields -/

theorem le_ends {w : Nat} (hw : Address w) (fs : List CType) (o : Nat) : o ≤ ends w o fs := by
  induction fs generalizing o with
  | nil => rw [ends]; exact Nat.le_refl o
  | cons f fs ih =>
    rw [ends]
    have := le_up o (align_width hw f).pos
    have := ih (up o (align w f) + size w f)
    omega

theorem offsets_length {w : Nat} (fs : List CType) (o : Nat) :
    (offsets w o fs).length = fs.length := by
  induction fs generalizing o with
  | nil => rfl
  | cons f fs ih => simp [offsets, ih]

/-- **A field stands at a multiple of its alignment, and ends before the fields do.** -/
theorem offsets_at {w : Nat} (hw : Address w) {fs : List CType} {o i k : Nat} {f : CType}
    (hk : (offsets w o fs)[i]? = some k) (hf : fs[i]? = some f) :
    align w f ∣ k ∧ o ≤ k ∧ k + size w f ≤ ends w o fs := by
  induction fs generalizing o i with
  | nil => simp at hf
  | cons g fs ih =>
    have hup := le_up o (align_width hw g).pos
    rw [ends]
    cases i with
    | zero =>
      simp only [offsets, List.getElem?_cons_zero, Option.some.injEq] at hk hf
      subst hk hf
      exact ⟨up_dvd _ _, hup, le_ends hw fs _⟩
    | succ i =>
      simp only [offsets, List.getElem?_cons_succ] at hk hf
      obtain ⟨h₁, h₂, h₃⟩ := ih hk hf
      exact ⟨h₁, by omega, h₃⟩

/-- **The first field stands at the start.** -/
theorem offsets_first {w : Nat} (hw : Address w) (f : CType) (fs : List CType) :
    (offsets w 0 (f :: fs))[0]? = some 0 := by
  have := up_least (align_width hw f).pos (Nat.dvd_zero _) (Nat.le_refl 0)
  simp only [offsets, List.getElem?_cons_zero, Option.some.injEq]
  omega

/-- **Each other field stands at the first multiple of its alignment after the one before it.** -/
theorem offsets_next {w : Nat} {fs : List CType} {o i k : Nat} {f g : CType}
    (hk : (offsets w o fs)[i]? = some k) (hf : fs[i]? = some f) (hg : fs[i + 1]? = some g) :
    (offsets w o fs)[i + 1]? = some (up (k + size w f) (align w g)) := by
  induction fs generalizing o i with
  | nil => simp at hf
  | cons e fs ih =>
    cases i with
    | zero =>
      simp only [offsets, List.getElem?_cons_zero, Option.some.injEq] at hk hf
      subst hk hf
      cases fs with
      | nil => simp at hg
      | cons g' fs => simp at hg; subst hg; simp [offsets]
    | succ i =>
      simp only [offsets, List.getElem?_cons_succ] at hk hf hg ⊢
      exact ih hk hf hg

/-- **No two fields overlap**: each ends before the next ones start. -/
theorem offsets_apart {w : Nat} (hw : Address w) {fs : List CType} {o i j k k' : Nat} {f : CType}
    (hij : i < j) (hk : (offsets w o fs)[i]? = some k) (hf : fs[i]? = some f)
    (hk' : (offsets w o fs)[j]? = some k') : k + size w f ≤ k' := by
  induction fs generalizing o i j with
  | nil => simp at hf
  | cons g fs ih =>
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [offsets, List.getElem?_cons_succ] at hk'
    cases i with
    | zero =>
      simp only [offsets, List.getElem?_cons_zero, Option.some.injEq] at hk hf
      subst hk hf
      have hj : j < fs.length := by
        have := (List.getElem?_eq_some_iff.1 hk').1
        rwa [offsets_length] at this
      exact (offsets_at hw hk' (List.getElem?_eq_getElem hj)).2.1
    | succ i =>
      simp only [offsets, List.getElem?_cons_succ] at hk hf
      exact ih (by omega) hk hf hk'

/-- **A record's size is the first multiple of its alignment that holds its fields.** -/
theorem size_record {w : Nat} (hw : Address w) (fs : List CType) :
    align w (.record fs) ∣ size w (.record fs) ∧ ends w 0 fs ≤ size w (.record fs) ∧
      ∀ n, align w (.record fs) ∣ n → ends w 0 fs ≤ n → size w (.record fs) ≤ n := by
  rw [align, size]
  have := (aligns_width hw fs).pos
  exact ⟨up_dvd _ _, le_up _ this, fun n h₁ h₂ => up_least this h₁ h₂⟩

/-- **At an address where a record is aligned, so is each field.** -/
theorem Aligned.field {w : Nat} (hw : Address w) {fs : List CType} {i k a : Nat} {f : CType}
    (ha : align w (.record fs) ∣ a) (hk : (offsets w 0 fs)[i]? = some k) (hf : fs[i]? = some f) :
    align w f ∣ a + k := by
  rw [align] at ha
  exact Nat.dvd_add (Nat.dvd_trans (align_dvd_aligns hw (List.mem_of_getElem? hf)) ha)
    (offsets_at hw hk hf).1

/-- **Where an array is aligned, so is each element**, one after another. -/
theorem Aligned.element {w : Nat} {t : CType} {a : Nat} (ha : align w t ∣ a) (i : Nat) :
    align w t ∣ a + i * size w t :=
  Nat.dvd_add ha (Nat.dvd_trans (align_dvd_size t) (Nat.dvd_mul_left _ _))

/-! ## Sizes on each target -/

theorem up_mono {o o' a a' : Nat} (ho : o ≤ o') (ha : a ∣ a') (h : 0 < a') : up o a ≤ up o' a' :=
  up_least (Nat.pos_of_dvd_of_pos ha h) (Nat.dvd_trans ha (up_dvd o' a'))
    (Nat.le_trans ho (le_up o' h))

mutual

theorem align_narrow : (t : CType) → align 4 t ≤ align 8 t
  | .one s => by rw [align, align]; cases s <;> decide
  | .array t _ => by rw [align, align]; exact align_narrow t
  | .record fs => by rw [align, align]; exact aligns_narrow fs

theorem aligns_narrow : (fs : List CType) → aligns 4 fs ≤ aligns 8 fs
  | [] => by rw [aligns, aligns]; exact Nat.le_refl 1
  | f :: fs => by
    rw [aligns, aligns]
    have := align_narrow f
    have := aligns_narrow fs
    omega

end

mutual

/-- **A type is no larger where addresses are narrower**, so what is under 2^63 bytes with
addresses of 8 is on every target. -/
theorem size_narrow : (t : CType) → size 4 t ≤ size 8 t
  | .one s => by rw [size, size]; cases s <;> decide
  | .array t n => by rw [size, size]; exact Nat.mul_le_mul_left n (size_narrow t)
  | .record fs => by
    rw [size, size]
    exact up_mono (ends_narrow fs (Nat.le_refl 0)) ((aligns_width (.inl rfl) fs).dvd
      (aligns_width (.inr rfl) fs) (aligns_narrow fs)) (aligns_width (.inr rfl) fs).pos

theorem ends_narrow : (fs : List CType) → {o o' : Nat} → o ≤ o' → ends 4 o fs ≤ ends 8 o' fs
  | [], _, _, h => by rw [ends, ends]; exact h
  | f :: fs, _, _, h => by
    rw [ends, ends]
    exact ends_narrow fs (Nat.add_le_add (up_mono h ((align_width (.inl rfl) f).dvd
      (align_width (.inr rfl) f) (align_narrow f)) (align_width (.inr rfl) f).pos) (size_narrow f))

end

theorem CType.Held.size_lt {t : CType} (h : t.Held) {w : Nat} (hw : Address w) :
    Builds.size w t < 2 ^ 63 := by
  rcases hw with rfl | rfl
  · exact Nat.lt_of_le_of_lt (size_narrow t) h.2
  · exact h.2

/-! ## Examples -/

/-- C's `struct tm`: nine `int`s, a `long` and a `char *`. -/
def tm : CType := .record (List.replicate 9 (.one .i32) ++ [.one .i64, .one .address])

example : offsets 8 0 (List.replicate 9 (.one .i32) ++ [.one .i64, .one .address]) =
    [0, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48] ∧ size 8 tm = 56 ∧ align 8 tm = 8 := by decide

/-- `type Node = { value: i32, next: c.Ptr<Node> }`, on 64-bit targets and on WebAssembly. -/
def node : List CType := [.one .i32, .one .address]

example : offsets 8 0 node = [0, 8] ∧ size 8 (.record node) = 16 := by decide
example : offsets 4 0 node = [0, 4] ∧ size 4 (.record node) = 8 := by decide

/-- A record whose last bytes are padding, so that the next element of an array is aligned. -/
example : size 8 (.record [.one .i64, .one .u8]) = 16 ∧
    size 8 (.array (.record [.one .i64, .one .u8]) 3) = 48 := by decide

example : ¬ (CType.record []).Held ∧ ¬ (CType.array (.one .u8) 0).Held ∧
    ¬ (CType.array (.one .u8) (2 ^ 63)).Held ∧ (CType.array (.one .u8) (2 ^ 63 - 1)).Held := by
  decide

end Builds

end Stilt
