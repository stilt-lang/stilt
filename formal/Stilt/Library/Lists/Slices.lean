import Stilt.Library.Lists.Source

/-!
# Slices, ends and joins of lists

What the list functions without a callback give (std.list-slicing): the parts that `take`,
`skip` and their kin cut, whose count they clamp, the pieces of `chunks` and the runs of
`windows`, with the panic of each on a size below 1, and the pairs of `enumerate`, with its
overflow.
-/

namespace Stilt.Library.Lists

variable {m : Type → Type} [Monad m] [LawfulMonad m] {T U : Type}

/-- A loop without a callback that appends what each element gives. -/
theorem forIn_pure (g : T → List U) {b : T → List U → m (ForInStep (List U))}
    (h : ∀ x s, b x s = pure (.yield (s ++ g x))) (xs : List T) (s : List U) :
    forIn xs s b = pure (s ++ xs.flatMap g) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [List.forIn_cons, h, ih]

theorem len_push (xs : List T) (x : T) : len (push xs x) = len xs + 1 := by simp [len, push]

/-- `take(n)` is the first `n` elements, `n` clamped to the list (std.list-slicing). -/
theorem take_eq (xs : List T) (n : Int) : take xs n = xs.take n.toNat := by
  have h : ∀ (xs out : List T), (forIn (m := Id) xs out fun x out =>
      if len out ≥ n then pure (.done out) else pure (.yield (push out x))) =
      pure (out ++ xs.take (n - len out).toNat) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro out
      rw [List.forIn_cons]
      by_cases hn : len out ≥ n
      · simp [hn, show (n - len out).toNat = 0 by omega]
      · have : (n - len out).toNat = (n - len (push out x)).toNat + 1 := by
          rw [len_push]; omega
        simp only [hn, ↓reduceIte, pure_bind, ih, this, List.take_succ_cons]
        simp [push]
  have := h xs []
  simp only [len, List.length_nil, List.nil_append] at this
  simp only [take, len, this]
  simp

/-- `skip(n)` is the elements after the first `n`, `n` clamped to the list (std.list-slicing). -/
theorem skip_eq (xs : List T) (n : Int) : skip xs n = xs.drop n.toNat := by
  have h : ∀ (xs out : List T) (seen : Int), (forIn (m := Id) xs (out, seen) fun x s =>
      if s.2 ≥ n then pure (.yield (push s.1 x, s.2 + 1)) else pure (.yield (s.1, s.2 + 1))) =
      pure (out ++ xs.drop (n - seen).toNat, seen + len xs) := by
    intro xs
    induction xs with
    | nil => simp [len]
    | cons x xs ih =>
      intro out seen
      have hl : seen + 1 + len xs = seen + len (x :: xs) := by simp [len]; omega
      rw [List.forIn_cons]
      by_cases hn : seen ≥ n
      · simp only [hn, ↓reduceIte, pure_bind, ih, hl]
        simp [push, show (n - seen).toNat = 0 by omega, show (n - (seen + 1)).toNat = 0 by omega]
      · have : (n - seen).toNat = (n - (seen + 1)).toNat + 1 := by omega
        simp only [hn, ↓reduceIte, pure_bind, ih, hl, this, List.drop_succ_cons]
  have := h xs [] 0
  simp only [skip, this]
  simp

/-- `split_at(n)` is `(take(n), skip(n))`, whose two parts are the list (std.list-slicing). -/
theorem splitAt_append (xs : List T) (n : Int) : (splitAt xs n).1 ++ (splitAt xs n).2 = xs := by
  simp [splitAt, take_eq, skip_eq]

/-- `take_last(n)` is the last `n` elements, `n` clamped to the list (std.list-slicing). -/
theorem takeLast_eq (xs : List T) (n : Int) :
    takeLast xs n = xs.drop (xs.length - n.toNat) := by
  rw [takeLast, skip_eq]
  congr 1
  simp only [clamp, len]
  omega

/-- `skip_last(n)` is the elements before the last `n`, `n` clamped to the list
(std.list-slicing). -/
theorem skipLast_eq (xs : List T) (n : Int) :
    skipLast xs n = xs.take (xs.length - n.toNat) := by
  rw [skipLast, take_eq]
  congr 1
  simp only [clamp, len]
  omega

theorem truncate_eq (xs : List T) (n : Int) : truncate xs n = xs.take n.toNat := take_eq xs n

theorem first_eq (xs : List T) : first xs = xs.head? := by
  cases xs <;> rfl

theorem last_eq (xs : List T) : last xs = xs.getLast? := by
  unfold last
  cases xs with
  | nil => rfl
  | cons x xs =>
    have : len (x :: xs) - 1 = ((xs.length : Nat) : Int) := by simp [len]
    rw [this, get_natCast, List.getLast?_eq_getElem?]; rfl

theorem concat_eq (xs other : List T) : concat xs other = xs ++ other := by
  simp only [concat]
  rw [forIn_pure (fun x => [x]) (by intro x s; rfl)]
  simp

theorem extend_eq (xs other : List T) : extend xs other = xs ++ other := concat_eq xs other

theorem repeat_eq (x : T) (n : Int) : «repeat» x n = List.replicate n.toNat x := by
  simp only [«repeat»]
  rw [forIn_pure (fun _ => [x]) (by intro x s; rfl)]
  simp only [pure_bind, Id.run_pure, List.nil_append]
  induction n.toNat with
  | zero => rfl
  | succ k ih => simp [List.range_succ, ih, List.replicate_succ']

theorem flatten_eq (lists : List (List T)) : flatten lists = lists.flatten := by
  simp only [flatten]
  rw [forIn_pure id (by
    intro ys s
    rw [forIn_pure (fun x => [x]) (by intro x s; rfl)]
    simp)]
  simp

theorem unzip_eq (pairs : List (T × U)) : unzip pairs = pairs.unzip := by
  have h : ∀ (ps : List (T × U)) (s : List T × List U),
      (forIn (m := Id) ps s fun p s => pure (.yield (push s.1 p.1, push s.2 p.2))) =
      pure (s.1 ++ ps.map Prod.fst, s.2 ++ ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro s; simp only [List.forIn_cons, pure_bind, ih]; simp [push]
  have := h pairs ([], [])
  simp only [unzip, this, List.unzip_eq_map]
  simp

theorem zip_loop (other : List U) {b : T → Option (List (T × U)) × List (T × U) →
      Id (ForInStep (Option (List (T × U)) × List (T × U)))}
    (h : ∀ x out, b x (none, out) = match other[out.length]? with
      | some y => pure (.yield (none, push out (x, y)))
      | none => pure (.done (some out, out))) (xs : List T) (out : List (T × U)) :
    ∃ s, forIn xs (none, out) b = pure s ∧ s.1.getD s.2 = out ++ xs.zip (other.drop out.length) := by
  induction xs generalizing out with
  | nil => exact ⟨(none, out), rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.forIn_cons, h]
    cases ho : other[out.length]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at ho
      exact ⟨(some out, out), rfl, by simp [List.drop_eq_nil_of_le ho]⟩
    | some y =>
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 ho
      obtain ⟨s, hs, he⟩ := ih (push out (x, other[out.length]))
      refine ⟨s, by simpa only [pure_bind] using hs, ?_⟩
      rw [he, List.drop_eq_getElem_cons hl, List.zip_cons_cons]
      simp [push]

/-- `zip(other)` pairs the elements at the same index, as many as the shorter list has
(std.list-functions). -/
theorem zip_eq (xs : List T) (other : List U) : zip xs other = xs.zip other := by
  dsimp only [zip]
  obtain ⟨s, hs, he⟩ := zip_loop other (b := fun x s => match get other (len s.2) with
    | some y => pure (.yield (none, push s.2 (x, y)))
    | _ => pure (.done (some s.2, s.2))) (by
      intro x out; simp only [len, get_natCast]; cases other[out.length]? <;> rfl) xs []
  refine (congrArg Id.run (congrArg (· >>= _) hs)).trans ?_
  simp only [pure_bind]
  rw [List.length_nil, List.drop_zero, List.nil_append] at he
  rw [← he]
  cases s.1 <;> rfl

/-- The loop of `reversed` moves the end of `rest` to the end of `out`. -/
theorem reversedLoop_eq (rest out : List T) : reversedLoop rest out = out ++ rest.reverse := by
  induction hn : rest.length generalizing rest out with
  | zero =>
    rw [List.length_eq_zero_iff] at hn; subst hn
    rw [reversedLoop]; simp [pop]
  | succ n ih =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨ys, y, rfl⟩
    · simp at hn
    · rw [List.concat_eq_append] at *
      have hp : pop (ys ++ [y]) = some (y, ys) := pop_push ys y
      rw [reversedLoop]
      split
      · rename_i h; rw [hp] at h; cases h
      · rename_i h; rw [hp] at h; cases h
        rw [ih ys _ (by simpa using hn)]
        simp [push]

theorem reversed_eq (xs : List T) : reversed xs = xs.reverse := by
  simp [reversed, reversedLoop_eq]

/-! ## `enumerate` -/

theorem enumerate_loop (start : Int) (xs : List T) (out : List (Int × T)) :
    (forIn xs out fun x out => do
      let i ← IntTy.i64.checked (start + len out)
      pure (.yield (push out (i, x)))) =
    if ∀ i : Nat, i < xs.length → IntTy.i64.Contains (start + len out + i) then
      .ok (out ++ xs.mapIdx fun i x => (start + len out + i, x))
    else .error ⟨.overflow, none⟩ := by
  induction xs generalizing out with
  | nil => simp; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    by_cases h0 : IntTy.i64.Contains (start + len out)
    · have hs : ∀ i : Nat, start + len (push out (start + len out, x)) + (i : Int) =
          start + len out + ((i + 1 : Nat) : Int) := by intro i; rw [len_push]; omega
      simp only [IntTy.checked_ok h0]
      change (forIn xs (push out (start + len out, x)) _ : Except Panic _) = _
      rw [ih]
      simp only [hs]
      by_cases h : ∀ i : Nat, i < xs.length → IntTy.i64.Contains (start + len out + ((i + 1 : Nat) : Int))
      · rw [ite_eq_left h, ite_eq_left]
        · simp [push, List.mapIdx_cons]
        · intro i hi
          cases i with
          | zero => simpa using h0
          | succ i => exact h i (by simpa using hi)
      · rw [ite_eq_right h, ite_eq_right]
        exact fun h' => h fun i hi => h' (i + 1) (by simpa using hi)
    · rw [ite_eq_right fun h => h0 (by simpa using h 0 (by simp))]
      simp only [IntTy.checked_error h0]
      rfl

theorem enumerate_eq (xs : List T) (start : Int) : enumerate xs start =
    if ∀ i : Nat, i < xs.length → IntTy.i64.Contains (start + i) then
      .ok (xs.mapIdx fun i x => (start + i, x))
    else .error ⟨.overflow, none⟩ := by
  have := (bind_pure _).trans (enumerate_loop start xs [])
  simp only [len, List.length_nil, Int.natCast_zero, Int.add_zero, List.nil_append] at this
  exact this

/-- `enumerate(start)` pairs each element with its index plus `start` (std.list-slicing). -/
theorem enumerate_ok {xs : List T} {start : Int}
    (h : ∀ i : Nat, i < xs.length → IntTy.i64.Contains (start + i)) :
    enumerate xs start = .ok (xs.mapIdx fun i x => (start + i, x)) := by
  rw [enumerate_eq, ite_eq_left h]

/-- `enumerate` panics, with `overflow`, exactly when an index plus `start` leaves `i64`
(std.list-slicing). -/
theorem enumerate_panics {xs : List T} {start : Int} {p : Panic} :
    enumerate xs start = .error p ↔
      (∃ i : Nat, i < xs.length ∧ ¬ IntTy.i64.Contains (start + i)) ∧ p = ⟨.overflow, none⟩ := by
  rw [enumerate_eq]
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro ⟨i, hi, h'⟩; exact absurd (h i hi) h'
  · rename_i h
    simp only [Classical.not_forall] at h
    obtain ⟨i, hi, h⟩ := h
    simp only [Except.error.injEq]
    exact ⟨fun h' => ⟨⟨i, hi, h⟩, h'.symm⟩, fun h' => h'.2.symm⟩

/-! ## `chunks` and `windows` -/

/-- The consecutive pieces of `k + 1` elements, the last one shorter when they don't divide the
length. -/
def pieces (k : Nat) (xs : List T) : List (List T) :=
  if h : xs = [] then [] else xs.take (k + 1) :: pieces k (xs.drop (k + 1))
termination_by xs.length
decreasing_by
  have := List.length_pos_iff.2 h
  simp only [List.length_drop]; omega

theorem flatten_pieces (k : Nat) (xs : List T) : (pieces k xs).flatten = xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    rw [pieces]
    split
    · simp_all
    · rename_i h
      have := List.length_pos_iff.2 h
      rw [List.flatten_cons, ih _ _ _ rfl, List.take_append_drop]
      simp only [List.length_drop]; omega

/-- No piece is empty or longer than the size, and every one before the last has the size. -/
theorem length_pieces (k : Nat) (xs : List T) :
    (∀ c ∈ pieces k xs, 0 < c.length ∧ c.length ≤ k + 1) ∧
      ∀ c ∈ (pieces k xs).dropLast, c.length = k + 1 := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    rw [pieces]
    split
    · simp
    · rename_i h
      have hp := List.length_pos_iff.2 h
      have ih := ih (xs.drop (k + 1)).length (by simp only [List.length_drop]; omega) _ rfl
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · simp only [List.length_take]; omega
        · exact ih.1 c hc
      · by_cases hd : pieces k (xs.drop (k + 1)) = []
        · simp [hd] at hc
        · rw [List.dropLast_cons_of_ne_nil hd] at hc
          rcases List.mem_cons.1 hc with rfl | hc
          · have : xs.drop (k + 1) ≠ [] := by
              intro h'; rw [h', pieces] at hd; simp at hd
            have := List.length_pos_iff.2 this
            simp only [List.length_take, List.length_drop] at *; omega
          · exact ih.2 c hc

theorem chunks_loop (k : Nat) (xs : List T) (out : List (List T)) (chunk : List T)
    (hc : chunk.length ≤ k) :
    (forIn (m := Except Panic) xs (out, chunk) fun x s =>
      if len (push s.2 x) = ((k + 1 : Nat) : Int) then pure (.yield (push s.1 (push s.2 x), []))
      else pure (.yield (s.1, push s.2 x))) >>= (fun s =>
        if (!s.2.isEmpty) = true then pure (push s.1 s.2) else pure s.1) =
      .ok (out ++ pieces k (chunk ++ xs)) := by
  induction xs generalizing out chunk with
  | nil =>
    simp only [List.forIn_nil, pure_bind, List.append_nil]
    rw [pieces]
    cases chunk with
    | nil => simp; rfl
    | cons c cs =>
      have h1 : (c :: cs).take (k + 1) = c :: cs := List.take_of_length_le (by omega)
      have h2 : (c :: cs).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [h1, h2, pieces]
      simp [push]; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hl : (push chunk x).length = chunk.length + 1 := by simp [push]
    have ha : chunk ++ x :: xs = push chunk x ++ xs := by simp [push]
    by_cases h : chunk.length = k
    · have hc : len (push chunk x) = ((k + 1 : Nat) : Int) := by simp only [len, hl]; omega
      simp only [hc, ↓reduceIte, pure_bind]
      rw [ih _ _ (Nat.zero_le _), ha]
      conv => rhs; rw [pieces]
      rw [dite_eq_right (by simp [push]), List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega)]
      simp [push]
    · have hc : ¬ len (push chunk x) = ((k + 1 : Nat) : Int) := by simp only [len, hl]; omega
      simp only [hc, ↓reduceIte, pure_bind]
      rw [ih _ _ (by omega), ha]

/-- `chunks(n)` gives consecutive pieces of `n` elements, the last one shorter when `n` doesn't
divide the length: together they are the list (`flatten_pieces`), and `length_pieces` gives
their lengths (std.list-slicing). -/
theorem chunks_ok (xs : List T) {n : Int} (h : 1 ≤ n) :
    chunks xs n = .ok (pieces (n.toNat - 1) xs) := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = ((k + 1 : Nat) : Int) := ⟨n.toNat - 1, by omega⟩
  have := chunks_loop k xs [] [] (Nat.zero_le _)
  simp only [List.nil_append] at this
  unfold chunks
  rw [ite_eq_right (by omega)]
  simpa using this

/-- `chunks(n)` panics exactly when `n < 1`, with its message (std.list-slicing). -/
theorem chunks_panics {xs : List T} {n : Int} {p : Panic} :
    chunks xs n = .error p ↔
      n < 1 ∧ p = .explicit s!"chunks needs a size of at least 1, not {n}" := by
  by_cases h : n < 1
  · have : chunks xs n = .error (.explicit s!"chunks needs a size of at least 1, not {n}") := by
      unfold chunks; rw [ite_eq_left h]; rfl
    simp [this, h, eq_comm]
  · simp [chunks_ok xs (show 1 ≤ n by omega), h]

/-- Every run of `k + 1` consecutive elements, in order. -/
def runs (k : Nat) : List T → List (List T)
  | [] => []
  | x :: xs => if k ≤ xs.length then (x :: xs.take k) :: runs k xs else []

theorem runs_eq (k : Nat) (xs : List T) :
    runs k xs = (List.range (xs.length - k)).map fun i => (xs.drop i).take (k + 1) := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    unfold runs
    split
    · rename_i h
      rw [List.length_cons, Nat.succ_sub h, List.range_succ_eq_map]
      simp [ih, Function.comp_def]
    · rename_i h
      rw [List.length_cons, show xs.length + 1 - k = 0 by omega]; rfl

theorem runs_short {k : Nat} {xs : List T} (h : xs.length ≤ k) : runs k xs = [] := by
  rw [runs_eq, show xs.length - k = 0 by omega]; rfl

/-- What the window keeps for the next element: all of it but the first when it is full. -/
def kept' (k : Nat) (w : List T) : List T := if w.length = k + 1 then w.drop 1 else w

theorem windows_loop (k : Nat) {b : T → List (List T) × List T →
      Except Panic (ForInStep (List (List T) × List T))}
    (h : ∀ x out w, b x (out, w) =
      let w := if len (push w x) > ((k + 1 : Nat) : Int) then skip (push w x) 1 else push w x
      if len w = ((k + 1 : Nat) : Int) then pure (.yield (push out w, w))
      else pure (.yield (out, w)))
    (xs : List T) (out : List (List T)) (w : List T) (hw : w.length ≤ k + 1) :
    (forIn xs (out, w) b >>= fun s => pure s.1) = .ok (out ++ runs k (kept' k w ++ xs)) := by
  have hk : ∀ {w : List T}, w.length ≤ k + 1 → (kept' k w).length ≤ k := by
    intro w hw
    unfold kept'
    split
    · rw [List.length_drop]; omega
    · omega
  induction xs generalizing out w with
  | nil =>
    rw [runs_short (by simpa using hk hw)]
    simp; rfl
  | cons x xs ih =>
    have hk := hk hw
    have hnew : (if len (push w x) > ((k + 1 : Nat) : Int) then skip (push w x) 1
        else push w x) = push (kept' k w) x := by
      have hl : len (push w x) = ((w.length + 1 : Nat) : Int) := by simp [len, push]
      unfold kept'
      by_cases h : w.length = k + 1
      · rw [ite_eq_left (by omega), ite_eq_left h, skip_eq]
        cases w with
        | nil => simp at h
        | cons a w => simp [push]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    simp only [List.forIn_cons, h, hnew]
    generalize kept' k w = v at *
    have hl : (push v x).length = v.length + 1 := by simp [push]
    have ha : v ++ x :: xs = push v x ++ xs := by simp [push]
    by_cases h : v.length = k
    · have hc : len (push v x) = ((k + 1 : Nat) : Int) := by simp only [len, hl]; omega
      simp only [hc, ↓reduceIte, pure_bind]
      rw [ih _ _ (by omega), ha]
      have hv : kept' k (push v x) = (push v x).drop 1 := ite_eq_left (by omega)
      rw [hv]
      cases hp : push v x with
      | nil => simp [push] at hp
      | cons a u =>
        rw [hp] at hl
        have hu : u.length = k := by simpa [h] using hl
        simp only [List.drop_succ_cons, List.drop_zero, List.cons_append]
        conv => rhs; rw [runs]
        rw [ite_eq_left (by simp [hu]), ← hu, List.take_left]
        simp [push]
    · have hv : kept' k (push v x) = push v x := ite_eq_right (by omega)
      have hc : ¬ len (push v x) = ((k + 1 : Nat) : Int) := by simp only [len, hl]; omega
      simp only [hc, ↓reduceIte, pure_bind]
      rw [ih _ _ (by omega), ha, hv]

/-- `windows(n)` gives every run of `n` consecutive elements, in order, so none when the list is
shorter than `n` (std.list-slicing). -/
theorem windows_ok (xs : List T) {n : Int} (h : 1 ≤ n) :
    windows xs n =
      .ok ((List.range (xs.length + 1 - n.toNat)).map fun i => (xs.drop i).take n.toNat) := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = ((k + 1 : Nat) : Int) := ⟨n.toNat - 1, by omega⟩
  unfold windows
  rw [ite_eq_right (by omega)]
  refine (windows_loop k (by intro x out w; simp only []; split <;> rfl) xs [] []
    (Nat.zero_le _)).trans ?_
  simp [kept', runs_eq, Nat.add_sub_add_right]

/-- `windows(n)` panics exactly when `n < 1`, with its message (std.list-slicing). -/
theorem windows_panics {xs : List T} {n : Int} {p : Panic} :
    windows xs n = .error p ↔
      n < 1 ∧ p = .explicit s!"windows needs a size of at least 1, not {n}" := by
  by_cases h : n < 1
  · have : windows xs n = .error (.explicit s!"windows needs a size of at least 1, not {n}") := by
      unfold windows; rw [ite_eq_left h]; rfl
    simp [this, h, eq_comm]
  · simp [windows_ok xs (show 1 ≤ n by omega), h]

end Stilt.Library.Lists
