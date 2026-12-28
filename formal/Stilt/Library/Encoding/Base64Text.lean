import Stilt.Library.Encoding.Base64

/-!
# The base64 of `std.encoding`

`to_base64` and `to_base64_url` write what `groups` writes with nothing in the spare bits, and
`from_base64` and `from_base64_url` read exactly what it writes, whatever the spare bits
(std.encoding).
-/

namespace Stilt.Library.Encoding

/-- The bytes that four digits hold. -/
theorem group_bytes {p q r s : Nat} (hp : p < 64) (hq : q < 64) (hr : r < 64) (hs : s < 64) :
    let group := (((0 <<< 6 ||| p) <<< 6 ||| q) <<< 6 ||| r) <<< 6 ||| s
    (group >>> (16 - 8 * 0)) % 256 = p * 4 + q / 16 ∧
      (group >>> (16 - 8 * 1)) % 256 = q % 16 * 16 + r / 4 ∧
      (group >>> (16 - 8 * 2)) % 256 = r % 4 * 64 + s := by
  have hg : (((0 <<< 6 ||| p) <<< 6 ||| q) <<< 6 ||| r) <<< 6 ||| s =
      p * 262144 + q * 4096 + r * 64 + s := by
    rw [or_byte (show p < 2 ^ 6 by omega), or_byte (show q < 2 ^ 6 by omega),
      or_byte (show r < 2 ^ 6 by omega), or_byte (show s < 2 ^ 6 by omega)]
    omega
  simp only [hg, Nat.shiftRight_eq_div_pow]
  omega

/-- The loop of `unbase64`, as the groups it appends. -/
theorem unbase64_loop (b : List Nat) (plus slash : Nat) :
    unbase64 b plus slash = if b.length % 4 = 1 then none else
      ((List.range ((b.length + 3) / 4)).mapM (unbase64Group b plus slash)).map List.flatten := by
  have loop : ∀ (l : List Nat) (out : List Nat) (f : Nat → List Nat → Option (ForInStep (List Nat))),
      (∀ x s, f x s = (unbase64Group b plus slash x).map fun g => .yield (s ++ g)) →
      forIn l out f = (l.mapM (unbase64Group b plus slash)).map fun gs => out ++ gs.flatten := by
    intro l
    induction l with
    | nil => intro out f _; simp
    | cons x l ih =>
      intro out f h
      simp only [List.forIn_cons, h, List.mapM_cons]
      cases unbase64Group b plus slash x with
      | none => rfl
      | some g =>
        have := ih (out ++ g) f h
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, this]
        cases l.mapM (unbase64Group b plus slash) <;> simp
  unfold unbase64
  split
  · rfl
  · refine (congrArg (· >>= _) (loop _ [] _ (by
      intro x s; cases unbase64Group b plus slash x <;> rfl))).trans ?_
    cases List.mapM (unbase64Group b plus slash) (List.range ((b.length + 3) / 4)) <;> simp

/-- `unbase64` gives what `decode` gives. -/
theorem unbase64_eq {plus slash : Nat} (b : List Nat) :
    unbase64 b plus slash = decode (base64Value plus slash) b := by
  rw [unbase64_loop]
  have low : ∀ {c v : Nat}, base64Value plus slash c = some v → v < 64 := fun h => (digit_value h).2
  have shift : ∀ (a b c d : Nat) (rest : List Nat) (start : Nat),
      unbase64Group (a :: b :: c :: d :: rest) plus slash (start + 1) =
        unbase64Group rest plus slash start := by
    intro a b c d rest start
    have hg : ∀ k, (a :: b :: c :: d :: rest)[4 * (start + 1) + k]? = rest[4 * start + k]? := by
      intro k; rw [show 4 * (start + 1) + k = 4 * start + k + 4 by omega]; rfl
    have hl : (a :: b :: c :: d :: rest).length - 4 * (start + 1) = rest.length - 4 * start := by
      simp only [List.length_cons]; omega
    simp only [unbase64Group, hg, hl]
  fun_induction decode (base64Value plus slash) b with
  | case1 a b c d rest ih =>
    have hm : (a :: b :: c :: d :: rest).length % 4 = rest.length % 4 := by
      simp only [List.length_cons]; omega
    have hr : List.range (((a :: b :: c :: d :: rest).length + 3) / 4) =
        0 :: (List.range ((rest.length + 3) / 4)).map (· + 1) := by
      have := range_groups (k := 4) (by decide) (a :: b :: c :: d :: rest).length (by simp)
      simpa using this
    have hs : ∀ l : List Nat, (l.map (· + 1)).mapM
        (unbase64Group (a :: b :: c :: d :: rest) plus slash) = l.mapM (unbase64Group rest plus slash) := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons, List.mapM_cons, shift, ih]
    have hn : min ((a :: b :: c :: d :: rest).length - 4 * 0) 4 = 4 := by
      simp only [List.length_cons]; omega
    have h0 : unbase64Group (a :: b :: c :: d :: rest) plus slash 0 = (do
        let p ← base64Value plus slash a
        let q ← base64Value plus slash b
        let r ← base64Value plus slash c
        let s ← base64Value plus slash d
        return [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s]) := by
      simp only [unbase64Group, hn, List.range, List.range.loop, List.foldlM_cons, List.foldlM_nil,
        bind_assoc, pure_bind, List.map_cons, List.map_nil, Nat.mul_zero, Nat.zero_add,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceLT, ↓reduceIte]
      cases h1 : base64Value plus slash a with
      | none => rfl
      | some p =>
        cases h2 : base64Value plus slash b with
        | none => rfl
        | some q =>
          cases h3 : base64Value plus slash c with
          | none => rfl
          | some r =>
            cases h4 : base64Value plus slash d with
            | none => rfl
            | some s =>
              obtain ⟨e1, e2, e3⟩ := group_bytes (low h1) (low h2) (low h3) (low h4)
              simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
                List.cons.injEq, and_true]
              exact ⟨e1, e2, e3⟩
    rw [hm, hr, List.mapM_cons, hs, h0, ← ih]
    by_cases h1 : rest.length % 4 = 1
    · simp only [h1, ↓reduceIte]
      cases base64Value plus slash a <;> cases base64Value plus slash b <;>
        cases base64Value plus slash c <;> cases base64Value plus slash d <;> rfl
    · simp only [h1, ↓reduceIte]
      cases base64Value plus slash a <;> cases base64Value plus slash b <;>
        cases base64Value plus slash c <;> cases base64Value plus slash d <;>
        cases (List.range ((rest.length + 3) / 4)).mapM (unbase64Group rest plus slash) <;> rfl
  | case2 a b c =>
    have hr : List.range (([a, b, c].length + 3) / 4) = [0] := by simp [List.range, List.range.loop]
    have hn : min ([a, b, c].length - 4 * 0) 4 = 3 := rfl
    rw [hr, ite_eq_right (by simp)]
    simp only [List.mapM_cons, List.mapM_nil, unbase64Group, hn, List.range, List.range.loop,
      List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind, List.map_cons, List.map_nil,
      Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    cases h1 : base64Value plus slash a with
    | none => rfl
    | some p =>
      cases h2 : base64Value plus slash b with
      | none => rfl
      | some q =>
        cases h3 : base64Value plus slash c with
        | none => rfl
        | some r =>
          obtain ⟨e1, e2, -⟩ := group_bytes (low h1) (low h2) (low h3) (show 0 < 64 by omega)
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
            Option.some.injEq, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.cons.injEq, and_true]
          exact ⟨e1, e2⟩
  | case3 a b =>
    have hr : List.range (([a, b].length + 3) / 4) = [0] := by simp [List.range, List.range.loop]
    have hn : min ([a, b].length - 4 * 0) 4 = 2 := rfl
    rw [hr, ite_eq_right (by simp)]
    simp only [List.mapM_cons, List.mapM_nil, unbase64Group, hn, List.range, List.range.loop,
      List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind, List.map_cons, List.map_nil,
      Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    cases h1 : base64Value plus slash a with
    | none => rfl
    | some p =>
      cases h2 : base64Value plus slash b with
      | none => rfl
      | some q =>
        obtain ⟨e1, -, -⟩ := group_bytes (low h1) (low h2) (show 0 < 64 by omega) (show 0 < 64 by omega)
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
          Option.some.injEq, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.cons.injEq, and_true]
        exact e1
  | case4 a => rfl
  | case5 => rfl

/-! ## For URLs -/

theorem toBase64Url_eq {bytes : List Nat} (h : Bytes bytes) :
    toBase64Url bytes = groups 45 95 false 0 bytes := base64_eq h

/-- `from_base64_url` reads exactly what `to_base64_url` writes, but for the bits of the last
digit that hold no bit of a byte (std.encoding). -/
theorem fromBase64Url_iff {t bytes : List Nat} :
    fromBase64Url t = some bytes ↔
      Bytes bytes ∧ ∃ extra < spare bytes, t = groups 45 95 false extra bytes := by
  rw [fromBase64Url, unbase64_eq, decode_iff signs.2]

theorem spare_pos (bytes : List Nat) : 0 < spare bytes := by
  unfold spare; repeat' split
  all_goals omega

/-- What `to_base64_url` writes, `from_base64_url` reads back (std.encoding). -/
theorem fromBase64Url_toBase64Url {bytes : List Nat} (h : Bytes bytes) :
    fromBase64Url (toBase64Url bytes) = some bytes :=
  fromBase64Url_iff.2 ⟨h, 0, spare_pos bytes, toBase64Url_eq h⟩

/-! ## With padding -/

/-- The number of `=` that end a text of these bytes. -/
def padding (bytes : List Nat) : Nat := (3 - bytes.length % 3) % 3

theorem encode_padded (plus slash extra : Nat) (bytes : List Nat) :
    groups plus slash true extra bytes =
      groups plus slash false extra bytes ++ List.replicate (padding bytes) 61 := by
  fun_induction groups plus slash true extra bytes with
  | case1 a b c rest ih =>
    have : padding (a :: b :: c :: rest) = padding rest := by
      simp only [padding, List.length_cons]; omega
    rw [this, groups, ih, List.append_assoc]
  | case2 a b => rfl
  | case3 a => rfl
  | case4 => rfl

/-- The digits come in fours, but for the last bytes. -/
theorem length_encode (plus slash extra : Nat) (bytes : List Nat) :
    (groups plus slash false extra bytes).length + padding bytes = 4 * ((bytes.length + 2) / 3) := by
  fun_induction groups plus slash false extra bytes with
  | case1 a b c rest ih =>
    have : padding (a :: b :: c :: rest) = padding rest := by
      simp only [padding, List.length_cons]; omega
    rw [this]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  | case2 a b => simp [padding]
  | case3 a => simp [padding]
  | case4 => rfl

/-- No digit is a `=`. -/
theorem encode_ne {plus slash extra : Nat} (hs : Signs plus slash) {bytes : List Nat}
    (hb : Bytes bytes) (he : extra < spare bytes) :
    ∀ c ∈ groups plus slash false extra bytes, c ≠ 61 := by
  have h := (decode_iff hs).2 ⟨hb, extra, he, rfl⟩
  have : ∀ (t : List Nat) (r : List Nat), decode (base64Value plus slash) t = some r → ∀ c ∈ t, c ≠ 61 := by
    intro t
    have no : ∀ {v}, base64Value plus slash 61 ≠ some v := by
      intro v hv
      have := (digit_value hv)
      have h61 := (value_digit hs this.2).2
      exact h61 this.1
    fun_induction decode (base64Value plus slash) t with
    | case1 a b c d rest ih =>
      intro r h x hx hx1
      subst hx1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vc, hc, vd, hd, bs, hbs, -⟩ := h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx
      · exact no ha
      · exact no hb
      · exact no hc
      · exact no hd
      · exact ih bs hbs 61 hx rfl
    | case2 a b c =>
      intro r h x hx hx1
      subst hx1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, vc, hc, -⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact no ha
      · exact no hb
      · exact no hc
    | case3 a b =>
      intro r h x hx hx1
      subst hx1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨va, ha, vb, hb, -⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact no ha
      · exact no hb
    | case4 => intro r h; cases h
    | case5 => intro r h x hx; cases hx
  exact this _ _ h

/-- `from_base64` takes off the `=` at the end of a text, two at most. -/
theorem digitsEnd_spec (b : List Nat) :
    ∃ u j, j ≤ 2 ∧ b = u ++ List.replicate j 61 ∧ digitsEnd b = u.length := by
  have turn : ∀ (e j : Nat), e ≤ b.length → b.drop e = List.replicate j 61 →
      ∃ e' j', e' ≤ b.length ∧ j' ≤ j + 1 ∧ b.drop e' = List.replicate j' 61 ∧
        (if e > 0 ∧ b[e - 1]? = some 61 then e - 1 else e) = e' := by
    intro e j he hd
    by_cases h : e > 0 ∧ b[e - 1]? = some 61
    · refine ⟨e - 1, j + 1, by omega, Nat.le_refl _, ?_, ite_eq_left h⟩
      have hlt : e - 1 < b.length := by omega
      have hx : b[e - 1] = 61 := by simpa [List.getElem?_eq_getElem hlt] using h.2
      rw [List.drop_eq_getElem_cons hlt, hx, show e - 1 + 1 = e by omega, hd]; rfl
    · exact ⟨e, j, he, by omega, hd, ite_eq_right h⟩
  obtain ⟨e1, j1, h1, h2, h3, h4⟩ := turn b.length 0 (Nat.le_refl _) (by simp)
  obtain ⟨e2, j2, g1, g2, g3, g4⟩ := turn e1 j1 h1 h3
  refine ⟨b.take e2, j2, by omega, by rw [← g3, List.take_append_drop], ?_⟩
  rw [List.length_take, Nat.min_eq_left g1, ← g4, ← h4]; rfl

theorem digitsEnd_padded {u : List Nat} (hu : ∀ c ∈ u, c ≠ 61) {j : Nat} (hj : j ≤ 2) :
    digitsEnd (u ++ List.replicate j 61) = u.length := by
  have stay : (if u.length > 0 ∧ (u ++ List.replicate j 61)[u.length - 1]? = some 61 then
      u.length - 1 else u.length) = u.length := by
    refine ite_eq_right fun h => ?_
    rw [List.getElem?_append_left (by omega)] at h
    exact hu _ (List.mem_of_getElem? h.2) rfl
  have go : ∀ k < j, (if u.length + k + 1 > 0 ∧
      (u ++ List.replicate j 61)[u.length + k + 1 - 1]? = some 61 then
      u.length + k + 1 - 1 else u.length + k + 1) = u.length + k := by
    intro k hk
    refine (ite_eq_left ⟨by omega, ?_⟩).trans (by omega)
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    exact ite_eq_left (by omega)
  have two : digitsEnd (u ++ List.replicate j 61) =
      (fun e => if e > 0 ∧ (u ++ List.replicate j 61)[e - 1]? = some 61 then e - 1 else e)
        ((fun e => if e > 0 ∧ (u ++ List.replicate j 61)[e - 1]? = some 61 then e - 1 else e)
          (u.length + j)) := by
    rw [digitsEnd, List.length_append, List.length_replicate]; rfl
  rw [two]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.add_zero, stay]
  · have := go 0 (by omega)
    simp only [Nat.add_zero] at this
    simp only [this, stay]
  · have h1 := go 1 (by omega)
    have h0 := go 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [show u.length + 2 = u.length + 1 + 1 from rfl, h1, h0]

theorem toBase64_eq {bytes : List Nat} (h : Bytes bytes) :
    toBase64 bytes = groups 43 47 true 0 bytes := base64_eq h

/-- `from_base64` reads exactly what `to_base64` writes, but for the bits of the last digit that
hold no bit of a byte: a multiple of four characters, with the `=` that its bytes need
(std.encoding). -/
theorem fromBase64_iff {t bytes : List Nat} :
    fromBase64 t = some bytes ↔
      Bytes bytes ∧ ∃ extra < spare bytes, t = groups 43 47 true extra bytes := by
  unfold fromBase64
  constructor
  · intro h
    split at h
    · cases h
    · rename_i h4
      obtain ⟨u, j, hj, rfl, he⟩ := digitsEnd_spec t
      rw [he, List.take_left, unbase64_eq, decode_iff signs.1] at h
      obtain ⟨hb, extra, hx, rfl⟩ := h
      refine ⟨hb, extra, hx, ?_⟩
      rw [encode_padded]
      have hl := length_encode 43 47 extra bytes
      have hp : padding bytes < 3 := Nat.mod_lt _ (by decide)
      rw [List.length_append, List.length_replicate] at h4
      rw [show j = padding bytes by omega]
  · rintro ⟨hb, extra, hx, rfl⟩
    have hl := length_encode 43 47 extra bytes
    have hp : padding bytes < 3 := Nat.mod_lt _ (by decide)
    rw [encode_padded, ite_eq_right (by rw [List.length_append, List.length_replicate, hl]; omega),
      digitsEnd_padded (encode_ne signs.1 hb hx) (by omega), List.take_left, unbase64_eq,
      decode_iff signs.1]
    exact ⟨hb, extra, hx, rfl⟩

/-- What `to_base64` writes, `from_base64` reads back (std.encoding). -/
theorem fromBase64_toBase64 {bytes : List Nat} (h : Bytes bytes) :
    fromBase64 (toBase64 bytes) = some bytes :=
  fromBase64_iff.2 ⟨h, 0, spare_pos bytes, toBase64_eq h⟩

/-- The examples of the source, and texts that each reader rejects. -/
example : toBase64 [77, 97, 110] = [84, 87, 70, 117] ∧ toBase64 [77, 97] = [84, 87, 69, 61] ∧
    toBase64 [] = [] ∧ toBase64Url [251, 255] = [45, 95, 56] := by decide

example : fromBase64 [84, 87, 69, 61] = some [77, 97] ∧ fromBase64 [84, 87, 69] = none ∧
    fromBase64 [84, 64, 69, 61] = none ∧ fromBase64 [84, 87, 70, 61] = some [77, 97] ∧
    fromBase64 [84, 61, 61, 61] = none ∧ fromBase64Url [45, 95, 56] = some [251, 255] ∧
    fromBase64Url [45, 95, 56, 61] = none ∧ fromBase64Url [45] = none := by decide

end Stilt.Library.Encoding
