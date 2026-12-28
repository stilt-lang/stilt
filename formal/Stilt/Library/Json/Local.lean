import Stilt.Library.Json.Errors

/-!
# Each part of the parser looks one byte ahead

A reader of `std.json` looks at one byte more than it takes, so what it does depends on
nothing after that byte (`LocalAt`). This module proves it of the words, the numbers and the
strings, and `Stilt.Library.Json.Position` of the values and of `parse`.
-/

namespace Stilt.Library.Json

variable {A B : Type}

/-- The bytes left, or those where a reader failed. -/
def left : Read A → List Nat
  | .ok p => p.2
  | .error e => e

/-- The same outcome with other bytes left. -/
def moved : Read A → List Nat → Read A
  | .ok p, s => .ok (p.1, s)
  | .error _, s => .error s

/-- What `f` does at `r` depends only on the bytes that it takes and on the next one. -/
def LocalAt (f : List Nat → Read A) (r : List Nat) : Prop :=
  ∃ p, r = p ++ left (f r) ∧
    ∀ c e x, left (f r) = c :: e → f (p ++ c :: x) = moved (f r) (c :: x)

theorem LocalAt.ok (a : A) (r : List Nat) : LocalAt (fun r => .ok (a, r)) r :=
  ⟨[], rfl, fun _ _ _ _ => rfl⟩

theorem LocalAt.error (r : List Nat) : LocalAt (fun r => (.error r : Read A)) r :=
  ⟨[], rfl, fun _ _ _ _ => rfl⟩

theorem LocalAt.bind {f : List Nat → Read A} {g : A → List Nat → Read B} {r : List Nat}
    (hf : LocalAt f r) (hg : ∀ a s, f r = .ok (a, s) → LocalAt (g a) s) :
    LocalAt (fun r => f r >>= fun p => g p.1 p.2) r := by
  obtain ⟨p, hp, h⟩ := hf
  cases hr : f r with
  | error e =>
    rw [hr] at hp h
    have hF : (f r >>= fun p => g p.1 p.2) = .error e := by rw [hr]; rfl
    refine ⟨p, ?_, fun c e' x he => ?_⟩
    · show r = p ++ left (f r >>= fun p => g p.1 p.2)
      rw [hF]; exact hp
    · have he : left (f r >>= fun p => g p.1 p.2) = c :: e' := he
      rw [hF] at he
      show (f (p ++ c :: x) >>= fun p => g p.1 p.2) = moved (f r >>= fun p => g p.1 p.2) (c :: x)
      rw [hF, h c e' x he]; rfl
  | ok q =>
    obtain ⟨a, s⟩ := q
    rw [hr] at hp h
    obtain ⟨q, hq, h'⟩ := hg a s hr
    have hF : (f r >>= fun p => g p.1 p.2) = g a s := by rw [hr]; rfl
    refine ⟨p ++ q, ?_, fun c e x he => ?_⟩
    · show r = p ++ q ++ left (f r >>= fun p => g p.1 p.2)
      rw [hF, List.append_assoc, ← hq]; exact hp
    · have he : left (f r >>= fun p => g p.1 p.2) = c :: e := he
      rw [hF] at he
      show (f (p ++ q ++ c :: x) >>= fun p => g p.1 p.2) =
        moved (f r >>= fun p => g p.1 p.2) (c :: x)
      rw [hF, List.append_assoc]
      have : f (p ++ (q ++ c :: x)) = .ok (a, q ++ c :: x) := by
        cases q with
        | nil => exact h c e x (by show s = _; rw [hq, he]; rfl)
        | cons b q => exact h b (q ++ c :: e) (q ++ c :: x) (by show s = _; rw [hq, he]; rfl)
      rw [this]
      exact h' c e x he

theorem LocalAt.map {f : List Nat → Read A} {g : A → B} {r : List Nat} (hf : LocalAt f r) :
    LocalAt (fun r => (f r).map fun p => (g p.1, p.2)) r := by
  have := hf.bind (g := fun a s => .ok (g a, s)) fun a s _ => .ok _ _
  have he : (fun r => (f r).map fun p => (g p.1, p.2)) =
      fun r => f r >>= fun p => .ok (g p.1, p.2) := by
    funext r; cases f r <;> rfl
  rw [he]; exact this

theorem LocalAt.peek {f : Nat → List Nat → Read A} {r : List Nat} (h : LocalAt (f (peek r)) r) :
    LocalAt (fun r => f (Json.peek r) r) r := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, fun c e x he => ?_⟩
  have hk : Json.peek (p ++ c :: x) = Json.peek r := by
    conv => rhs; rw [hp]
    dsimp only at he
    rw [he]
    cases p <;> rfl
  dsimp only
  rw [hk]; exact h c e x he

theorem LocalAt.ite {P : Prop} [Decidable P] {f g : List Nat → Read A} {r : List Nat}
    (hf : P → LocalAt f r) (hg : ¬ P → LocalAt g r) :
    LocalAt (fun r => if P then f r else g r) r := by
  by_cases h : P
  · simp only [ite_eq_left h]; exact hf h
  · simp only [ite_eq_right h]; exact hg h

theorem LocalAt.tail {f : List Nat → Read A} {r : List Nat} (h : LocalAt f r.tail) :
    LocalAt (fun r => f r.tail) r := by
  obtain ⟨p, hp, h⟩ := h
  cases r with
  | nil =>
    have : p = [] ∧ left (f []) = [] := List.append_eq_nil_iff.1 hp.symm
    exact ⟨[], this.2.symm, fun c e x he => by
      have he : left (f []) = c :: e := he
      rw [this.2] at he; cases he⟩
  | cons b r => exact ⟨b :: p, congrArg (b :: ·) hp, h⟩

theorem LocalAt.space {f : List Nat → Read A} {r : List Nat} (h : LocalAt f (space r)) :
    LocalAt (fun r => f (Json.space r)) r := by
  obtain ⟨a, ha, hr, hs⟩ := space_spec r
  obtain ⟨p, hp, h⟩ := h
  refine ⟨a ++ p, by rw [List.append_assoc, ← hp]; exact hr, fun c e x he => ?_⟩
  have hst : Stops isSpace (p ++ c :: x) := by
    dsimp only at he
    rw [hp, he] at hs
    cases p with
    | nil => exact hs
    | cons b p => exact hs
  dsimp only
  rw [List.append_assoc, space_append ha hst]
  exact h c e x he

/-! ## Each reader is local -/

theorem word_local (w r : List Nat) : LocalAt (word w) r := by
  induction w generalizing r with
  | nil => exact .ok _ _
  | cons b w ih =>
    exact .peek (f := fun c r => if c ≠ b then .error r else word w r.tail)
      (.ite (fun _ => .error _) fun _ => .tail (ih _))

theorem digits_local (r : List Nat) : LocalAt digits r := by
  refine .peek (f := fun c r => if isDigit c = true then .ok ((), skipDigits r) else .error r)
    (.ite (fun _ => ?_) fun _ => .error _)
  obtain ⟨ds, hd, hr, hs⟩ := skipDigits_spec r
  refine ⟨ds, hr, fun c e x he => ?_⟩
  have he : skipDigits r = c :: e := he
  rw [he] at hs
  show Except.ok ((), skipDigits (ds ++ c :: x)) = Except.ok ((), c :: x)
  rw [skipDigits_append hd (r := c :: x) hs]

/-- `number` without the bytes that it keeps. -/
def scan (r : List Nat) : Read Unit :=
  whole (if peek r = 45 then r.tail else r) >>= fun p =>
  fraction p.2 >>= fun p => exponent p.2

theorem scan_local (r : List Nat) : LocalAt scan r := by
  have hw : ∀ r, LocalAt whole r := fun r =>
    .peek (f := fun c r => if c = 48 then .ok ((), r.tail) else digits r)
      (.ite (fun _ => .tail (.ok _ _)) fun _ => digits_local _)
  refine .bind (f := fun r => whole (if peek r = 45 then r.tail else r))
    (g := fun _ r => fraction r >>= fun p => exponent p.2) ?_ fun _ s _ => ?_
  · have := LocalAt.peek (r := r) (f := fun c r => if c = 45 then whole r.tail else whole r)
      (.ite (fun _ => .tail (hw _)) fun _ => hw _)
    have he : (fun r => whole (if peek r = 45 then r.tail else r)) =
        fun r => if peek r = 45 then whole r.tail else whole r := by funext r; split <;> rfl
    rw [he]; exact this
  refine .bind (f := fraction) (g := fun _ => exponent) ?_ fun _ s _ => ?_
  · exact .peek (f := fun c r => if c = 46 then digits r.tail else .ok ((), r))
      (.ite (fun _ => .tail (digits_local _)) fun _ => .ok _ _)
  · have he : exponent = fun r => if peek r = 101 ∨ peek r = 69 then
        (fun r => if peek r = 43 ∨ peek r = 45 then digits r.tail else digits r) r.tail
        else .ok ((), r) := by
      funext r; unfold exponent; dsimp only; split
      · split <;> rfl
      · rfl
    rw [he]
    exact .peek (f := fun c r => if c = 101 ∨ c = 69 then
        (fun r => if peek r = 43 ∨ peek r = 45 then digits r.tail else digits r) r.tail
        else .ok ((), r))
      (.ite (fun _ => .tail (.peek (f := fun c r => if c = 43 ∨ c = 45 then digits r.tail
        else digits r) (.ite (fun _ => .tail (digits_local _)) fun _ => digits_local _)))
        fun _ => .ok _ _)

theorem number_local (r : List Nat) : LocalAt number r := by
  have he : ∀ r, number r = (scan r).map fun p => (.number (r.take (r.length - p.2.length)), p.2) := by
    intro r; unfold number scan
    cases whole (if peek r = 45 then r.tail else r) with
    | error e => rfl
    | ok p =>
      show (fraction p.2 >>= _) = _
      cases h2 : fraction p.2 with
      | error e => simp only [bind, Except.bind, h2]; rfl
      | ok q =>
        simp only [bind, Except.bind, h2]
        cases exponent q.2 <;> rfl
  obtain ⟨p, hp, h⟩ := scan_local r
  unfold LocalAt
  rw [he]
  cases hr : scan r with
  | error e =>
    rw [hr] at hp h
    exact ⟨p, hp, fun c e' x hc => by rw [he, h c e' x hc]; rfl⟩
  | ok q =>
    rw [hr] at hp h
    refine ⟨p, hp, fun c e x hc => ?_⟩
    have hc : q.2 = c :: e := hc
    have hp : r = p ++ q.2 := hp
    rw [he, h c e x hc]
    show Except.ok (Value.number ((p ++ c :: x).take ((p ++ c :: x).length - (c :: x).length)), _) =
      Except.ok (Value.number (r.take (r.length - q.2.length)), _)
    rw [List.length_append, Nat.add_sub_cancel, List.take_left]
    conv => rhs; rw [hp, List.length_append, Nat.add_sub_cancel, List.take_left]

theorem hex_local (lo hi : Nat) (r : List Nat) : LocalAt (hex lo hi) r := by
  refine .peek (f := fun c r => match hexValue c with
    | some n => if n < lo ∨ n > hi then .error r else .ok (n, r.tail)
    | none => .error r) ?_
  cases hexValue (peek r) with
  | none => exact .error _
  | some n => exact .ite (fun _ => .error _) fun _ => .tail (.ok _ _)

theorem unit_local (low : Bool) (r : List Nat) : LocalAt (unit low) r :=
  .bind (g := fun a r => hex (if low then 12 else 0) (if low || a != 13 then 15 else 11) r >>= fun p =>
      hex 0 15 p.2 >>= fun q => hex 0 15 q.2 >>= fun t =>
        .ok (a * 4096 + p.1 * 256 + q.1 * 16 + t.1, t.2)) (hex_local _ _ _) fun a _ _ =>
    .bind (g := fun b r => hex 0 15 r >>= fun q => hex 0 15 q.2 >>= fun t =>
        .ok (a * 4096 + b * 256 + q.1 * 16 + t.1, t.2)) (hex_local _ _ _) fun b _ _ =>
      .bind (g := fun c r => hex 0 15 r >>= fun t =>
          .ok (a * 4096 + b * 256 + c * 16 + t.1, t.2)) (hex_local _ _ _) fun c _ _ =>
        .bind (g := fun d r => .ok (a * 4096 + b * 256 + c * 16 + d, r)) (hex_local _ _ _)
          fun _ _ _ => .ok _ _

theorem escape_local (r : List Nat) : LocalAt escape r := by
  refine .tail (f := fun r => match escapes.find? (fun e => e.1 == peek r) with
    | some (_, c) => .ok ([c], r.tail)
    | none => word [117] r >>= fun p => unit false p.2 >>= fun q =>
      if q.1 < 0xd800 ∨ q.1 > 0xdbff then .ok (scalar q.1, q.2)
      else word [92, 117] q.2 >>= fun p => unit true p.2 >>= fun t =>
        .ok (scalar (0x10000 + (q.1 - 0xd800) * 1024 + t.1 - 0xdc00), t.2)) ?_
  refine .peek (f := fun b r => match escapes.find? (fun e => e.1 == b) with
    | some (_, c) => .ok ([c], r.tail)
    | none => word [117] r >>= fun p => unit false p.2 >>= fun q =>
      if q.1 < 0xd800 ∨ q.1 > 0xdbff then .ok (scalar q.1, q.2)
      else word [92, 117] q.2 >>= fun p => unit true p.2 >>= fun t =>
        .ok (scalar (0x10000 + (q.1 - 0xd800) * 1024 + t.1 - 0xdc00), t.2)) ?_
  cases escapes.find? (fun e => e.1 == peek r.tail) with
  | some p => exact .tail (.ok _ _)
  | none =>
    refine .bind (g := fun _ r => unit false r >>= fun q =>
      if q.1 < 0xd800 ∨ q.1 > 0xdbff then .ok (scalar q.1, q.2)
      else word [92, 117] q.2 >>= fun p => unit true p.2 >>= fun t =>
        .ok (scalar (0x10000 + (q.1 - 0xd800) * 1024 + t.1 - 0xdc00), t.2)) (word_local _ _)
      fun _ _ _ => ?_
    refine .bind (g := fun n r => if n < 0xd800 ∨ n > 0xdbff then .ok (scalar n, r)
      else word [92, 117] r >>= fun p => unit true p.2 >>= fun t =>
        .ok (scalar (0x10000 + (n - 0xd800) * 1024 + t.1 - 0xdc00), t.2)) (unit_local _ _)
      fun n _ _ => .ite (fun _ => .ok _ _) fun _ => ?_
    refine .bind (g := fun _ r => unit true r >>= fun t =>
        .ok (scalar (0x10000 + (n - 0xd800) * 1024 + t.1 - 0xdc00), t.2)) (word_local _ _)
      fun _ _ _ => ?_
    exact .bind (g := fun m r => .ok (scalar (0x10000 + (n - 0xd800) * 1024 + m - 0xdc00), r))
      (unit_local _ _) fun _ _ _ => .ok _ _

theorem chars_local (turns : Nat) (out r : List Nat) : LocalAt (chars turns out) r := by
  induction turns generalizing out r with
  | zero => exact .error _
  | succ turns ih =>
    have he : chars (turns + 1) out = fun r => if peek r = 34 then .ok (out, r.tail)
        else if peek r < 32 then .error r
        else if peek r = 92 then escape r >>= fun p => chars turns (out ++ p.1) p.2
        else chars turns (out ++ [peek r]) r.tail := by
      funext r
      rw [chars]
      cases escape r <;> rfl
    rw [he]
    exact .peek (f := fun b r => if b = 34 then .ok (out, r.tail)
        else if b < 32 then .error r
        else if b = 92 then escape r >>= fun p => chars turns (out ++ p.1) p.2
        else chars turns (out ++ [b]) r.tail)
      (.ite (fun _ => .tail (.ok _ _)) fun _ => .ite (fun _ => .error _) fun _ =>
        .ite (fun _ => .bind (g := fun c => chars turns (out ++ c)) (escape_local _)
          fun _ _ _ => ih _ _) fun _ => .tail (ih _ _))

/-- More turns than the bytes left change nothing. -/
theorem chars_turns {t t' : Nat} {out r : List Nat} (h : r.length < t) (h' : r.length < t') :
    chars t out r = chars t' out r := by
  induction t generalizing t' out r with
  | zero => omega
  | succ t ih =>
    cases t' with
    | zero => omega
    | succ t' =>
      unfold chars
      by_cases h1 : peek r = 34
      · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : peek r < 32
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      by_cases h3 : peek r = 92
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left h3,
          ite_eq_left h3]
        cases he : escape r with
        | error e => rfl
        | ok p =>
          obtain ⟨c, s⟩ := p
          obtain ⟨w, hw, rfl⟩ := escape_ok h3 he
          have := hw.length
          rw [List.length_append] at h h'
          exact ih (by omega) (by omega)
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right h3]
        have := congrArg List.length (of_peek (r := r) rfl (by omega))
        rw [List.length_cons] at this
        exact ih (by omega) (by omega)

theorem string_local (r : List Nat) : LocalAt string r := by
  have hs : ∀ n r, r.length ≤ n → string r = (fun r => chars (n + 1) [] r.tail) r := fun n r h => by
    rw [string_eq]
    exact chars_turns (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
  obtain ⟨p, hp, -⟩ := (LocalAt.tail (f := chars (r.length + 1) []) (r := r) (chars_local _ _ _))
  have hl : left (string r) = left (chars (r.length + 1) [] r.tail) := by rw [string_eq]
  refine ⟨p, by rw [hl]; exact hp, fun c e x he => ?_⟩
  have h1 := hs (r.length + (p ++ c :: x).length) r (by omega)
  have h2 := hs (r.length + (p ++ c :: x).length) (p ++ c :: x) (by omega)
  obtain ⟨p', hp', h⟩ := LocalAt.tail (f := chars (r.length + (p ++ c :: x).length + 1) []) (r := r)
    (chars_local _ _ _)
  dsimp only at h1 h2
  rw [h1] at he ⊢
  rw [h2]
  have : p' = p := by
    refine List.append_cancel_right (hp'.symm.trans (hp.trans ?_))
    rw [← hl, h1]
  subst this
  exact h c e x he

end Stilt.Library.Json
