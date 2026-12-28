/-!
# What a row after a function type belongs to

`fn make() -> fn(i64) -> i64 / io` has one row and two functions that it could belong to. It
belongs to the innermost function type that has none yet, so `io` is what the returned function
performs, and `make` performs nothing (declarations.function-type-rows). Parentheses around the
returned type give the row to `make`.

This file reads types so, and proves that a type written with those parentheses, and no others,
is read back as it was (`read_written`): the formatter and a reader agree on whose effects a row
is. Without the parentheses, `make`'s row is read as the returned function's (`needs_parens`).
Types here are names and functions of one parameter, a row is a name, and a signature is the
type of its function.
-/

namespace Stilt.Names.Rows

/-- The tokens of a type: `fn(A) ->` is one token before the parameter and one after. -/
inductive Tok where
  | name (n : String)
  | fn
  | arrow
  | row (r : String)
  | open_
  | close
  deriving DecidableEq, Repr

inductive Ty where
  | name (n : String)
  | fn (arg res : Ty) (row : Option String)
  deriving DecidableEq, Repr

/-- Whether a row written right after a type would belong to it, or to the function type that
it ends with: one without a row. -/
def Ty.takes : Ty → Bool
  | .name _ => false
  | .fn _ _ (some _) => false
  | .fn _ _ none => true

/-- A type as written: `fn(A) -> B / r`, with parentheses around a returned function type that
would take the row. -/
def Ty.write : Ty → List Tok
  | .name n => [.name n]
  | .fn a b none => .fn :: (a.write ++ .arrow :: b.write)
  | .fn a b (some r) =>
      .fn :: (a.write ++ .arrow ::
        ((if b.takes then .open_ :: (b.write ++ [.close]) else b.write) ++ [.row r]))

/-- Reads a type and gives what follows it. The result of a function type is read first, with
the row that follows it if it takes it, so a row goes to the innermost function type that has
none yet. -/
def read : Nat → List Tok → Option (Ty × List Tok)
  | 0, _ => none
  | _ + 1, .name n :: ts => some (.name n, ts)
  | k + 1, .open_ :: ts =>
      match read k ts with
      | some (t, .close :: ts) => some (t, ts)
      | _ => none
  | k + 1, .fn :: ts =>
      match read k ts with
      | some (a, .arrow :: ts) =>
          match read k ts with
          | some (b, .row r :: ts) => some (.fn a b (some r), ts)
          | some (b, ts) => some (.fn a b none, ts)
          | none => none
      | _ => none
  | _ + 1, _ => none

/-- What follows a type can't be read as its row. -/
def NoRow : List Tok → Prop
  | .row _ :: _ => False
  | _ => True

/-- What may follow a type as written: anything, but a row after a type that would take it. -/
def Follows (t : Ty) (ts : List Tok) : Prop := t.takes = true → NoRow ts

theorem read_fn {k : Nat} {ts ts' ts'' : List Tok} {a b : Ty}
    (ha : read k ts = some (a, .arrow :: ts')) (hb : read k ts' = some (b, ts'')) :
    (∀ r rest, ts'' = .row r :: rest → read (k + 1) (.fn :: ts) = some (.fn a b (some r), rest)) ∧
      (NoRow ts'' → read (k + 1) (.fn :: ts) = some (.fn a b none, ts'')) := by
  constructor
  · rintro r rest rfl
    simp [read, ha, hb]
  · intro h
    cases ts'' with
    | nil => simp [read, ha, hb]
    | cons t ts'' => cases t <;> simp_all [read, NoRow]

/-- A type of any depth is read back as it was written: with parentheses only around a returned
function type without a row, under a row, each row belongs to the function type that it was
written for (declarations.function-type-rows). -/
theorem read_written (t : Ty) : ∀ {k : Nat} {rest : List Tok}, 2 * t.write.length ≤ k →
    Follows t rest → read k (t.write ++ rest) = some (t, rest) := by
  induction t with
  | name n =>
      intro k rest hk _
      cases k with
      | zero => simp [Ty.write] at hk
      | succ k => simp [Ty.write, read]
  | fn a b row iha ihb =>
      intro k rest hk hf
      cases k with
      | zero => cases row <;> simp [Ty.write] at hk
      | succ k =>
          cases row with
          | none =>
              simp only [Ty.write, List.length_cons, List.length_append] at hk
              have hr : NoRow rest := hf rfl
              have ha := iha (k := k) (rest := .arrow :: (b.write ++ rest)) (by omega)
                (fun _ => trivial)
              have hb := ihb (k := k) (rest := rest) (by omega) (fun _ => hr)
              have := (read_fn ha hb).2 hr
              simpa [Ty.write] using this
          | some r =>
              cases ht : b.takes with
              | false =>
                  simp only [Ty.write, ht, List.length_cons, List.length_append,
                    Bool.false_eq_true, ite_false, List.length_nil] at hk
                  have ha := iha (k := k)
                    (rest := .arrow :: (b.write ++ .row r :: rest)) (by omega) (fun _ => trivial)
                  have hb := ihb (k := k) (rest := .row r :: rest) (by omega)
                    (fun h => by simp [ht] at h)
                  have := (read_fn ha hb).1 r rest rfl
                  simpa [Ty.write, ht] using this
              | true =>
                  simp only [Ty.write, ht, List.length_cons, List.length_append, ite_true,
                    List.length_nil] at hk
                  have ha := iha (k := k)
                    (rest := .arrow :: .open_ :: (b.write ++ .close :: .row r :: rest))
                    (by omega) (fun _ => trivial)
                  have hb : read k (.open_ :: (b.write ++ .close :: .row r :: rest))
                      = some (b, .row r :: rest) := by
                    cases k with
                    | zero => omega
                    | succ k =>
                        have := ihb (k := k) (rest := .close :: .row r :: rest) (by omega)
                          (fun _ => trivial)
                        simp [read, this]
                  have := (read_fn ha hb).1 r rest rfl
                  simpa [Ty.write, ht] using this

/-- So two types written alike are one. -/
theorem write_injective {t u : Ty} (h : t.write = u.write) : t = u := by
  have ht := read_written t (rest := []) (Nat.le_refl _) (fun _ => trivial)
  have hu := read_written u (rest := []) (Nat.le_refl _) (fun _ => trivial)
  rw [h, hu] at ht
  simpa using ht.symm

/-- `fn(i64) -> i64`, which `make` returns. -/
def given (row : Option String) : Ty := .fn (.name "i64") (.name "i64") row

/-- `make`'s own row, written with no parentheses, is read as the returned function's: `make`
would perform nothing, and the function it returns `io`. -/
theorem needs_parens :
    let bare := Tok.fn :: .name "()" :: .arrow :: ((given none).write ++ [.row "io"])
    read 9 bare = some (.fn (.name "()") (given (some "io")) none, []) ∧
      (Ty.fn (.name "()") (given none) (some "io")).write ≠ bare := by decide

end Stilt.Names.Rows
