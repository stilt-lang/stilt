import Stilt.Lexical.Stream
import Stilt.Lexical.Printing

/-!
# The size of a body

A body is compared with others when it holds 20 tokens or more (docs.body-size). `Counted` says
what the paragraph counts: each token is one, a string literal is one with all that it
interpolates, and a separator is none. `size` is how an implementation counts: in one pass over the
tokens, with the number of string literals that are open. `size_counts` proves that they agree on
every text that lexes, `size_inserted` that the separators which newlines become change nothing,
and `size_layout` that neither do the lines, the spaces and the comments of a text.
-/

namespace Stilt.Programs

open Stilt.Lexical

/-! ## What is counted -/

/-- A token that is a string literal's part, and not a token of its own. -/
def isPart : Tok → Bool
  | .strHead _ | .strMid _ | .strTail _ | .format _ => true
  | _ => false

/-- What a string literal can hold between its first part and its last: tokens, its parts and format
specs among them, and whole string literals. -/
inductive Inside : List Tok → Prop where
  | nil : Inside []
  | token {t : Tok} {ts : List Tok} : (∀ w, t ≠ .strHead w) → (∀ w, t ≠ .strTail w) → Inside ts →
      Inside (t :: ts)
  | literal {t u : Text} {ts us : List Tok} : Inside ts → Inside us →
      Inside (.strHead t :: ts ++ .strTail u :: us)

/-- `Counted ts n`: the tokens `ts` count as `n` (docs.body-size). -/
inductive Counted : List Tok → Nat → Prop where
  | nil : Counted [] 0
  | separator {ts : List Tok} {n : Nat} : Counted ts n → Counted (.punct .semi :: ts) n
  | token {t : Tok} {ts : List Tok} {n : Nat} : isPart t = false → t ≠ .punct .semi → Counted ts n →
      Counted (t :: ts) (n + 1)
  | literal {t u : Text} {inside ts : List Tok} {n : Nat} : Inside inside → Counted ts n →
      Counted (.strHead t :: inside ++ .strTail u :: ts) (n + 1)

/-! ## How it is counted -/

/-- The count of the tokens `ts`, with `open_` string literals open. -/
def sizeFrom : (open_ : Nat) → List Tok → Nat
  | _, [] => 0
  | k, .strHead _ :: ts => (if k = 0 then 1 else 0) + sizeFrom (k + 1) ts
  | k, .strTail _ :: ts => sizeFrom (k - 1) ts
  | k, t :: ts => (if k = 0 ∧ t ≠ .punct .semi then 1 else 0) + sizeFrom k ts

def size (ts : List Tok) : Nat := sizeFrom 0 ts

/-- The fewest tokens of a body that is compared. -/
def fewest : Nat := 20

/-! ## They agree -/

theorem sizeFrom_token {k : Nat} {t : Tok} {ts : List Tok} (h : ∀ w, t ≠ .strHead w)
    (h' : ∀ w, t ≠ .strTail w) :
    sizeFrom k (t :: ts) = (if k = 0 ∧ t ≠ .punct .semi then 1 else 0) + sizeFrom k ts := by
  cases t <;> first
    | rfl
    | exact absurd rfl (h _)
    | exact absurd rfl (h' _)

/-- What a literal holds counts for nothing. -/
theorem sizeFrom_inside {ts : List Tok} (h : Inside ts) : ∀ (k : Nat) (us : List Tok),
    sizeFrom (k + 1) (ts ++ us) = sizeFrom (k + 1) us := by
  induction h with
  | nil => exact fun _ _ => rfl
  | token h h' _ ih =>
    intro k us
    rw [List.cons_append, sizeFrom_token h h', ih]
    simp
  | literal _ _ iha ihb =>
    intro k us
    rw [List.append_assoc, List.cons_append, List.cons_append, sizeFrom, iha, sizeFrom,
      Nat.add_sub_cancel, ihb]
    simp

theorem Counted.size_eq {ts : List Tok} {n : Nat} (h : Counted ts n) : size ts = n := by
  unfold size
  induction h with
  | nil => rfl
  | separator _ ih => rw [sizeFrom_token (t := .punct .semi) nofun nofun, ih]; simp
  | token hp hs _ ih =>
    rw [sizeFrom_token (fun w e => by rw [e] at hp; cases hp)
      (fun w e => by rw [e] at hp; cases hp), ih]
    simp [hs, Nat.add_comm]
  | literal hi _ ih =>
    rw [List.cons_append, sizeFrom, sizeFrom_inside hi, sizeFrom, Nat.add_sub_cancel, ih]
    simp [Nat.add_comm]

/-- Tokens that lex inside an interpolation go on to the last part of its literal. -/
theorem Nested.closes : ∀ (n : Nat) {d : Nat} {ds : List Nat} {ts : List Tok}, ts.length ≤ n →
    Nested (d :: ds) ts → ∃ inside u rest, ts = inside ++ .strTail u :: rest ∧ Inside inside ∧
      Nested ds rest ∧ rest.length < ts.length
  | 0, d, ds, ts, hn, h => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 (by omega)
    cases h
  | n + 1, d, ds, ts, hn, h => by
    have one : ∀ {t : Tok} {d' : Nat} {us : List Tok}, us.length ≤ n → (∀ w, t ≠ .strHead w) →
        (∀ w, t ≠ .strTail w) → Nested (d' :: ds) us →
          ∃ inside u rest, t :: us = inside ++ .strTail u :: rest ∧ Inside inside ∧ Nested ds rest ∧
            rest.length < (t :: us).length := by
      intro t d' us hl h1 h2 hu
      obtain ⟨a, u, r, rfl, ha, hr, hlt⟩ := Nested.closes n hl hu
      refine ⟨t :: a, u, r, rfl, .token h1 h2 ha, hr, ?_⟩
      simp only [List.length_cons] at hlt ⊢
      omega
    cases h with
    | plain hp hu =>
      exact one (by simpa using hn) (fun w e => by rw [e] at hp; cases hp)
        (fun w e => by rw [e] at hp; cases hp) hu
    | punct _ hu => exact one (by simpa using hn) nofun nofun hu
    | mid hu => exact one (by simpa using hn) nofun nofun hu
    | formatMid hu => exact one (by simpa using hn) nofun nofun hu
    | formatTail hu => exact one (by simpa using hn) nofun nofun hu
    | @tail _ w us hu => exact ⟨[], w, us, rfl, .nil, hu, by simp⟩
    | @head _ w us hu =>
      simp only [List.length_cons] at hn
      obtain ⟨a, u, r, rfl, ha, hr, hlt⟩ := Nested.closes n (by omega) hu
      obtain ⟨b, v, r', rfl, hb, hr', hlt'⟩ := Nested.closes n (by omega) hr
      refine ⟨.strHead w :: a ++ .strTail u :: b, v, r', by simp, .literal ha hb, hr', ?_⟩
      simp only [List.length_cons, List.length_append] at hlt hlt' ⊢
      omega

theorem Nested.counted : ∀ (n : Nat) {ts : List Tok}, ts.length ≤ n → Nested [] ts →
    ∃ k, Counted ts k
  | 0, ts, hn, _ => by
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨0, .nil⟩
  | n + 1, ts, hn, h => by
    cases h with
    | nil => exact ⟨0, .nil⟩
    | @plain _ t us hp hu =>
      obtain ⟨k, hk⟩ := Nested.counted n (by simpa using hn) hu
      refine ⟨k + 1, .token ?_ ?_ hk⟩
      · cases t <;> first | rfl | cases hp
      · intro e; rw [e] at hp; cases hp
    | @punct _ p us _ hu =>
      obtain ⟨k, hk⟩ := Nested.counted n (by simpa using hn) hu
      by_cases hp : p = .semi
      · exact ⟨k, hp ▸ .separator hk⟩
      · exact ⟨k + 1, .token rfl (by simpa using hp) hk⟩
    | @head _ w us hu =>
      simp only [List.length_cons] at hn
      obtain ⟨a, u, r, rfl, ha, hr, hlt⟩ := Nested.closes n (by omega) hu
      obtain ⟨k, hk⟩ := Nested.counted n (by omega) hr
      exact ⟨k + 1, .literal ha hk⟩

/-- **The size of a body is what docs.body-size counts**: in a text that lexes, each token counts
once, a string literal counts once however its interpolations nest, and separators and comments
don't count. The tokens of a text count in one way, so its size is one number. -/
theorem size_counts {cs : Text} {ps : List Piece} (h : Lexes {} cs ps) {n : Nat} :
    Counted (tokens ps) n ↔ size (tokens ps) = n := by
  refine ⟨Counted.size_eq, ?_⟩
  rintro rfl
  obtain ⟨k, hk⟩ := Nested.counted _ (Nat.le_refl _) h.nested
  rw [hk.size_eq]
  exact hk

/-! ## What doesn't change it -/

theorem sizeFrom_semi (k : Nat) (ts : List Tok) :
    sizeFrom k (.punct .semi :: ts) = sizeFrom k ts := by
  rw [sizeFrom_token (t := .punct .semi) nofun nofun]
  simp

/-- **The separators that newlines become change no size** (docs.body-size), so a body has one size
before and after they are inserted. -/
theorem size_inserted {u ts out : List Placed} (h : Inserted u ts out) :
    size (out.map (·.tok)) = size (ts.map (·.tok)) := by
  unfold size
  have congr : ∀ (t : Tok) {a b : List Tok}, (∀ k, sizeFrom k a = sizeFrom k b) →
      ∀ k, sizeFrom k (t :: a) = sizeFrom k (t :: b) := by
    intro t a b hab k
    cases t <;> simp only [sizeFrom, hab]
  suffices h' : ∀ k, sizeFrom k (out.map (·.tok)) = sizeFrom k (ts.map (·.tok)) from h' 0
  induction h with
  | done => exact fun _ => rfl
  | terminated _ _ ih =>
    simp only [List.map_cons]
    refine congr _ fun k => ?_
    rw [show (terminator _).tok = .punct .semi from rfl, sizeFrom_semi]
    exact ih k
  | goesOn _ _ ih =>
    simp only [List.map_cons]
    exact congr _ ih

/-- **Lines, spaces and comments change no size** (docs.body-size): written with one space after
each token and no comment, a text has the size that it had. -/
theorem size_layout {cs : Text} {ps : List Piece} (h : Lexes {} cs ps) :
    ∃ qs, Lexes {} (render (tokens ps)) qs ∧ size (tokens qs) = size (tokens ps) :=
  let ⟨qs, hl, ht⟩ := lex_render h
  ⟨qs, hl, by rw [ht]⟩

/-! ## Examples -/

private def sizeOf (cs : Text) : Nat := size (tokens (lex cs).1)

/-- The paragraph's two bodies, of 3 tokens and of 11, are too small to be compared. -/
example : sizeOf (text% "{ x }") = 3 ∧ sizeOf (text% "{ o.qty * 2 + o.extra }") = 11 ∧
    ¬fewest ≤ 11 := by decide +kernel

/-- A comment and separators don't count, and a string literal counts once, with the literal inside
its interpolation and the format spec that ends it. -/
example : sizeOf (text% "{\n  let a = 1; // one\n  a\n}") = 7 ∧
    sizeOf (text% "{ \"{o.name}: {f(\"{o.qty}\"):>4}\" }") = 3 := by decide +kernel

end Stilt.Programs
