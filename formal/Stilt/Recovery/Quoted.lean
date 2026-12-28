/-!
# Quoted strings of annotations

`read` reads a quoted string of an annotation (conformance.quoted-strings), and `write` writes one.
`read_write` proves that every list of bytes can be written, on one line and in ASCII, and is read
back. So a test can give any standard input, and expect any output that ends in a newline.
-/

namespace Stilt.Recovery.Quoted

/-- The value of a hexadecimal digit. -/
def digit? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

/-- What follows the opening quote: the bytes up to the closing quote, which ends the text. A
character that no escape starts stands for the bytes of its UTF-8 form. -/
def body : List Char → Option (List UInt8)
  | ['"'] => some []
  | '\\' :: 'n' :: s => (10 :: ·) <$> body s
  | '\\' :: 'r' :: s => (13 :: ·) <$> body s
  | '\\' :: 't' :: s => (9 :: ·) <$> body s
  | '\\' :: '"' :: s => (34 :: ·) <$> body s
  | '\\' :: '\\' :: s => (92 :: ·) <$> body s
  | '\\' :: 'x' :: a :: b :: s => do
    let hi ← digit? a
    let lo ← digit? b
    (UInt8.ofNat (hi * 16 + lo) :: ·) <$> body s
  | '\\' :: _ => none
  | '"' :: _ => none
  | [] => none
  | c :: s => (String.utf8EncodeChar c ++ ·) <$> body s

/-- Reads a quoted string. -/
def read : List Char → Option (List UInt8)
  | '"' :: s => body s
  | _ => none

/-- A hexadecimal digit. -/
def hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- A byte, as `\xNN`. -/
def escape (b : UInt8) : List Char := ['\\', 'x', hex (b.toNat / 16), hex (b.toNat % 16)]

/-- A quoted string of the bytes. -/
def write (bs : List UInt8) : List Char := '"' :: bs.flatMap escape ++ ['"']

theorem digit_hex : ∀ n < 16, digit? (hex n) = some n := by decide

theorem body_write : ∀ bs : List UInt8, body (bs.flatMap escape ++ ['"']) = some bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 := digit_hex (b.toNat / 16) (by omega)
    have h2 := digit_hex (b.toNat % 16) (by omega)
    have h3 : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
      rw [Nat.div_add_mod' b.toNat 16]; exact UInt8.ofNat_toNat
    simp only [List.flatMap_cons, escape, List.cons_append, List.nil_append, body, h1, h2,
      body_write bs, Option.bind_eq_bind, Option.bind_some, h3]
    rfl

/-- **Every list of bytes has a quoted string**, which is read back
(conformance.quoted-strings). -/
theorem read_write (bs : List UInt8) : read (write bs) = some bs := body_write bs

/-- A quoted string is on one line, in ASCII, and never starts an annotation. -/
theorem write_plain (bs : List UInt8) : ∀ c ∈ write bs, 32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '~' := by
  have hh : ∀ n < 16, 32 ≤ (hex n).toNat ∧ (hex n).toNat < 127 ∧ hex n ≠ '~' := by decide
  intro c hc
  simp only [write, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨b, _, hb⟩ | rfl
  · decide
  · have hb' : b.toNat < 256 := b.toNat_lt
    simp only [escape, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact hh _ (by omega)
    · exact hh _ (by omega)
  · decide

/-- The escapes, a byte that isn't UTF-8 among them, and what is no quoted string. -/
example : read "\"a\\n\\\"\\\\\\xff\"".toList = some [97, 10, 34, 92, 255] ∧
    read "\"a".toList = none ∧ read "\"\\q\"".toList = none ∧ read "\"a\"b".toList = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Stilt.Recovery.Quoted
