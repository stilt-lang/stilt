import Stilt.Grammar.Rules.TreeText
import Stilt.Recovery.Addresses

/-!
# An address as a text

An agent copies an address from one command and gives it to the next, as a text. A test's name may
hold anything, `/body` and `#` included, so the text of an address could be read in two ways, or two
tests could have one address. It is neither: `address_read` proves that two addresses with one text
have one path, name one part and carry one hash. It rests on how a test's name is escaped, as the
tree form escapes a string (`Stilt.Grammar.Sx.quoted_inj`), and on that a declaration's name holds
no character that ends it.
-/

namespace Stilt.Recovery.Edits

open Stilt.Grammar.Sx (escape quoted_inj)

/-! ## Paths -/

/-- The characters that end a name in an address. -/
def stops : List Char := ['.', '/', '#', '"']

/-- A segment as it is written: a name as it is, and a test's name as a string literal
(edits.paths). -/
def Seg.text : Seg → List Char
  | .name s => s.toList
  | .test s => '"' :: (s.toList.flatMap escape ++ ['"'])

/-- A name isn't empty and holds none of `stops`, as no identifier does. A test's name is any. -/
def Seg.Ok : Seg → Prop
  | .name s => s.toList ≠ [] ∧ ∀ c ∈ s.toList, c ∉ stops
  | .test _ => True

/-- What comes after a segment. -/
def Ends (r : List Char) : Prop := ∃ c t, r = c :: t ∧ c ∈ stops ∧ c ≠ '"'

theorem name_read : ∀ {s s' r r' : List Char}, (∀ c ∈ s, c ∉ stops) → (∀ c ∈ s', c ∉ stops) →
    Ends r → Ends r' → s ++ r = s' ++ r' → s = s' ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], d :: s', _, _, _, hs', ⟨c, t, hr, hc, _⟩, _, h => by
    subst hr
    exact absurd ((List.cons.inj h).1 ▸ hc) (hs' d List.mem_cons_self)
  | c :: s, [], _, _, hs, _, _, ⟨d, t, hr, hd, _⟩, h => by
    subst hr
    exact absurd ((List.cons.inj h).1 ▸ hd) (hs c List.mem_cons_self)
  | c :: s, d :: s', _, _, hs, hs', hr, hr', h => by
    obtain ⟨hc, h₁⟩ := List.cons.inj h
    obtain ⟨hn, h₂⟩ := name_read (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      (fun c hc => hs' c (List.mem_cons_of_mem _ hc)) hr hr' h₁
    exact ⟨by rw [hc, hn], h₂⟩

theorem name_no_test {s : List Char} {t r r' : List Char} (hs : s ≠ [] ∧ ∀ c ∈ s, c ∉ stops) :
    s ++ r ≠ '"' :: t ++ r' := by
  obtain ⟨hn, hs⟩ := hs
  cases s with
  | nil => exact absurd rfl hn
  | cons c s =>
    intro h
    exact hs c List.mem_cons_self ((List.cons.inj h).1 ▸ by decide)

theorem seg_read {a b : Seg} {r r' : List Char} (ha : a.Ok) (hb : b.Ok) (hr : Ends r)
    (hr' : Ends r') (h : a.text ++ r = b.text ++ r') : a = b ∧ r = r' := by
  cases a with
  | name s => cases b with
    | name s' =>
      obtain ⟨hs, h⟩ := name_read ha.2 hb.2 hr hr' h
      exact ⟨by rw [String.ext hs], h⟩
    | test s' => exact absurd h (name_no_test ha)
  | test s => cases b with
    | name s' => exact absurd h.symm (name_no_test hb)
    | test s' =>
      simp only [Seg.text, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := quoted_inj h
      exact ⟨by rw [String.ext hs], h⟩

/-- A path as it is written, its segments joined by `.`, and what comes after it. -/
def pathText : List Seg → List Char → List Char
  | [], r => r
  | [a], r => a.text ++ r
  | a :: b :: p, r => a.text ++ '.' :: pathText (b :: p) r

/-- What comes after a path. -/
def EndsPath (r : List Char) : Prop := ∃ c t, r = c :: t ∧ (c = '/' ∨ c = '#')

theorem EndsPath.ends {r : List Char} : EndsPath r → Ends r
  | ⟨c, t, h, hc⟩ => ⟨c, t, h, by rcases hc with rfl | rfl <;> decide⟩

theorem ends_dot (r : List Char) : Ends ('.' :: r) := ⟨'.', r, rfl, by decide⟩

theorem not_dot {r t : List Char} (h : EndsPath r) : r ≠ '.' :: t := by
  obtain ⟨c, u, rfl, hc⟩ := h
  intro he
  rcases hc with rfl | rfl <;> cases he

theorem path_read : ∀ {p q : List Seg} {r r' : List Char}, p ≠ [] → q ≠ [] → (∀ a ∈ p, a.Ok) →
    (∀ a ∈ q, a.Ok) → EndsPath r → EndsPath r' → pathText p r = pathText q r' → p = q ∧ r = r'
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => absurd rfl h
  | [a], [b], _, _, _, _, ha, hb, hr, hr', h => by
    obtain ⟨hs, h₁⟩ := seg_read (ha a (by simp)) (hb b (by simp)) hr.ends hr'.ends h
    exact ⟨by rw [hs], h₁⟩
  | [a], b :: c :: q, _, _, _, _, ha, hb, hr, _, h => by
    obtain ⟨-, h⟩ := seg_read (ha a (by simp)) (hb b (by simp)) hr.ends (ends_dot _) h
    exact absurd h (not_dot hr)
  | a :: c :: p, [b], _, _, _, _, ha, hb, _, hr', h => by
    obtain ⟨-, h⟩ := seg_read (ha a (by simp)) (hb b (by simp)) (ends_dot _) hr'.ends h
    exact absurd h.symm (not_dot hr')
  | a :: c :: p, b :: d :: q, _, _, _, _, ha, hb, hr, hr', h => by
    obtain ⟨hs, h₁⟩ := seg_read (ha a (by simp)) (hb b (by simp)) (ends_dot _) (ends_dot _) h
    obtain ⟨hp, h₂⟩ := path_read (by simp) (by simp)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      hr hr' (List.cons.inj h₁).2
    exact ⟨by rw [hs, hp], h₂⟩

/-! ## Addresses -/

/-- An address: a path, whether it names the body, and a hash (edits.hash). -/
structure Address where
  path : List Seg
  body : Bool
  hash : List Char
  deriving DecidableEq

/-- What an address has after its path. -/
def Address.after (a : Address) : List Char :=
  (if a.body then "/body".toList else []) ++ '#' :: a.hash

/-- `PATH#hash`, or `PATH/body#hash` (edits.hash). -/
def Address.text (a : Address) : List Char := pathText a.path a.after

theorem Address.after_ends (a : Address) : EndsPath a.after := by
  cases h : a.body with
  | true => exact ⟨'/', "body".toList ++ '#' :: a.hash, by simp [after, h], .inl rfl⟩
  | false => exact ⟨'#', a.hash, by simp [after, h], .inr rfl⟩

/-- **One text is one address**: it has one path, it names a declaration or its body, and it has one
hash, whatever the names of the tests hold (edits.paths, edits.body-addresses, edits.hash). -/
theorem address_read {a b : Address} (ha : a.path ≠ [] ∧ ∀ s ∈ a.path, s.Ok)
    (hb : b.path ≠ [] ∧ ∀ s ∈ b.path, s.Ok) (h : a.text = b.text) : a = b := by
  obtain ⟨hp, h⟩ := path_read ha.1 hb.1 ha.2 hb.2 a.after_ends b.after_ends h
  obtain ⟨p, x, u⟩ := a
  obtain ⟨q, y, v⟩ := b
  cases x <;> cases y <;> simp_all [Address.after]

/-- A test whose name looks like the end of an address, and its body. -/
example : (Address.text ⟨[.name "main", .test "a\"/body#1234"], true, "a91f".toList⟩) =
    "main.\"a\\\"/body#1234\"/body#a91f".toList := by decide +kernel

end Stilt.Recovery.Edits
