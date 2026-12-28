import Stilt.Library.Regex.Classes
import Stilt.Library.Regex.Compiled
import Stilt.Library.Regex.Size

/-!
# The parser of regular expressions

`compile` of `std.regex` and the functions that it parses with (std.regex-syntax), on the
scalar values of a pattern. The parser's state is the scalar values left and the byte offset of
the first, where the source has the whole pattern and an index into it.

The functions that call each other and the loops take a number of turns, more than any pattern
of the length needs. `Out` is what they give when it runs out, which no example does.
-/

namespace Stilt.Library.Regex

/-- `Error`, and the end of the turns of this model. -/
inductive Error where
  | unexpected (offset : Nat)
  | unclosed (offset : Nat)
  | escape (offset : Nat)
  | order (offset : Nat)
  | tooLarge
  | out
  deriving DecidableEq, Repr

structure Parser where
  rest : List Nat
  offset : Nat
  groups : Nat
  depth : Nat
  deriving DecidableEq, Repr

scoped notation:max "Parse " A:max => Except Error (A × Parser)

namespace Parser

def peek (p : Parser) : Nat := p.rest.head?.getD 0

def more (p : Parser) : Bool := !p.rest.isEmpty

/-- The number of bytes of a scalar value. -/
def width (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4

/-- `p.at += 1`. -/
def next (p : Parser) : Parser := match p.rest with
  | [] => p
  | c :: rest => { p with rest, offset := p.offset + width c }

end Parser

open Parser

/-! ## Counts -/

/-- The loop of `number`, from what it has read. -/
def numberLoop : Nat → Nat → Parser → Nat × Parser
  | 0, n, p => (n, p)
  | turns + 1, n, p =>
    if p.more ∧ 48 ≤ p.peek ∧ p.peek ≤ 57 then
      numberLoop turns (Nat.min n 100000 * 10 + (p.peek - 48)) p.next
    else (n, p)

/-- `digits(inout p, at)`. -/
def digits (p : Parser) (at' : Nat) : Parse Nat :=
  if !p.more then .error (.unclosed at')
  else if p.peek < 48 ∨ p.peek > 57 then .error (.unexpected p.offset)
  else .ok (numberLoop p.rest.length 0 p)

/-- The second count of `count(inout p)`, after the first, `min`. -/
def upper (min : Nat) (p : Parser) (at' : Nat) : Parse (Option Nat) :=
  if p.more ∧ p.peek = 44 then
    if p.next.more ∧ p.next.peek = 125 then .ok (none, p.next)
    else (digits p.next at').map fun r => (some r.1, r.2)
  else .ok (some min, p)

/-- `count(inout p)`, which leaves the parser at its `}`. -/
def bounds (p : Parser) : Parse (Nat × Option Nat) := do
  let at' := p.offset
  let (min, p) ← digits p.next at'
  let (max, p) ← upper min p at'
  if !p.more then .error (.unclosed at')
  else if p.peek ≠ 125 then .error (.unexpected p.offset)
  else if min > 1000 ∨ max.any (· > 1000) ∨ max.any (· < min) then .error (.order at')
  else .ok ((min, max), p)

/-! ## Escapes and classes -/

def digit : Ranges := [(48, 57)]
def spaces : Ranges := [(9, 13), (32, 32)]

/-- Whether an ASCII character is a letter or a digit. -/
def alphanumeric (c : Nat) : Bool :=
  among [(48, 57), (65, 90), (97, 122)] c

/-- `escaped(inout p, at, inside)`. -/
def escaped (p : Parser) (at' : Nat) (inside : Bool) : Parse Node :=
  if !p.more then .error (.escape at')
  else
    let c := p.peek
    let p := p.next
    if c = 100 then .ok (.chars digit, p)
    else if c = 68 then .ok (.chars (negated digit), p)
    else if c = 119 then .ok (.chars word, p)
    else if c = 87 then .ok (.chars (negated word), p)
    else if c = 115 then .ok (.chars spaces, p)
    else if c = 83 then .ok (.chars (negated spaces), p)
    else if c = 110 then .ok (.chars [(10, 10)], p)
    else if c = 116 then .ok (.chars [(9, 9)], p)
    else if c = 114 then .ok (.chars [(13, 13)], p)
    else if c = 98 ∧ !inside then .ok (.test 2, p)
    else if c = 66 ∧ !inside then .ok (.test 3, p)
    else if c > 32 ∧ c < 127 ∧ !alphanumeric c then .ok (.chars [(c, c)], p)
    else .error (.escape at')

/-- The loop of `class`, from the ranges so far. -/
def classLoop : Nat → Bool → Ranges → Parser → Parse Ranges
  | 0, _, _, _ => .error .out
  | turns + 1, first, ranges, p =>
    if p.more ∧ (first ∨ p.peek ≠ 93) then do
      let start := p.offset
      let lo := p.peek
      let p := p.next
      if lo = 92 then
        match ← escaped p start true with
        | (.chars rs, p) => classLoop turns false (ranges ++ rs) p
        | _ => .error (.escape start)
      else if p.more ∧ p.peek = 45 ∧ p.next.rest.head?.any (· ≠ 93) then
        let p := p.next
        let hi := p.peek
        if hi = 92 then .error (.escape p.offset)
        else if hi < lo then .error (.order start)
        else classLoop turns false (ranges ++ [(lo, hi)]) p.next
      else classLoop turns false (ranges ++ [(lo, lo)]) p
    else .ok (ranges, p)

/-- `class(inout p, at)`. -/
def cls (p : Parser) (at' : Nat) : Parse Node := do
  let negate := p.more ∧ p.peek = 94
  let p := if negate then p.next else p
  let (ranges, p) ← classLoop (p.rest.length + 1) true [] p
  if !p.more then .error (.unclosed at')
  else .ok (.chars (if negate then negated (merged ranges) else merged ranges), p.next)

/-! ## Patterns -/

/-- Whether the parser is at a quantifier. -/
def quantifier (p : Parser) : Bool :=
  p.more && (p.peek == 42 || p.peek == 43 || p.peek == 63 || p.peek == 123)

/-- The counts of the quantifier at the parser, which it leaves at the last character. -/
def repeats (p : Parser) : Parse (Nat × Option Nat) :=
  if p.peek = 123 then bounds p else if p.peek = 42 then .ok ((0, none), p)
  else if p.peek = 43 then .ok ((1, none), p) else .ok ((0, some 1), p)

/-- An atom with its quantifier, which no other follows. -/
def repeated (n : Node) (p : Parser) : Parse Node :=
  if quantifier p then .error (.unexpected p.offset) else .ok (n, p)

/-- The quantifier at the parser, if any, after `atom`. -/
def quantified (atom : Node) (p : Parser) : Parse Node :=
  if !quantifier p then .ok (atom, p)
  else do
    let ((min, max), p) ← repeats p
    let p := p.next
    if p.more ∧ p.peek = 63 then repeated (.rep atom min max false) p.next
    else repeated (.rep atom min max true) p

mutual

/-- `alternatives(inout p)`. -/
def alternatives : Nat → Parser → Parse Node
  | 0, _ => .error .out
  | turns + 1, p => do
    let (first, p) ← sequence turns [] p
    let (options, p) ← others turns [first] p
    return (match options with | [n] => n | ns => .either ns, p)

/-- The loop of `alternatives`. -/
def others : Nat → List Node → Parser → Parse (List Node)
  | 0, _, _ => .error .out
  | turns + 1, options, p =>
    if p.more ∧ p.peek = 124 then do
      let (n, p) ← sequence turns [] p.next
      others turns (options ++ [n]) p
    else .ok (options, p)

/-- `sequence(inout p)`, from the items so far. -/
def sequence : Nat → List Node → Parser → Parse Node
  | 0, _, _ => .error .out
  | turns + 1, items, p =>
    if p.more ∧ p.peek ≠ 124 ∧ p.peek ≠ 41 then do
      let (atom, p) ← single turns p
      let (item, p) ← quantified atom p
      sequence turns (items ++ [item]) p
    else .ok (match items with | [] => .empty | [n] => n | ns => .seq ns, p)

/-- `single(inout p)`. -/
def single : Nat → Parser → Parse Node
  | 0, _ => .error .out
  | turns + 1, p =>
    let at' := p.offset
    let c := p.peek
    let p := p.next
    if c = 40 then group turns p at'
    else if c = 91 then cls p at'
    else if c = 46 then .ok (.chars (negated [(10, 10)]), p)
    else if c = 94 then .ok (.test 0, p)
    else if c = 36 then .ok (.test 1, p)
    else if c = 92 then escaped p at' false
    else if c = 42 ∨ c = 43 ∨ c = 63 ∨ c = 123 ∨ c = 41 then .error (.unexpected at')
    else .ok (.chars [(c, c)], p)

/-- `group(inout p, at)`. -/
def group : Nat → Parser → Nat → Parse Node
  | 0, _, _ => .error .out
  | turns + 1, p, at' =>
    let capturing := !(p.peek = 63 ∧ p.next.rest.head? = some 58)
    if p.depth = 250 then .error .tooLarge
    else do
      let index := p.groups + 1
      let p := { p with depth := p.depth + 1 }
      let p := if capturing then { p with groups := index } else p.next.next
      let (inner, p) ← alternatives turns p
      if !p.more then .error (.unclosed at')
      else .ok (if capturing then .group index inner else inner,
        { p.next with depth := p.depth - 1 })

end

/-- The turns that a pattern of `n` scalar values has. Each scalar value takes at most four
calls, one inside another. -/
def turns (n : Nat) : Nat := 4 * n + 4

/-- The parsed pattern of `compile(source)`, and the number of its groups. -/
def parse (source : List Nat) : Except Error (Node × Nat) := do
  let (node, p) ← alternatives (turns source.length) ⟨source, 0, 0, 0⟩
  if p.more then .error (.unexpected p.offset)
  else if size node > 100000 then .error .tooLarge
  else .ok (node, p.groups)

/-- `compile(source)`, as the program and the number of groups. -/
def compile (source : List Nat) : Except Error (List Op × Nat) :=
  (parse source).map fun r => (program r.1, r.2)

/-! ## The program of a pattern is bounded -/

/-- What a parser gives is a pattern whose counts are at most 1,000. -/
def Fine (r : Parse Node) : Prop := ∀ n p, r = .ok (n, p) → inBounds n = true

theorem allInBounds_iff {ns : List Node} : allInBounds ns = true ↔ ∀ n ∈ ns, inBounds n = true := by
  induction ns with
  | nil => simp [allInBounds]
  | cons n ns ih => simp [allInBounds, ih]

theorem ok_bind {A B : Type} {x : Except Error A} {f : A → Except Error B} {b : B}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem Fine.ite {c : Prop} [Decidable c] {a b : Parse Node} (ha : Fine a) (hb : Fine b) :
    Fine (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem Fine.error {e : Error} : Fine (.error e) := fun _ _ h => by cases h

theorem Fine.ok {n : Node} {p : Parser} (h : inBounds n = true) : Fine (.ok (n, p)) :=
  fun _ _ h' => by cases h'; exact h

theorem escaped_fine (p : Parser) (at' : Nat) (inside : Bool) : Fine (escaped p at' inside) := by
  unfold escaped
  refine .ite .error ?_
  dsimp only
  repeat' first | exact .error | exact .ok rfl | refine .ite ?_ ?_

theorem cls_fine (p : Parser) (at' : Nat) : Fine (cls p at') := by
  intro n q h
  unfold cls at h
  obtain ⟨⟨rs, r⟩, -, h⟩ := ok_bind h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl

theorem bounds_fine {p q : Parser} {min : Nat} {max : Option Nat}
    (h : bounds p = .ok ((min, max), q)) : min ≤ 1000 ∧ ∀ m ∈ max, min ≤ m ∧ m ≤ 1000 := by
  unfold bounds at h
  obtain ⟨⟨m, r⟩, -, h⟩ := ok_bind h
  obtain ⟨⟨m', r'⟩, -, h⟩ := ok_bind h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hc
    cases h
    refine ⟨by omega, fun x hx => ?_⟩
    cases hx
    simp only [Option.any_some, decide_eq_true_eq] at hc
    omega

theorem quantified_fine {n : Node} (hn : inBounds n = true) (p : Parser) :
    Fine (quantified n p) := by
  intro m q h
  unfold quantified at h
  split at h
  · cases h; exact hn
  · dsimp only at h
    obtain ⟨⟨⟨min, max⟩, r⟩, h1, h⟩ := ok_bind h
    have hb : min ≤ 1000 ∧ ∀ m ∈ max, min ≤ m ∧ m ≤ 1000 := by
      unfold repeats at h1
      split at h1
      · exact bounds_fine h1
      split at h1
      · cases h1; exact ⟨by omega, fun _ h => by cases h⟩
      split at h1
      · cases h1; exact ⟨by omega, fun _ h => by cases h⟩
      · cases h1; exact ⟨by omega, fun _ h => by cases h; omega⟩
    have hf : ∀ greedy, inBounds (.rep n min max greedy) = true := fun greedy => by
      cases max with
      | none => simp [inBounds, hn, hb.1]
      | some m => have := hb.2 m rfl; simp [inBounds, hn, this]
    have hr : ∀ greedy r, Fine (repeated (.rep n min max greedy) r) := fun greedy r =>
      .ite .error (.ok (hf greedy))
    dsimp only at h
    split at h
    · exact hr _ _ _ _ h
    · exact hr _ _ _ _ h

theorem parser_fine (turns : Nat) : (∀ p, Fine (alternatives turns p)) ∧
    (∀ ns p ms q, allInBounds ns = true → others turns ns p = .ok (ms, q) → allInBounds ms = true) ∧
    (∀ ns p, allInBounds ns = true → Fine (sequence turns ns p)) ∧
    (∀ p, Fine (single turns p)) ∧ ∀ p at', Fine (group turns p at') := by
  induction turns with
  | zero =>
    refine ⟨fun p n q h => ?_, fun ns p ms q _ h => ?_, fun ns p _ n q h => ?_, fun p n q h => ?_,
      fun p at' n q h => ?_⟩ <;> cases h
  | succ turns ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
    refine ⟨fun p n q h => ?_, fun ns p ms q hns h => ?_, fun ns p hns n q h => ?_,
      fun p n q h => ?_, fun p at' n q h => ?_⟩
    · unfold alternatives at h
      obtain ⟨⟨m, r⟩, h1, h⟩ := ok_bind h
      obtain ⟨⟨ms, r'⟩, h2, h⟩ := ok_bind h
      have h3 := ih2 [m] r ms r' (by simp [allInBounds, ih3 [] p rfl m r h1]) h2
      cases h
      split
      · simpa [allInBounds] using h3
      · exact h3
    · unfold others at h
      split at h
      · obtain ⟨⟨m, r⟩, h1, h⟩ := ok_bind h
        refine ih2 _ _ _ _ ?_ h
        rw [allInBounds_iff] at hns ⊢
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hns x hx
        · cases List.mem_singleton.1 hx; exact ih3 [] _ rfl m r h1
      · cases h; exact hns
    · unfold sequence at h
      split at h
      · obtain ⟨⟨m, r⟩, h1, h⟩ := ok_bind h
        obtain ⟨⟨m', r'⟩, h2, h⟩ := ok_bind h
        refine ih3 _ _ ?_ _ _ h
        rw [allInBounds_iff] at hns ⊢
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hns x hx
        · cases List.mem_singleton.1 hx; exact quantified_fine (ih4 p m r h1) r m' r' h2
      · cases h
        split
        · rfl
        · simpa [allInBounds] using hns
        · exact hns
    · unfold single at h
      dsimp only at h
      split at h
      · exact ih5 _ _ _ _ h
      split at h
      · exact cls_fine _ _ _ _ h
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      split at h
      · exact escaped_fine _ _ _ _ _ h
      split at h
      · cases h
      · cases h; rfl
    · unfold group at h
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨m, r⟩, h1, h⟩ := ok_bind h
      dsimp only at h
      have := ih1 _ m r h1
      split at h
      · cases h
      cases h
      split
      · exact this
      · exact this

/-- The program of a pattern that compiles has at most 300,003 instructions, so that a search
has at most as many threads (std.regex). -/
theorem compile_length {source : List Nat} {program : List Op} {groups : Nat}
    (h : compile source = .ok (program, groups)) : program.length ≤ 300003 := by
  unfold compile parse at h
  cases hp : alternatives (turns source.length) ⟨source, 0, 0, 0⟩ with
  | error e => rw [hp] at h; cases h
  | ok r =>
    obtain ⟨n, p⟩ := r
    rw [hp] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hs
      cases h
      have := count_le n ((parser_fine _).1 _ n p hp) (by omega)
      unfold Regex.program
      rw [emit_eq, List.length_append, List.length_append, List.length_append, length_code]
      simp only [List.length_singleton]; omega

/-! ## Examples, those of the source first -/

def ascii (s : String) : List Nat := s.toList.map Char.toNat

def failure (s : String) : Option Error := match compile (ascii s) with
  | .ok _ => none
  | .error e => some e

/-- The slots of the match of a pattern in a text. -/
def captures (s text : String) : Option Slots := match compile (ascii s) with
  | .ok (program, groups) => search program (ascii text) (List.replicate (2 * groups + 2) none) 0
  | .error _ => none

#guard ((compile (ascii "a(b)c")).toOption.map Prod.snd) = some 1
#guard failure "a(b" = some (.unclosed 1) ∧ failure "*a" = some (.unexpected 0)
#guard failure "[z-a]" = some (.order 1) ∧ failure "\\q" = some (.escape 0)
#guard captures "b+" "abbc" = some [some 1, some 3] ∧ captures "^b" "abc" = none
#guard captures "a|ab" "ab" = some [some 0, some 1]
#guard captures "(a)|(b)" "b" = some [some 0, some 1, none, none, some 0, some 1]
#guard failure "a{3,2}" = some (.order 1) ∧ failure "a{1001}" = some (.order 1)
#guard failure "a{2" = some (.unclosed 1) ∧ failure "a{x}" = some (.unexpected 2)
#guard failure "a**" = some (.unexpected 2) ∧ failure "a)" = some (.unexpected 1)
#guard failure "[a" = some (.unclosed 0) ∧ failure "[\\b]" = some (.escape 1)
#guard failure "[]a]" = none ∧ captures "[^]a]" "]ab" = some [some 2, some 3]
#guard captures "(?:ab?)+?c" "ababac" = some [some 0, some 6]
#guard captures "\\bcat\\b" "concat cat" = some [some 7, some 10]
-- A group that captures counts two more than its content, and `(?:…)` nothing.
#guard (parse (ascii "(?:a{998}){50}")).toOption.map (size ·.1) = some 99901
#guard (parse (ascii "(a{998}){49}")).toOption.map (size ·.1) = some 98001
#guard failure "(a{998}){50}" = some .tooLarge
-- Patterns whose repetitions may match nothing.
#guard captures "(a|b*)*" "ab" = some [some 0, some 2, some 2, some 2]
#guard captures "(^|a){2}b" "ab" = some [some 0, some 2, some 0, some 1]

end Stilt.Library.Regex
