import Lean.ToExpr
import Stilt.Grammar.CheckWays
import Stilt.Grammar.ClassSets
import Stilt.Grammar.FirstError

/-!
# Before an error, the text goes on to a program

`Solve.words` finds, once, a word that finishes each point of the productions, and
`Solve.enders` the tokens that end each name. `ways` checks them, and what follows is the first
half of syntax.grammar-errors: the tokens before an error go on to a program. `parseTokens_error`
has the other half, that with the token at the error, no text does.
-/

namespace Stilt.Grammar

open Stilt.Lexical

namespace Solve

def pointsOf (m : Name) : List (Point Term Name) := (grammar.points 100000 m).getD []

/-- The tokens that end each name wherever it can end, and that end the names it ends with. -/
def enders : Array Nat :=
  let all := 2 ^ 200 - 1
  let own := Name.all.foldl (fun a m => a.set! m.index ((pointsOf m).foldl (fun r p =>
    if p.nullable then r &&& (all ^^^ grammar.union p.heads) else r) all)) zeros
  let ends := places.filterMap fun (m, n, _, last) => if last then some (m, n) else none
  iterate (fun a => ends.foldl (fun a (m, n) => a.modify m.index (· &&& a[n.index]!)) a) 80 own

/-- A point, with the tokens that its word may begin with, its word if it has one yet, and each
token that it can go on with. -/
structure Place where
  point : Point Term Name
  allowed : Nat
  word : Option (List Nat)

def classCount : Nat := 200

/-- The points of each name. -/
def initial : Array (Array Place) :=
  let ends := enders
  Name.all.foldl (fun a m =>
    let ps := pointsOf m
    let inner := ps.flatMap fun p => p.heads.filterMap fun s => match s with
      | .node n => some (p.next s, ends[n.index]!)
      | .term _ => none
    a.set! m.index (ps.map fun p => {
      point := p
      allowed := inner.foldl (fun r (q, e) => if q = p then r &&& e else r) (2 ^ classCount - 1)
      word := if p.nullable then some [] else none }).toArray) (.replicate 80 #[])

def wordOf (a : Array (Array Place)) (m : Name) (p : Point Term Name) : Option (List Nat) :=
  (a[m.index]!.find? (·.point = p)).bind (·.word)

/-- A word of `m` from `p` that begins with the class `c`. -/
def from_ (a : Array (Array Place)) : (depth : Nat) → Name → Point Term Name → Nat →
    Option (List Nat)
  | 0, _, _, _ => none
  | depth + 1, m, p, c =>
    match grammar.choose p c with
    | none => none
    | some s => do
      let rest ← wordOf a m (p.next s)
      match s with
      | .term _ => return c :: rest
      | .node n => return (← from_ a depth n [production n] c) ++ rest

/-- The shortest of the words that a point has so far. -/
def shortest (a : Array (Array Place)) (m : Name) (pl : Place) : Option (List Nat) :=
  (List.range classCount).foldl (fun best c =>
    if pl.allowed.testBit c then
      match best, from_ a 80 m pl.point c with
      | some b, some w => if w.length < b.length then some w else some b
      | none, w => w
      | b, none => b
    else best) none

/-- Finds words for the points that have none, `fuel` rounds at most. -/
def solve : (fuel : Nat) → Array (Array Place) → Array (Array Place)
  | 0, a => a
  | fuel + 1, a =>
    let b := Name.all.foldl (fun b m => b.modify m.index fun ps => ps.map fun pl =>
      if pl.word.isSome then pl else { pl with word := shortest a m pl }) a
    if b.all (·.all (·.word.isSome)) then b else solve fuel b

/-- A word as one number: a byte for each class, one more than it. -/
def packWord (w : List Nat) : Nat := w.foldr (fun c n => n * 256 + (c + 1)) 0

def packedWords : List (List Nat) :=
  (solve 40 initial).toList.map fun ps => ps.toList.map fun pl => packWord (pl.word.getD [])

unsafe def evalListUnsafe (e : Lean.Expr) : Lean.MetaM (List (List Nat)) :=
  Lean.Meta.evalExpr (List (List Nat)) (Lean.toTypeExpr (List (List Nat))) e

@[implemented_by evalListUnsafe]
opaque evalList (e : Lean.Expr) : Lean.MetaM (List (List Nat))

/-- `lists% e` is the lists that `e` evaluates to, written out. -/
elab "lists% " e:term : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (some (Lean.toTypeExpr (List (List Nat))))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  return Lean.toExpr (← evalList (← Lean.instantiateMVars e))

end Solve

def endersTable : Nat := literal% Solve.pack Solve.enders
def wordTable : List (List Nat) := lists% Solve.packedWords

def enders (n : Name) : Nat := row endersTable n.index

def unpackWord : (fuel : Nat) → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 256 - 1) :: unpackWord fuel (n / 256)

def words (m : Name) : List (List Nat) := ((wordTable[m.index]?).getD []).map (unpackWord 64)

theorem ways_checked : Name.all.all (grammar.waysOf 100000 200 enders words) := by decide +kernel

theorem ways : grammar.Ways enders (grammar.wordAt 100000 words) :=
  Grammar.ways_of sound.nonempty fun m => List.all_eq_true.1 ways_checked m m.mem_all

/-! ## Errors -/

/-- A token of a class, by the class's number. The parser looks at nothing else of a token. -/
def tokenOf (c : Nat) : Seen where
  class_ := (classOf c).getD .endOfFile
  tok := .sep

theorem words_classes : Name.all.all (fun m =>
    (words m).all (·.all fun c => (tokenOf c).index = c)) := by decide +kernel

theorem tokenOf_index (m : Name) (p : Point Term Name) :
    ∀ c ∈ grammar.wordAt 100000 words m p, (tokenOf c).index = c := by
  intro c hc
  obtain ⟨w, hw, hc⟩ := Grammar.mem_wordAt hc
  simpa using List.all_eq_true.1
    (List.all_eq_true.1 (List.all_eq_true.1 words_classes m m.mem_all) w hw) c hc

/-- The tokens before the one where `parseAs` stops go on to a program. `v` holds one token for
each class: this is about classes, and no text is shown to have those tokens. -/
theorem parseAs_viable {n : Name} {us r : List Seen} (h : parseAs n (us ++ r) = .error r) :
    ∃ v f, IsTree n (us ++ v) f ∧ Settled n f := by
  obtain ⟨us', v, f, hu, hf⟩ := Grammar.parse_viable sound ways tokenOf_index h
  obtain rfl := List.append_cancel_right hu
  exact ⟨v, f, parseAs_eq_tree.1 ((Grammar.parse_eq_tree sound).2 hf)⟩

/-- Where `goesOnTo` says yes, one of the ways to read the tokens goes on to a program. -/
theorem goesOnTo_spec {n : Name} {us : List Seen} (h : goesOnTo n us) :
    ∃ vs ∈ readings us, ∃ ws f, IsTree n (vs ++ ws) f ∧ Settled n f := by
  obtain ⟨vs, hv, hp⟩ := List.any_eq_true.1 h
  refine ⟨vs, hv, ?_⟩
  cases he : parseAs n vs with
  | tree f => exact ⟨[], f, by simpa using parseAs_eq_tree.1 he⟩
  | error rest =>
    cases rest with
    | nil => exact parseAs_viable (r := []) (by simpa using he)
    | cons u r => simp [he] at hp

/-- A grammar error is at the first token from which no program can continue
(syntax.grammar-errors): the tokens before it, read in one of the ways that they can be, go on to a
program, and with it no text does, whatever comes after it.

Missing from syntax.grammar-errors: that a text has the tokens that go on, which are given by their
classes, and where the error is in a file with doc comments, which `parseFile` finds in the same
way. `Solve.words` picks a word for each point of the productions without looking at what is beside
it, while `classify` gives a token its class from the token after it, as a name before a `:`, and
from whether it is in a quote. So the last token before the error, each word and each two words side
by side would have to be checked to have the classes that `classify` gives them. -/
theorem error_first {n : Name} {eof : Nat × Nat} {ts : List Placed} {u : Seen} {r : List Seen}
    (h : parseTokens n (classify eof ts) = .error (u :: r)) :
    (∃ us, classify eof ts = us ++ u :: r
        ∧ ∃ vs ∈ readings us, ∃ ws f, IsTree n (vs ++ ws) f ∧ Settled n f)
      ∧ (u.class_ = .endOfFile ∨ ∃ pre t rest, ts = pre ++ t :: rest ∧ u.tok = t.tok
        ∧ u.offset = t.offset
        ∧ ∀ eof' rest' f, ¬ (IsTree n (classify eof' (pre ++ t :: rest')) f ∧ Settled n f)) := by
  refine ⟨?_, (parseTokens_error h).2⟩
  unfold parseTokens at h
  split at h
  · cases h
  rename_i start he
  simp only [Grammar.Answer.error.injEq] at h
  obtain ⟨xs, hx⟩ := Grammar.parse_suffix sound he
  have hxs : (classify eof ts).take ((classify eof ts).length - start.length) = xs := by
    simp [hx]
  rw [hxs] at h
  obtain ⟨ws, hw, hgo, _⟩ := firstError_spec (n := n) (us := start) (vs := xs)
  rw [h] at hw
  refine ⟨xs ++ ws, by rw [hx, hw, List.append_assoc], ?_⟩
  rcases hgo with rfl | hgo
  · rw [List.append_nil]
    refine ⟨xs, readings_self fun v hv => ?_, parseAs_viable (hx ▸ he)⟩
    exact own_of_classify (hx ▸ List.mem_append_left _ hv)
  · exact goesOnTo_spec hgo

end Stilt.Grammar
