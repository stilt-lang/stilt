import Stilt.Grammar.Parser
import Stilt.Grammar.Rules.Occurs

/-!
# The text that an edit puts in a part's place

A part is a declaration or its body (edits.parts). This module is about both in the grammar of the
language, over the trees of `Stilt.Grammar`:

* `declaration_starts` says where a declaration begins: its doc comments and its `pub` are in it
  (edits.extents);
* `body_ends` gives the body of each kind of declaration: the tokens that end it, from its block or
  its `=` on (edits.bodies);
* `part_replaced` says why an edit asks that its text be one instance of the part, and no more
  (edits.new-text). The file with the text in the part's place has one tree, which is the tree of
  the file before with the part's own tree replaced. So the edit changes no other declaration, and
  no other part of its own.

The second is no matter of course. The grammar has choices that the next token settles, as an
operator after `return a` that goes on with the operand, and a part's new text changes the tokens
next to those before and after it. It holds since a part begins and ends where the grammar leaves
no choice (`first_settled`, `next_settled`).
-/

namespace Stilt.Edits.NewText

open Stilt.Grammar Stilt.Lexical

/-! ## Where a declaration begins -/

/-- Doc comments begin the declaration that they document, and `pub` comes first in one or after
them: both are in the trees of an `item` or of a member. So a declaration runs from its first doc
comment, or from its first token when it has none, `pub` included (edits.extents).

Missing from edits.extents: the comments that a part holds. -/
theorem declaration_starts {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    (.term .doc ∈ k.syms →
        n ∈ [Name.item, .inherentMember, .implMember, .traitMember, .operation]) ∧
      Preceded (· = none) (· = .term .doc) k.syms ∧
      (word .pub ∈ k.syms → n ∈ [Name.item, .inherentMember]) ∧
      Preceded (fun s => s = none ∨ s = some (.term .doc)) (· = word .pub) k.syms := by
  have hc := all_names (q := fun n =>
    (n ∈ [Name.item, .inherentMember, .implMember, .traitMember, .operation] ||
        (production n).every (· ≠ .term .doc)) &&
      prevIs (· = none) (· = .term .doc) n &&
      (n ∈ [Name.item, .inherentMember] || (production n).every (· ≠ word .pub)) &&
      prevIs (fun s => s = none ∨ s = some (.term .doc)) (· = word .pub) n) (by decide +kernel) n
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
  exact ⟨fun hs => h₁.resolve_right fun hn => lacks _ hn h hs, preceded h₂ h,
    fun hs => h₃.resolve_right fun hn => lacks _ hn h hs, preceded h₄ h⟩

/-! ## Bodies -/

/-- What a body begins with: a block, or the `=` before a hole or an initializer. -/
def begins (s : Symbol) : Bool := s = node .block || s = tok .eq

/-- The symbols of a declaration from its body on, read one by one. -/
def readBody : List Symbol → Symbol → List Symbol
  | [], s => if begins s then [s] else []
  | b, s => b ++ [s]

theorem readBody_split (w : List Symbol) : ∃ u, w = u ++ w.foldl readBody [] ∧
    ∀ s ∈ u, begins s = false := by
  suffices ∀ w b, b ≠ [] → w.foldl readBody b = b ++ w by
    induction w with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons s w ih =>
      by_cases hs : begins s
      · exact ⟨[], by simp [readBody, hs, this], by simp⟩
      · obtain ⟨u, hu, hn⟩ := ih
        refine ⟨s :: u, ?_, by simpa [hs] using hn⟩
        simpa [readBody, hs] using hu
  intro w
  induction w with
  | nil => simp
  | cons s w ih =>
    intro b hb
    obtain ⟨c, b', rfl⟩ := List.exists_cons_of_ne_nil hb
    simp [readBody, ih]

/-- The bodies that each kind of declaration can have. The `inherentMember`s and the `implMember`s
are functions and constants, and so is an `item` that is neither a declaration of its own kind nor
an exported or foreign function. -/
def bodiesOf : Name → List (List Symbol)
  | .fn => [[node .block], [tok .eq, tok .question]]
  | .macro | .test => [[node .block]]
  | .const => [[tok .eq, node (.expr .fallback false)]]
  | .traitMember =>
    [[], [node .block], [tok .eq, tok .question], [tok .eq, node (.expr .fallback false)]]
  | _ => []

/-- The body of a function is its block or its `= ?`, that of a macro and of a test its block, and
that of a constant the expression after its `=`. It ends the declaration, and nothing before it is
one, so a declaration has one body. A member of a trait may have none (edits.bodies).

Missing from edits.bodies: that these are the bodies of errors.phases, and that a doc example and a
property belong to their declaration. -/
theorem body_ends {n : Name} (hn : n ∈ [Name.fn, .macro, .test, .const, .traitMember]) {k : Trees}
    {x : Option Seen} (h : Occurs n k x) :
    ∃ u, ∃ b ∈ bodiesOf n, k.syms = u ++ b ∧ ∀ s ∈ u, begins s = false := by
  let w (n : Name) : Watch (List Symbol) :=
    ⟨[], readBody, fun p b => !p.nullable || b ∈ bodiesOf n⟩
  have hw : (w n).check n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨q, hf, hq, -⟩ := Watch.finish hw h
  obtain ⟨u, hu, hb⟩ := readBody_split k.syms
  exact ⟨u, _, by simpa [w, hq] using hf, hu, hb⟩

/-- A type, a trait, an effect and a pattern macro have no body, nor has an operation: no block and
no expression stands in one (edits.bodies). -/
theorem no_body {n : Name} (hn : n ∈ [Name.typeDecl, .trait, .effect, .operation, .syntax])
    {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    node .block ∉ k.syms ∧ node (.expr .fallback false) ∉ k.syms := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨lacks _ (by decide +kernel) h, lacks _ (by decide +kernel) h⟩

/-! ## Replacing a part -/

/-- The productions that a declaration is, in the grammar of its place, each with the one that holds
it: an `item` of a file, a member of an `impl` block, and a member of a trait (edits.new-text). -/
def holds : List (Name × Name) :=
  [(.file, .item), (.item, .inherentMember), (.item, .implMember), (.trait, .traitMember)]

/-- The declarations that a block ends. -/
def blocked : List Name := [.fn, .item, .traitMember, .macro, .test]

/-- `Put n k k' m f f'`: the trees `f` of the production `m` have, at some depth, a part that is the
production `n` with the trees `k`, and `f'` has `k'` in its place. A body ends its declaration
(`body_ends`). -/
inductive Put (n : Name) (k k' : Trees) : Name → Trees → Trees → Prop where
  | declaration {m : Name} {r : Trees} : (m, n) ∈ holds → Put n k k' m (.node n k r) (.node n k' r)
  | block {m : Name} : m ∈ blocked → n = .block →
      Put n k k' m (.node n k .nil) (.node n k' .nil)
  | initializer {a : Seen} : n = .expr .fallback false →
      Put n k k' .const (.leaf (.punct .eq) a (.node n k .nil))
        (.leaf (.punct .eq) a (.node n k' .nil))
  | inside {m i : Name} {j j' r : Trees} : Put n k k' i j j' →
      Put n k k' m (.node i j r) (.node i j' r)
  | afterToken {m : Name} {t : Term} {a : Seen} {r r' : Trees} : Put n k k' m r r' →
      Put n k k' m (.leaf t a r) (.leaf t a r')
  | afterNode {m i : Name} {j r r' : Trees} : Put n k k' m r r' →
      Put n k k' m (.node i j r) (.node i j r')

variable {n : Name} {k k' : Trees} {m : Name} {f f' : Trees}

/-- The text outside the part stays as it is. -/
theorem Put.yield (h : Put n k k' m f f') :
    ∃ u v, f.yield = u ++ k.yield ++ v ∧ f'.yield = u ++ k'.yield ++ v := by
  induction h with
  | @declaration _ r _ => exact ⟨[], r.yield, rfl, rfl⟩
  | block _ _ => exact ⟨[], [], rfl, rfl⟩
  | @initializer a _ => exact ⟨[a], [], rfl, rfl⟩
  | @inside _ _ _ _ r _ ih =>
    obtain ⟨u, v, h, h'⟩ := ih
    exact ⟨u, v ++ r.yield, by simp [Forest.yield, h], by simp [Forest.yield, h']⟩
  | @afterToken _ _ a _ _ _ ih =>
    obtain ⟨u, v, h, h'⟩ := ih
    exact ⟨a :: u, v, by simp [Forest.yield, h], by simp [Forest.yield, h']⟩
  | @afterNode _ _ j _ _ _ ih =>
    obtain ⟨u, v, h, h'⟩ := ih
    exact ⟨j.yield ++ u, v, by simp [Forest.yield, h], by simp [Forest.yield, h']⟩

theorem Put.syms (h : Put n k k' m f f') : f'.syms = f.syms := by
  induction h with
  | declaration _ | block _ _ | initializer _ | inside _ _ => rfl
  | afterToken _ ih | afterNode _ ih => simp [Forest.syms, ih]

theorem Put.derives (hk : (production n).Gen k'.syms) (hd : grammar.Derives Seen.index k')
    (h : Put n k k' m f f') : grammar.Derives Seen.index f → grammar.Derives Seen.index f' := by
  induction h with
  | declaration _ | block _ _ => exact fun h => ⟨hk, hd, h.2.2⟩
  | initializer _ => exact fun h => ⟨h.1, hk, hd, h.2.2.2⟩
  | inside h ih => exact fun hf => ⟨h.syms ▸ hf.1, ih hf.2.1, hf.2.2⟩
  | afterToken _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | afterNode _ ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩

/-- A token that settles no choice when it comes next: no production goes on at it where it could
end. -/
def Calm (a : Seen) : Prop := ∀ m, (tables.choices.goesOn m).testBit a.index = false

theorem apart {a b x : Nat} (h : a &&& b = 0) (hb : b.testBit x) : a.testBit x = false := by
  have := congrArg (·.testBit x) h
  simpa [Nat.testBit_and, hb] using this

/-- A declaration and a block begin with a token at which nothing before them goes on. -/
theorem first_settled {a : Seen}
    (hn : n ∈ [Name.item, .inherentMember, .implMember, .traitMember, .block])
    (ha : (grammar.first n).testBit a.index) : Calm a := fun m => by
  refine apart ?_ ha
  have h : ∀ n ∈ [Name.item, .inherentMember, .implMember, .traitMember, .block],
      Name.all.all fun m => tables.choices.goesOn m &&& grammar.first n == 0 := by decide +kernel
  exact beq_iff_eq.1 (all_names (h n hn) m)

/-- And what comes after a declaration is one too, at which nothing in it goes on. -/
theorem next_settled {a : Seen}
    (hm : m ∈ Name.const :: .inherentMember :: .implMember :: blocked)
    (ha : (tables.follow m).testBit a.index) : Calm a := fun i => by
  refine apart ?_ ha
  have h : ∀ m ∈ Name.const :: .inherentMember :: .implMember :: blocked,
      Name.all.all fun i => tables.choices.goesOn i &&& tables.follow m == 0 := by decide +kernel
  exact beq_iff_eq.1 (all_names (h m hm) i)

/-- Trees settle their choices before any calm token, if they do at the end of the text. -/
theorem obeys_next {p : Point Term Name} {next next' : Option Seen}
    (hn : ∀ a, next' = some a → Calm a) :
    grammar.Obeys Seen.index tables.choices m p f next →
      grammar.Obeys Seen.index tables.choices m p f next' := by
  induction f generalizing m p next next' with
  | nil => exact fun _ a ha hb => by rw [hn a ha m] at hb; cases hb
  | leaf t a r ih => exact fun h => ⟨h.1, ih hn h.2⟩
  | node i j r ihj ihr =>
    refine fun h => ⟨h.1, ?_, ihr hn h.2.2⟩
    cases hr : r.yield.head? with
    | none => exact ihj (by simpa using hn) h.2.1
    | some b => simpa [hr] using h.2.1

/-- A file is in no other production. -/
theorem no_file {p : Point Term Name} (hp : grammar.Reach m p) : node .file ∉ p.heads := by
  have h : Name.all.all (fun n => match grammar.points tables.fuel n with
      | none => false
      | some ps => ps.all (node .file ∉ ·.heads)) := by decide +kernel
  have := List.all_eq_true.1 h m m.mem_all
  split at this
  · cases this
  · next ps hps => simpa using List.all_eq_true.1 this p (Grammar.mem_points hps hp)

/-- What comes after a production in one that holds it can follow it. -/
theorem follows {i : Name} {p : Point Term Name} {r : Trees} {next : Option Seen}
    (hp : grammar.Reach m p) (hf : p.Gen (node i :: r.syms))
    (hr : grammar.Derives Seen.index r)
    (hn : ∀ a, next = some a → (tables.follow m).testBit a.index) :
    ∀ a, r.yield.head?.or next = some a → (tables.follow i).testBit a.index := by
  intro a ha
  have hm := Point.mem_heads hf
  have hg := Point.gen_cons.1 hf
  cases hy : r.yield.head? with
  | some b =>
    obtain rfl : b = a := by simpa [hy] using ha
    obtain ⟨s, hs, hb⟩ := Grammar.Derives.head sound hg hr hy
    exact listed.inside m p hp i hm s hs _ hb
  | none =>
    have hz := Grammar.yield_eq_nil sound hr hy
    subst hz
    exact listed.last m p hp i hm (Point.nullable_iff.2 hg) _
      (hn a (by simpa [Forest.yield] using ha))

/-- No production but a file begins with a part, so the first token of one stays. -/
theorem Put.head (h : Put n k k' m f f') : m ≠ .file → (production m).Gen f.syms →
    grammar.Derives Seen.index f → f'.yield.head? = f.yield.head? := by
  induction h with
  | declaration hm =>
    intro hf hg _
    have h : ∀ q ∈ holds, q.1 ≠ .file → node q.2 ∉ (production q.1).heads := by decide +kernel
    exact absurd (Rx.mem_heads hg) (h _ hm hf)
  | block hm hn =>
    subst hn
    intro _ hg _
    have h : ∀ m ∈ blocked, node .block ∉ (production m).heads := by decide +kernel
    exact absurd (Rx.mem_heads hg) (h _ hm)
  | initializer _ | afterToken _ _ => exact fun _ _ _ => rfl
  | @inside m i j j' r _ ih =>
    intro _ hg hd
    have hi : i ≠ .file := by
      rintro rfl
      have := all_names (q := fun m => (production m).every (· ≠ node .file)) (by decide +kernel) m
      simpa [Forest.syms, node] using Rx.every_spec hg this (node .file) List.mem_cons_self
    simp only [Forest.yield, List.head?_append, ih hi hd.1 hd.2.1]
  | @afterNode m i j _ _ _ _ =>
    intro _ _ hd
    obtain ⟨a, ha, -⟩ := Grammar.Derives.first sound hd.1 hd.2.1
    simp [Forest.yield, List.head?_append, ha]

/-- The first token of the trees that hold a part stays, or becomes the part's, which is calm. -/
theorem Put.head_calm (hk : (production n).Gen k'.syms) (hd : grammar.Derives Seen.index k')
    (h : Put n k k' m f f') (hf : grammar.Derives Seen.index f)
    (hi : ∀ i j r, f = .node i j r → i ≠ .file) :
    f'.yield.head? = f.yield.head? ∨ ∃ a, f'.yield.head? = some a ∧ Calm a := by
  have part {r : Trees}
      (hn : n ∈ [Name.item, .inherentMember, .implMember, .traitMember, .block]) :
      ∃ a, (Forest.node n k' r).yield.head? = some a ∧ Calm a := by
    obtain ⟨a, ha, hb⟩ := Grammar.Derives.first sound hk hd
    exact ⟨a, by simp [Forest.yield, List.head?_append, ha], first_settled hn hb⟩
  cases h with
  | declaration hm =>
    have h : ∀ q ∈ holds,
        q.2 ∈ [Name.item, .inherentMember, .implMember, .traitMember, .block] := by decide
    exact .inr (part (h _ hm))
  | block _ hn => exact .inr (part (by simp [hn]))
  | initializer _ | afterToken _ => exact .inl rfl
  | inside h =>
    exact .inl (by simp only [Forest.yield, List.head?_append,
      h.head (hi _ _ _ rfl) hf.1 hf.2.1])
  | @afterNode _ i j _ _ _ =>
    obtain ⟨a, ha, -⟩ := Grammar.Derives.first sound hf.1 hf.2.1
    exact .inl (by simp [Forest.yield, List.head?_append, ha])

/-- The trees with a part replaced settle each choice as the rules say. -/
theorem Put.obeys (hk : IsTree n k'.yield k') (hs : Settled n k') (h : Put n k k' m f f') :
    ∀ (p : Point Term Name) (next : Option Seen), grammar.Reach m p → p.Gen f.syms →
      grammar.Derives Seen.index f →
      (∀ a, next = some a → (tables.follow m).testBit a.index) →
      grammar.Obeys Seen.index tables.choices m p f next →
      grammar.Obeys Seen.index tables.choices m p f' next := by
  obtain ⟨a', ha', hfirst⟩ := Grammar.Derives.first sound hk.1 hk.2.1
  have settles {m : Name}
      (hc : (goesFirst m).all fun t => grammar.mask t &&& grammar.first n == 0)
      {p : Point Term Name} : ∀ t ∈ tables.choices.first m, .term t ∈ p.heads →
        ∀ a, k'.yield.head? = some a → (grammar.mask t).testBit a.index = false := by
    intro t ht _ a ha
    cases ha'.symm.trans ha
    exact apart (beq_iff_eq.1 (List.all_eq_true.1 hc t ht)) hfirst
  induction h with
  | declaration hm =>
    intro p next hp hg hd hn ho
    have hc : ∀ q ∈ holds, ((goesFirst q.1).all fun t =>
        grammar.mask t &&& grammar.first q.2 == 0) ∧
        q.2 ∈ Name.const :: .inherentMember :: .implMember :: blocked := by decide +kernel
    exact ⟨settles (hc _ hm).1, obeys_next (fun a ha =>
      next_settled (hc _ hm).2 (follows hp hg hd.2.2 hn a ha)) hs, ho.2.2⟩
  | block hm he =>
    subst he
    intro p next _ _ _ hn ho
    have hc : ∀ m ∈ blocked, ((goesFirst m).all fun t =>
        grammar.mask t &&& grammar.first .block == 0) := by decide +kernel
    exact ⟨settles (hc _ hm), obeys_next (fun a ha => next_settled
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
      (hn a (by simpa [Forest.yield] using ha))) hs, ho.2.2⟩
  | initializer he =>
    intro p next _ _ _ hn ho
    exact ⟨ho.1, fun t ht => absurd ht (by simp [tables, goesFirst]), obeys_next (fun a ha =>
      next_settled List.mem_cons_self (hn a (by simpa [Forest.yield] using ha))) hs, ho.2.2.2⟩
  | @inside m i j j' r h ih =>
    intro p next hp hg hd hn ho
    have hi : i ≠ .file := fun he => by
      subst he
      exact no_file hp (Point.mem_heads hg)
    exact ⟨fun t ht hh a ha => ho.1 t ht hh a (h.head hi hd.1 hd.2.1 ▸ ha),
      ih _ _ .start ⟨_, List.mem_singleton_self _, hd.1⟩ hd.2.1 (follows hp hg hd.2.2 hn) ho.2.1,
      ho.2.2⟩
  | afterToken _ ih =>
    intro p next hp hg hd hn ho
    exact ⟨ho.1, ih _ _ (hp.step (Point.mem_heads hg)) (Point.gen_cons.1 hg) hd.2 hn ho.2⟩
  | @afterNode m i j r r' h ih =>
    intro p next hp hg hd hn ho
    have hr := hp.step (Point.mem_heads hg)
    have hgr := Point.gen_cons.1 hg
    refine ⟨ho.1, ?_, ih _ _ hr hgr hd.2.2 hn ho.2.2⟩
    rcases h.head_calm hk.1 hk.2.1 hd.2.2 (fun i' j' r'' he hf => by
      subst he hf
      exact no_file hr (Point.mem_heads hgr)) with he | ⟨a, ha, hc⟩
    · rw [he]
      exact ho.2.1
    · refine obeys_next (fun b hb => ?_) ho.2.1
      rw [ha] at hb
      cases hb
      exact hc

/-- **An edit changes its part and nothing else.** A file has one tree. When the text of an edit
parses as one instance of the part that it replaces, the file with the text in the part's place has
one tree too: that of the file before, where the part has the tree of the text. So the other
declarations, and what holds the part, read as they did (edits.new-text).

Missing from edits.new-text: a hole `= ?` in place of a block and a block in place of a hole, the
default of a trait's constant, the kind that a declaration keeps, its doc examples and properties,
and the lexing of the text where it stands. -/
theorem part_replaced {us new : List Seen} (hf : parseAs .file us = .tree f)
    (h : Put n k k' .file f f') (hk : parseAs n new = .tree k') :
    ∃ u v, us = u ++ k.yield ++ v ∧ parseAs .file (u ++ new ++ v) = .tree f' := by
  obtain ⟨⟨hg, hd, rfl⟩, ho⟩ := parseAs_eq_tree.1 hf
  obtain ⟨⟨hkg, hkd, rfl⟩, hks⟩ := parseAs_eq_tree.1 hk
  obtain ⟨u, v, hu, hu'⟩ := h.yield
  refine ⟨u, v, hu, parseAs_eq_tree.2 ⟨⟨h.syms ▸ hg, h.derives hkg hkd hd, hu'⟩, ?_⟩⟩
  exact h.obeys ⟨hkg, hkd, rfl⟩ hks _ _ .start ⟨_, List.mem_singleton_self _, hg⟩ hd (by simp) ho

/-! ## Examples -/

/-- Whether a text is one instance of a production. -/
def parses (n : Name) (cs : Text) : Bool :=
  match parseAs n (read cs).dropLast with
  | .tree _ => true
  | .error _ => false

def file (cs : Text) : Bool :=
  match parseFile cs with
  | .tree _ => true
  | .error _ => false

/-- A block is a function's body, and an item may give the function another name. -/
example : parses .block (text% "{ 1 + 2 }") ∧
    parses .item (text% "/// Twice.\npub fn g(x: i64) -> i64 { 2 * x }") := by decide +kernel

/-- A text that is more than one instance is no edit, though the file that it gives has a tree: it
would add a declaration to the file (edits.new-text). -/
example : parses .block (text% "{ 1 }\nfn g() { 2 }") = false ∧
    parses .item (text% "fn f() { 1 }\nfn g() { 2 }") = false ∧
    file (text% "fn f() { 1 }\nfn g() { 2 }") := by decide +kernel

/-- `part_replaced` is about parts. An operand of an expression has no address, and one that a sum
replaces isn't the sum any more: `x * y` becomes `a + b * y`, where `b * y` is the operand. -/
example :
    (match parseFile (text% "fn f() { a + b * y }"), parseFile (text% "fn f() { a + (b * y) }"),
        parseFile (text% "fn f() { (a + b) * y }") with
      | .tree f, .tree g, .tree h => printFile f == printFile g && printFile f != printFile h
      | _, _, _ => false) = true := by decide +kernel

end Stilt.Edits.NewText
