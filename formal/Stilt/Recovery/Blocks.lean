import Stilt.Recovery.OneForEach

/-!
# A bracket left out in a member

The block of a trait or an impl that breaks is cut into its members (errors.broken-blocks). It is
cut as a file is. Inside a bracket that a member leaves open, and after it, it is also cut before
each line that starts in the members' column with a word that begins a member. In this program,
`area` breaks at `fn name`, and `name` is read:

```stilt
type Square = { side: i64 }

impl Square {
  fn area(self) -> i64 {
    self.side * self.side

  fn name(self) -> str { "square" }
}

fn main() / io { print(Square { side: 2 }.name()) }
```

`one_for_each_member` proves that a block gives each of its members, whichever of them leave a
bracket open. `members_closed` proves that a bracket too many closes the block, so that it declares
no member after that one.

The members are those of `Stilt.Recovery.Resuming`, `Written`. The mark `Token.first`, which says
of a file's token that it starts in the first column, says here that it starts in the members'
column.
-/

namespace Stilt.Recovery

/-- Whether a token starts a line in the members' column with a word that begins a member, or is a
doc comment just above such a line. -/
def Token.resumes (t : Token) : Bool := t.first && (t.kind = .begins || t.kind = .doc)

/-- Whether a block is cut before `t`, before which `n` brackets are open inside the block, `left`
says whether a member left one open, and the token before is of kind `prev`. -/
def cutsBlock (n : Nat) (left : Bool) (prev : Kind) (t : Token) : Bool :=
  (n = 0 && prev = .sep && t.cuts) || ((n ≠ 0 || left) && t.resumes && prev ≠ .doc)

/-- Cuts a block's tokens: the rest of the member they start in, and the members after it, up to
the bracket that closes the block. -/
def cutMembers (n : Nat) (left : Bool) (prev : Kind) :
    List Token → List Token × List (List Token)
  | [] => ([], [])
  | t :: ts =>
    if cutsBlock n left prev t then
      let r := cutMembers (t.depth 0) (left || n ≠ 0) t.kind ts
      ([], (t :: r.1) :: r.2)
    else if t.kind = .closes && n = 0 then ([], [])
    else
      let r := cutMembers (t.depth n) left t.kind ts
      (t :: r.1, r.2)

/-- The members of a block, given the tokens after its `{` (errors.broken-blocks).

Missing from errors.broken-blocks: which words begin a member and which column is the members',
which the tokens say, what a member that breaks declares, and a trait or an impl that breaks before
its block. -/
def members (ts : List Token) : List (List Token) :=
  (cutMembers 0 false .other ts).1 :: (cutMembers 0 false .other ts).2

/-- Whether tokens before which `n` brackets are open close no bracket but those and their own. -/
def staysInside (n : Nat) : List Token → Bool
  | [] => true
  | t :: ts => !(t.kind = .closes && n = 0) && staysInside (t.depth n) ts

/-- A member that closes its brackets closes none of the block's. -/
theorem staysInside_of_scan : ∀ {ts : List Token} {n l : Nat}, scan n l ts = none →
    staysInside n ts = true
  | [], _, _, _ => rfl
  | t :: ts, n, l, h => by
    simp only [scan] at h
    split at h
    · cases h
    · rename_i ht
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ht
      simp only [staysInside, ht.2, Bool.not_false, Bool.true_and]
      exact staysInside_of_scan h

theorem Token.not_resumes {t : Token} (h : t.cuts = false) : t.resumes = false := by
  simp only [Token.cuts, Bool.or_eq_false_iff] at h
  simp [Token.resumes, h.1.1, h.1.2]

theorem cutsBlock_plain {t : Token} (h : t.cuts = false) (n : Nat) (left : Bool) (prev : Kind) :
    cutsBlock n left prev t = false := by
  simp [cutsBlock, h, Token.not_resumes h]

/-- Nothing cuts inside a member. -/
theorem cutMembers_plain (left : Bool) (rest : List Token) : ∀ (ts : List Token) n prev,
    (∀ t ∈ ts, t.cuts = false) → staysInside n ts = true →
      cutMembers n left prev (ts ++ rest) =
        let r := cutMembers (after n ts) left (ts.getLast?.elim prev Token.kind) rest
        (ts ++ r.1, r.2)
  | [], _, _, _, _ => rfl
  | t :: ts, n, prev, h, hw => by
    have ht := cutsBlock_plain (h t List.mem_cons_self) n left prev
    simp only [staysInside, Bool.and_eq_true, Bool.not_eq_true'] at hw
    have ih := cutMembers_plain left rest ts (t.depth n) t.kind
      (fun u hu => h u (List.mem_cons_of_mem _ hu)) hw.2
    simp only [List.cons_append, cutMembers, hw.1, ht, Bool.false_eq_true, ite_false, ih, after,
      List.foldl_cons]
    cases ts with
    | nil => rfl
    | cons u us => simp [List.getLast?_cons]

/-- What a block's members are: none has a word that begins a member inside it, or closes a bracket
that it doesn't open. The newline after a member is a separator, unless a bracket is left open
before it, as after `fn area(self -> i64 { 3 }`. `left` says whether a member before these left one
open. -/
def Members (left : Bool) : List Written → Prop
  | [] => True
  | d :: ds => (∀ t ∈ d.body, t.cuts = false) ∧ staysInside 0 d.body = true ∧
      (left = true ∨ after 0 d.body ≠ 0 ∨ d.body.getLast?.elim Kind.begins Token.kind = .sep) ∧
      Members (left || after 0 d.body ≠ 0) ds

/-- A member that is cut from what comes before it is read to its end, and so are those after it. -/
theorem cutMembers_next : ∀ {ds : List Written} {left : Bool} {n : Nat} {prev : Kind},
    Members (left || n ≠ 0) ds → (left = true ∨ n ≠ 0 ∨ prev = .sep) → prev ≠ .doc →
      cutMembers n left prev (ds.flatMap Written.tokens) = ([], ds.map Written.tokens)
  | [], _, _, _, _, _, _ => rfl
  | d :: ds, left, n, prev, h, hl, hp => by
    obtain ⟨hc, hw, he, hr⟩ := h
    have hk : ∀ {k : Kind}, (d.body.getLast?.elim Kind.begins Token.kind) = k →
        k ≠ .doc := by
      rintro _ rfl
      cases hg : d.body.getLast? with
      | none => simp
      | some t =>
        have := hc t (List.mem_of_getLast? hg)
        intro hd
        simp only [Option.elim_some] at hd
        simp [Token.cuts, hd] at this
    have ih := cutMembers_next (left := left || n ≠ 0) hr
      (by rcases he with he | he | he
          · exact .inl he
          · exact .inr (.inl he)
          · exact .inr (.inr he)) (hk rfl)
    have hb := cutMembers_plain (left || n ≠ 0) (ds.flatMap Written.tokens) d.body 0 .begins hc hw
    simp only [ih, List.append_nil] at hb
    have first : ∀ t : Token, t.first = true → (t.kind = .begins ∨ t.kind = .doc) →
        cutsBlock n left prev t = true := by
      intro t h1 h2
      have : t.cuts = true := by rcases h2 with h2 | h2 <;> simp [Token.cuts, h2]
      have : t.resumes = true := by rcases h2 with h2 | h2 <;> simp [Token.resumes, h1, h2]
      rcases hl with hl | hl | hl <;> by_cases hn : n = 0 <;> simp_all [cutsBlock]
    cases hdoc : d.doc with
    | none =>
      simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_none, List.nil_append,
        List.cons_append, cutMembers, first ⟨.begins, d.line, true, ()⟩ rfl (.inl rfl), ite_true,
        Token.depth, hb, List.map_cons]
    | some l =>
      have second : cutsBlock 0 (left || n ≠ 0) .doc ⟨.begins, d.line, true, ()⟩ = false := by
        simp [cutsBlock]
      simp only [List.flatMap_cons, Written.tokens, hdoc, Option.elim_some, List.cons_append,
        List.nil_append, cutMembers, first ⟨.doc, l, true, ()⟩ rfl (.inr rfl), ite_true, second,
        Token.depth, hb, List.map_cons, Bool.false_eq_true, ite_false, reduceCtorEq, decide_false,
        Bool.false_and]

/-- **A block gives each of its members, whichever of them leave a bracket open**
(errors.broken-blocks): each is a part of its own, with its own tokens.

Missing from errors.broken-blocks: a member that shares its first line with another, and one whose
word isn't in the members' column. -/
theorem one_for_each_member {d : Written} {ds : List Written} (h : Members false (d :: ds)) :
    members ((d :: ds).flatMap Written.tokens) = (d :: ds).map Written.tokens := by
  -- The first member isn't cut from what comes before it, but is read as one that is.
  have key : ∀ ts : List Token, members ((d.tokens ++ ts)) = (cutMembers 0 false .sep
      (d.tokens ++ ts)).2 := by
    intro ts
    cases hdoc : d.doc <;>
      simp [members, Written.tokens, hdoc, cutMembers, cutsBlock, Token.cuts, Token.depth]
  rw [List.flatMap_cons, key, ← List.flatMap_cons,
    cutMembers_next (left := false) (n := 0) (by simpa using h) (.inr (.inr rfl)) (by simp)]

/-- **A bracket too many closes the block** (errors.broken-blocks): the member that has it ends
there, and the block declares none after it. -/
theorem members_closed {d : Written} {before rest : List Token} {t : Token}
    (hb : d.body = before ++ t :: rest) (hp : ∀ u ∈ before, u.cuts = false)
    (hw : staysInside 0 before = true) (h0 : after 0 before = 0) (ht : t.kind = .closes)
    (ds : List Written) :
    members ((d :: ds).flatMap Written.tokens) =
      [(d.doc.elim [] fun l => [⟨.doc, l, true, ()⟩]) ++
        ⟨.begins, d.line, true, ()⟩ :: before] := by
  have h := cutMembers_plain false (t :: (rest ++ ds.flatMap Written.tokens)) before 0 .begins hp hw
  have hc : ∀ prev, cutMembers 0 false prev (t :: (rest ++ ds.flatMap Written.tokens)) =
      ([], []) := by
    intro prev; simp [cutMembers, cutsBlock, Token.cuts, ht]
  simp only [h0, hc, List.append_nil] at h
  cases hdoc : d.doc <;>
    simp [members, Written.tokens, hdoc, hb, cutMembers, cutsBlock, Token.cuts, Token.depth, h]

/-- `fn area(self) -> i64 { …`, with its `}`, without it and with two, and
`fn name(self) -> str { … }` after it. -/
example :
    let nl (l : Nat) : Token := ⟨.sep, l, false, ()⟩
    let close (l : Nat) : Token := ⟨.closes, l, false, ()⟩
    let name : Written := ⟨none, 7, [⟨.opens, 7, false, ()⟩, close 7, nl 7]⟩
    let whole : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, nl 5, close 6, nl 6]⟩
    let broken : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, nl 5]⟩
    let excess : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, close 5, close 6, nl 6]⟩
    -- `fn area(self -> i64 { }`, after which no newline is a separator.
    let paren : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, ⟨.opens, 4, false, ()⟩, close 4]⟩
    let bare : Written := ⟨none, 5, [⟨.opens, 5, false, ()⟩, close 6]⟩
    (members ([whole, name].flatMap Written.tokens)).length = 2 ∧
      (members ([broken, name].flatMap Written.tokens)).length = 2 ∧
      (members ([paren, bare, name].flatMap Written.tokens)).length = 3 ∧
      (members ([excess, name].flatMap Written.tokens)).length = 1 := by
  decide

end Stilt.Recovery
