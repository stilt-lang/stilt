import Stilt.Recovery.OneForEach

/-!
# A bracket left out in a member hides the members after it

The block of a trait or an impl that breaks is cut into its members as a file is into its parts,
without resuming (errors.broken-blocks). `members_read` proves that a block whose members close
their brackets gives each of them. `members_hidden` proves that one member that leaves a bracket
open takes every member after it into its own part, so the block declares none of them.

So a `}` left out in a method is one mistake with more than one diagnostic, against
errors.root-causes: this program has E0100 at `fn name`, and E0314 at `s.name()`, since
`Square` has no method `name`.

```stilt
type Square = { side: i64 }

impl Square {
  fn area(self) -> i64 {
    self.side * self.side

  fn name(self) -> str { "square" }
}

fn main() / io { print(Square { side: 2 }.name()) }
```

Outside a block, `one_for_each` proves that the same mistake costs one diagnostic: reading resumes at
the next declaration in the first column. The column is a mark on a token in the model, so the same
theorem holds of a block whose reading resumes at the column of its members.
-/

namespace Stilt.Recovery

/-- A declaration that closes its brackets leaves as many open as it finds. -/
theorem after_of_scan : ∀ {ts : List Token} {n l : Nat}, scan n l ts = none →
    ∀ k, after (k + n) ts = k
  | [], n, l, h, k => by
    simp only [scan] at h
    split at h
    · subst_vars; rfl
    · cases h
  | t :: ts, n, l, h, k => by
    simp only [scan] at h
    split at h
    · cases h
    · rename_i ht
      have hd : t.depth (k + n) = k + t.depth n := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at ht
        unfold Token.depth
        cases hk : t.kind <;> simp only
        · omega
        · have := ht.2 hk; omega
      rw [after, List.foldl_cons, hd]
      exact after_of_scan h k

theorem Written.after_closed {d : Written} (h : d.closed = true) (k : Nat) : after k d.body = k :=
  after_of_scan (n := 0) (by simpa [Written.closed] using h) k

/-- Inside an open bracket, no member begins a part. -/
theorem cut_open {last : Nat} {k : Nat} (hk : k ≠ 0) : ∀ {ds : List Written} (s : Bool),
    Good last ds → (∀ d ∈ ds, d.closed = true) →
      cut k s (ds.flatMap Written.tokens) = (ds.flatMap Written.tokens, [])
  | [], _, _, _ => rfl
  | d :: ds, s, hg, hc => by
    have ih := fun s => cut_open hk (ds := ds) s hg.2 fun e he => hc e (List.mem_cons_of_mem _ he)
    have hb := fun s => cut_plain (ds.flatMap Written.tokens) d.body k s hg.1.plain
    simp only [d.after_closed (hc d List.mem_cons_self), ih] at hb
    cases hdoc : d.doc <;>
      simp [Written.tokens, hdoc, cut, Token.depth, hk, hb]

/-- **A member that leaves a bracket open hides every member after it** (errors.broken-blocks): the
block's members from it on are one part, which declares the first alone. -/
theorem members_hidden {last : Nat} {d : Written} {ds : List Written} (h : Good last (d :: ds))
    (ho : after 0 d.body ≠ 0) (hc : ∀ e ∈ ds, e.closed = true) :
    parts ((d :: ds).flatMap Written.tokens) = [(d :: ds).flatMap Written.tokens] := by
  rw [List.flatMap_cons, parts_written h.1, cut_open ho true h.2 hc]

/-- **A block whose members close their brackets gives each of them** (errors.broken-blocks).

Missing from errors.broken-blocks: which words begin a member, which the tokens say, what a member
that breaks declares, and a trait or an impl that breaks before its block. -/
theorem members_read {last : Nat} : ∀ {ds : List Written}, Good last ds → ds ≠ [] →
    (∀ d ∈ ds, d.closed = true) → parts (ds.flatMap Written.tokens) = ds.map Written.tokens
  | d :: ds, h, _, hc => by
    rw [List.flatMap_cons, parts_written h.1, d.after_closed (hc d List.mem_cons_self),
      cut_next h.2]
    cases ds with
    | nil => simp
    | cons e es =>
      simp only [reduceCtorEq, ite_false, List.append_nil, List.map_cons]
      rw [members_read h.2 (by simp) fun x hx => hc x (List.mem_cons_of_mem _ hx)]
      rfl

/-- `fn area(self) -> i64 { …`, with its `}` or without it, and `fn name(self) -> str { … }` after
it. -/
example :
    let nl (l : Nat) : Token := ⟨.sep, l, false, ()⟩
    let name : Written := ⟨none, 7, [⟨.opens, 7, false, ()⟩, ⟨.closes, 7, false, ()⟩, nl 7]⟩
    let whole : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, nl 5, ⟨.closes, 6, false, ()⟩, nl 6]⟩
    let broken : Written := ⟨none, 4, [⟨.opens, 4, false, ()⟩, nl 5]⟩
    (parts ([whole, name].flatMap Written.tokens)).length = 2 ∧
      (parts ([broken, name].flatMap Written.tokens)).length = 1 := by
  decide

end Stilt.Recovery
