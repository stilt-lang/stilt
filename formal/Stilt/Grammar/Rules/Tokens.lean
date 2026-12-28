import Stilt.Grammar.Rules.Occurs

/-!
# The tokens of a production, and the one after it

`TokenAt u t a k` picks a token of a production, with the symbols before it. `longest` is what the
chapter means by "as far to the right as it can", for every production at once: with the token
after it, a production begins no longer one. So the token after a `try` without a `catch` is no
`catch`, and `not_next` says so of any symbol that a production could still go on with.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-! ## Tokens -/

/-- Among the trees `k`, and in no production in them, is the token `a`, as the terminal `t`, after
the symbols `u` and before the trees `r`. -/
inductive TokenAt (t : Term) (a : Seen) (r : Trees) : List Symbol → Trees → Prop where
  | here : TokenAt t a r [] (.leaf t a r)
  | afterToken {t' : Term} {b : Seen} {u : List Symbol} {k : Trees} :
      TokenAt t a r u k → TokenAt t a r (.term t' :: u) (.leaf t' b k)
  | afterNode {n : Name} {u : List Symbol} {j k : Trees} :
      TokenAt t a r u k → TokenAt t a r (.node n :: u) (.node n j k)

theorem TokenAt.syms {t : Term} {a : Seen} {r : Trees} {u : List Symbol} {k : Trees}
    (h : TokenAt t a r u k) : k.syms = u ++ .term t :: r.syms := by
  induction h with
  | here => rfl
  | afterToken _ ih => simp [Forest.syms, ih]
  | afterNode _ ih => simp [Forest.syms, ih]

/-- Each token of a text is read by a production: `k` is the one that it is directly in, with
whatever follows it. `y` is the token after the text. -/
theorem token_somewhere {f : Trees} {y : Option Seen} : ∀ {pre : List Seen} {a : Seen}
    {post : List Seen}, f.yield = pre ++ a :: post →
    (∃ t r u, TokenAt t a r u f ∧ r.yield.head?.or y = post.head?.or y)
      ∨ ∃ n k x t r u, Holds f y n k x ∧ TokenAt t a r u k
        ∧ r.yield.head?.or x = post.head?.or y := by
  induction f generalizing y with
  | nil => intro pre a post h; simp [Forest.yield] at h
  | leaf t b r ih =>
    intro pre a post h
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact .inl ⟨t, r, [], .here, rfl⟩
    | cons c pre =>
      have h : r.yield = pre ++ a :: post := (List.cons.inj h).2
      rcases ih (y := y) h with ⟨t', r', u, ht, hr⟩ | ⟨n, k, x, t', r', u, hk, ht, hr⟩
      · exact .inl ⟨t', r', _, .afterToken ht, hr⟩
      · exact .inr ⟨n, k, x, t', r', u, .afterToken hk, ht, hr⟩
  | node n k r ihk ihr =>
    intro pre a post h
    have h : k.yield ++ r.yield = pre ++ a :: post := h
    rcases List.append_eq_append_iff.1 h with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
    · rcases ihr (y := y) hz' with ⟨t', r', u, ht, hr⟩ | ⟨m, j, x, t', r', u, hk, ht, hr⟩
      · exact .inl ⟨t', r', _, .afterNode ht, hr⟩
      · exact .inr ⟨m, j, x, t', r', u, .afterNode hk, ht, hr⟩
    · cases z with
      | nil =>
        rcases ihr (y := y) (pre := []) (by simpa using hz'.symm) with
          ⟨t', r', u, ht, hr⟩ | ⟨m, j, x, t', r', u, hk, ht, hr⟩
        · exact .inl ⟨t', r', _, .afterNode ht, hr⟩
        · exact .inr ⟨m, j, x, t', r', u, .afterNode hk, ht, hr⟩
      | cons b z =>
        obtain ⟨rfl, hpost⟩ : a = b ∧ post = z ++ r.yield := List.cons.inj hz'
        have hp : z.head?.or (r.yield.head?.or y) = post.head?.or y := by
          rw [hpost, List.head?_append, Option.or_assoc]
        rcases ihk (y := r.yield.head?.or y) hz with
          ⟨t', r', u, ht, hr⟩ | ⟨m, j, x, t', r', u, hk, ht, hr⟩
        · exact .inr ⟨n, k, _, t', r', u, .here, ht, hr.trans hp⟩
        · exact .inr ⟨m, j, x, t', r', u, .inside hk, ht, hr.trans hp⟩

/-- Each token of a text is read by a production that occurs in it, as a terminal of it, and `x` or
the trees after it in the production begin with the token after it. -/
theorem read_by {m : Name} {f : Trees} {pre post : List Seen} {a : Seen}
    (h : parseAs m (pre ++ a :: post) = .tree f) :
    ∃ n k x t r u, Occurs n k x ∧ TokenAt t a r u k ∧ r.yield.head?.or x = post.head? := by
  have hy := (parseAs_eq_tree.1 h).1.2.2
  rcases token_somewhere (y := none) hy with ⟨t, r, u, ht, hr⟩ | ⟨n, k, x, t, r, u, hk, ht, hr⟩
  · exact ⟨m, f, none, t, r, u, ⟨m, _, f, h, .inr ⟨rfl, rfl, rfl⟩⟩, ht, by simpa using hr⟩
  · exact ⟨n, k, x, t, r, u, ⟨m, _, f, h, .inl hk⟩, ht, by simpa using hr⟩

/-- The point of a production after some of its symbols. -/
def pointAt (n : Name) (u : List Symbol) : Point Term Name :=
  Grammar.pointAfter [production n] u

theorem canon_at {p : Point Term Name} {k r : Trees} {rest : List Seen}
    (h : grammar.Canon Seen.index p k rest) {t : Term} {a : Seen} {u : List Symbol}
    (ht : TokenAt t a r u k) : grammar.Takes (Grammar.pointAfter p u) (.term t) a.index
      ∧ ∃ q, grammar.Canon Seen.index q r rest := by
  induction ht generalizing p with
  | here => cases h with | leaf h hr => exact ⟨h, _, hr⟩
  | afterToken _ ih => cases h with | leaf _ hr => exact ih hr
  | afterNode _ ih => cases h with | node _ _ hr => exact ih hr

/-- A token of a production is of a class of its terminal, and no special terminal that could stand
there has the class, unless it is that one. -/
theorem Occurs.takes {n : Name} {k r : Trees} {x : Option Seen} (h : Occurs n k x) {t : Term}
    {a : Seen} {u : List Symbol} (ht : TokenAt t a r u k) :
    a.class_ ∈ t.classes ∧ (t.special ∨ ∀ t', .term t' ∈ (pointAt n u).heads → t'.special →
      a.class_ ∉ t'.classes) := by
  obtain ⟨rest, hc, _⟩ := h.canon
  obtain ⟨⟨_, hb, hs⟩, _⟩ := canon_at hc ht
  refine ⟨mem_classes.1 hb, hs.imp id fun hs t' ht' hsp hm => ?_⟩
  have := hs (.term t') ht' hsp
  rw [show (grammar.begins (.term t')).testBit a.index = true from mem_classes.2 hm] at this
  cases this

/-- Whether, in a production, something always follows the terminal `t`, and begins with no token
of the classes `cs`. -/
def neverNext (t : Term) (cs : List Class) (n : Name) : Bool :=
  nextIs (· = .term t) (fun
    | some s => cs.all fun c => !(grammar.begins s).testBit c.index
    | none => false) n

/-- So the token after it is of none of those classes. -/
theorem next_token {t : Term} {cs : List Class} {n : Name} (hn : neverNext t cs n) {k r : Trees}
    {x : Option Seen} (h : Occurs n k x) {a b : Seen} {u : List Symbol} (ht : TokenAt t a r u k)
    (hb : r.yield.head?.or x = some b) : b.class_ ∉ cs := by
  intro hm
  have hf := followed hn h _ _ _ ht.syms (by simp)
  obtain ⟨rest, hc, _⟩ := h.canon
  obtain ⟨_, q, hr⟩ := canon_at hc ht
  have key : ∀ s, r.syms.head? = some s → (grammar.begins s).testBit b.index = true := by
    intro s hs
    cases hr with
    | nil => cases hs
    | leaf h _ =>
      cases hs
      cases hb
      exact h.2.1
    | node h hk _ =>
      cases hs
      obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil sound.nonempty)
      rw [show (Forest.node _ _ _ : Trees).yield = _ ++ _ from rfl, hv] at hb
      cases hb
      exact (h _ (by rw [hv]; rfl)).2.1
  cases hs : r.syms.head? with
  | none => rw [hs] at hf; cases hf
  | some s =>
    rw [hs] at hf
    have := List.all_eq_true.1 hf _ hm
    rw [show (grammar.begins s).testBit b.class_.index = true from key s hs] at this
    cases this

/-! ## The token after a production -/

/-- The parser, given a production and the tokens after it, reads the production and stops. -/
theorem stops {n : Name} {k : Trees} {a : Seen} {r : List Seen}
    (h : grammar.Canon Seen.index [production n] k (a :: r)) :
    parseAs n (k.yield ++ a :: r) = .error (a :: r) := by
  have hd : grammar.run Seen.index ((k.yield ++ a :: r).length * (tables.bound + 1)
      + tables.bound + 1 + Grammar.Forest.depth k) [grammar.rhs n] (k.yield ++ a :: r)
      = .done k (a :: r) := Grammar.run_complete sound h .start (by omega)
  rw [Grammar.run_mono (Grammar.run_enough sound n _)] at hd
  unfold parseAs Grammar.parse
  rw [hd]

/-- A production extends as far to the right as it can: no text that begins with its tokens and the
one after them is that production, whatever comes next. -/
theorem longest {n : Name} {k : Trees} {a : Seen} (h : Occurs n k (some a)) (r : List Seen)
    (f : Trees) : ¬ (IsTree n (k.yield ++ a :: r) f ∧ Settled n f) := by
  obtain ⟨rest, hc, hr⟩ := h.canon
  cases rest with
  | nil => cases hr
  | cons b rest =>
    cases hr
    exact parseAs_error (stops hc) r f

theorem foldl_seen (p : Symbol → Bool) (w : List Symbol) (b : Bool) :
    w.foldl (fun b s => b || p s) b = (b || w.any p) := by
  induction w generalizing b with
  | nil => simp
  | cons s w ih => rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]

def lastWatch (c p : Symbol → Bool) (s : Symbol) : Watch (Bool × Bool) where
  start := (false, false)
  step b x := (b.1 || c x, b.2 || p x)
  fine r b := !r.nullable || !b.1 || b.2 || r.heads.contains s

/-- When a production occurs with a `c` and without a `p`, and could then still go on with `s`, the
token after it doesn't begin `s`. -/
theorem not_next {c p : Symbol → Bool} {s : Symbol} {n : Name} (h : (lastWatch c p s).check n)
    {k : Trees} {a : Seen} (hk : Occurs n k (some a)) (hc : ∃ x ∈ k.syms, c x)
    (hp : ∀ x ∈ k.syms, p x = false) : (grammar.begins s).testBit a.index = false := by
  obtain ⟨r, hf, hn, he⟩ := Watch.finish h hk
  have : ∀ (w : List Symbol) (b : Bool × Bool), w.foldl (lastWatch c p s).step b
      = (b.1 || w.any c, b.2 || w.any p) := by
    intro w
    induction w with
    | nil => simp
    | cons s w ih => intro b; rw [List.foldl_cons, ih]; simp [lastWatch, Bool.or_assoc]
  have hc' : k.syms.any c = true := List.any_eq_true.2 hc
  have hp' : k.syms.any p = false := by simpa using hp
  rw [this] at hf
  simp only [lastWatch, hn, hc', hp', Bool.not_true, Bool.false_or, Bool.or_self,
    List.contains_iff_mem] at hf
  exact he a rfl s (by simpa using hf)

/-- `not_next`, of a token. -/
theorem not_next_token {c p : Symbol → Bool} {t : Term} {n : Name}
    (h : (lastWatch c p (.term t)).check n) {k : Trees} {a : Seen} (hk : Occurs n k (some a))
    (hc : ∃ x ∈ k.syms, c x) (hp : ∀ x ∈ k.syms, p x = false) : a.class_ ∉ t.classes := fun hm => by
  have := not_next h hk hc hp
  rw [show (grammar.begins (.term t)).testBit a.index = true from mem_classes.2 hm] at this
  cases this

/-- A production whose last part begins with `t`, and that can be read without it, isn't when a `t`
is the token after it. -/
theorem without_token {t : Term} (l : List Symbol) {n : Name}
    (h : ((lastWatch (fun _ => true) (· ∈ l) (.term t)).check n && !(production n).nullable) = true)
    {k : Trees} {a : Seen} (hk : Occurs n k (some a)) (hl : ∀ s ∈ l, s ∉ k.syms) :
    a.class_ ∉ t.classes := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine not_next_token h.1 hk ?_ (by simpa using fun s hs hm => hl s hm hs)
  cases hs : k.syms with
  | nil => rw [Rx.nullable_iff.2 (hs ▸ hk.gen)] at h; cases h.2
  | cons s w => exact ⟨s, List.mem_cons_self, rfl⟩

end Stilt.Grammar
