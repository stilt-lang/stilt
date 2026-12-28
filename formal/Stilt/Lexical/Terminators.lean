import Stilt.Lexical.Levels

/-!
# Where a newline ends a statement

`Terminates` is the rule of lexical.terminator-insertion, read at one token of a file
with all that stands before and after it. `insert` applies it in one pass, which
keeps the levels open and whether the line begins with `@`. `insert_iff` shows that
the pass puts a terminator exactly where the rule does.
-/

namespace Stilt.Lexical

/-- The tokens that can end an expression (lexical.terminator-insertion). -/
def Tok.endsExpression : Tok → Bool
  | .lower _ | .upper _ | .int _ | .float _ | .str _ | .strTail _ => true
  | .keyword k =>
    k ∈ [.true, .false, .self, .Self, .return, .break, .continue, .unsafe]
  | .punct p => p ∈ [.rparen, .rbracket, .rbrace, .question, .gt, .shr]
  | .wildcard | .strHead _ | .strMid _ | .format _ => false

/-- A limit of a `without` clause: a contextual keyword, or the reserved word `unsafe`. -/
def Tok.isLimit : Tok → Bool
  | .keyword k => k = .unsafe
  | .lower w => (Contextual.ofText? w).any Contextual.isLimit
  | _ => false

/-- Whether a line that begins with `n`, which `w` follows, continues the line before it: it begins
with `.`, `else`, `catch` or `|`, or with `without` and, on the same line, a limit
(lexical.continuation-lines). -/
def continues (n : Placed) (w : List Placed) : Bool :=
  n.tok ∈ [.punct .dot, .keyword .else, .keyword .catch, .punct .pipe]
    || (n.tok = .lower Contextual.without.text
      && w.head?.any fun m => m.line = n.line && m.tok.isLimit)

/-- The first token of the line that `ts` ends on is `a`: those before it are on earlier lines. -/
def BeginsLine (ts : List Placed) (a : Placed) : Prop :=
  ∃ x y, ts = x ++ a :: y ∧ (∀ b ∈ x, b.line < a.line)
    ∧ ∀ l, ts.getLast? = some l → l.line = a.line

/-- A newline after the token `t`, which `u` comes before and `v` after, becomes a terminator
(lexical.terminator-insertion, lexical.inside-brackets). -/
structure Terminates (u : List Placed) (t : Placed) (v : List Placed) : Prop where
  /-- The line ends with a token that can end an expression. -/
  ends : t.tok.endsExpression
  /-- The next line that holds a token doesn't continue it. -/
  next : ∃ n w, v = n :: w ∧ t.line < n.line ∧ continues n w = false
  /-- The line doesn't begin with `@`. -/
  unmarked : ∀ a, BeginsLine (u ++ [t]) a → a.tok ≠ .punct .atSign
  /-- The innermost open bracket is neither `(` nor `[`. -/
  outside : ¬ Innermost (marks (u ++ [t])) .paren ∧ ¬ Innermost (marks (u ++ [t])) .square

/-- The terminator after a token: just after it, on its line (lexical.terminator-positions). It is
the same token as a written `;` (lexical.separators). -/
def terminator (t : Placed) : Placed := ⟨.punct .semi, t.stop, 0, t.line⟩

/-- `Inserted u ts out`: with the tokens `u` before them, the tokens `ts` get the terminators of
`out`. -/
inductive Inserted : (u ts out : List Placed) → Prop where
  | done {u : List Placed} : Inserted u [] []
  | terminated {u v out : List Placed} {t : Placed} : Terminates u t v →
      Inserted (u ++ [t]) v out → Inserted u (t :: v) (t :: terminator t :: out)
  | goesOn {u v out : List Placed} {t : Placed} : ¬ Terminates u t v →
      Inserted (u ++ [t]) v out → Inserted u (t :: v) (t :: out)

/-! ## One pass -/

/-- Whether a newline after `t` becomes a terminator, given the levels open after `t` and whether
its line begins with `@`. -/
def endsHere (bs : List Bracket) (marked : Bool) (t : Placed) : List Placed → Bool
  | [] => false
  | n :: w => decide (t.line < n.line) && t.tok.endsExpression && !continues n w && !marked
      && decide (bs.head? ≠ some .paren) && decide (bs.head? ≠ some .square)

/-- Whether the line of the token after `t` begins with `@`. -/
def nextMarked (marked : Bool) (t : Placed) : List Placed → Bool
  | [] => marked
  | n :: _ => if t.line < n.line then n.tok = .punct .atSign else marked

def insertFrom : List Bracket → Bool → List Placed → List Placed
  | _, _, [] => []
  | bs, marked, t :: ts =>
    let bs := t.tok.marks.foldl step bs
    let rest := insertFrom bs (nextMarked marked t ts) ts
    if endsHere bs marked t ts then t :: terminator t :: rest else t :: rest

/-- The tokens of a file with the terminators that its newlines become. -/
def insert (ts : List Placed) : List Placed :=
  insertFrom [] (ts.head?.any (·.tok = .punct .atSign)) ts

/-! ## The pass follows the rule -/

theorem BeginsLine.unique {ts : List Placed} {a b : Placed} (ha : BeginsLine ts a)
    (hb : BeginsLine ts b) : a = b := by
  obtain ⟨x, y, hx, hbefore, hline⟩ := ha
  obtain ⟨x', y', hx', hbefore', hline'⟩ := hb
  have hne : ts ≠ [] := by rw [hx]; simp
  obtain ⟨l, hl⟩ : ∃ l, ts.getLast? = some l := by
    cases h : ts.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some l => exact ⟨l, rfl⟩
  have hab : a.line = b.line := (hline _ hl).symm.trans (hline' _ hl)
  rw [hx] at hx'
  rcases List.append_eq_append_iff.1 hx' with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · cases z with
    | nil => simp only [List.nil_append, List.cons.injEq] at hz'; exact hz'.1
    | cons c z =>
      simp only [List.cons_append, List.cons.injEq] at hz'
      have := hbefore' a (by rw [hz, hz'.1]; simp)
      omega
  · cases z with
    | nil => simp only [List.nil_append, List.cons.injEq] at hz'; exact hz'.1.symm
    | cons c z =>
      simp only [List.cons_append, List.cons.injEq] at hz'
      have := hbefore b (by rw [hz, hz'.1]; simp)
      omega

/-- What the pass knows after `u` and before `t`: whether the line of `t` begins with `@`. -/
def Marked (u : List Placed) (t : Placed) (marked : Bool) : Prop :=
  ∃ a, BeginsLine (u ++ [t]) a ∧ (marked = true ↔ a.tok = .punct .atSign)

theorem Marked.next {u : List Placed} {t n : Placed} {w : List Placed} {marked : Bool}
    (h : Marked u t marked) (hu : ∀ b ∈ u, b.line ≤ t.line) (hn : t.line ≤ n.line) :
    Marked (u ++ [t]) n (nextMarked marked t (n :: w)) := by
  simp only [nextMarked]
  by_cases hl : t.line < n.line
  · rw [ite_eq_left hl]
    refine ⟨n, ⟨u ++ [t], [], rfl, ?_, by simp⟩, by simp⟩
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · have := hu b hb
      omega
    · exact hl
  · rw [ite_eq_right hl]
    obtain ⟨a, ⟨x, y, hx, hbefore, hline⟩, ha⟩ := h
    refine ⟨a, ⟨x, y ++ [n], by rw [hx]; simp, hbefore, ?_⟩, ha⟩
    intro l hl'
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hl'
    have := hline t (by simp)
    subst hl'
    omega

theorem endsHere_iff {u v : List Placed} {t : Placed} {marked : Bool} (h : Marked u t marked) :
    endsHere (levels (marks (u ++ [t]))) marked t v ↔ Terminates u t v := by
  obtain ⟨a, ha, hm⟩ := h
  have hmark : marked = false ↔ ∀ a, BeginsLine (u ++ [t]) a → a.tok ≠ .punct .atSign := by
    constructor
    · intro hf b hb
      rw [hb.unique ha]
      intro he
      rw [hm.2 he] at hf
      cases hf
    · intro hf
      cases hmk : marked with
      | false => rfl
      | true => exact absurd (hm.1 hmk) (hf a ha)
  cases v with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_, ⟨n, w, h, _⟩, _, _⟩; cases h
  | cons n w =>
    simp only [endsHere, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
      exact ⟨h₂, ⟨n, w, rfl, h₁, h₃⟩, hmark.1 h₄,
        fun hi => h₅ (innermost_iff.1 hi), fun hi => h₆ (innermost_iff.1 hi)⟩
    · rintro ⟨h₂, ⟨n', w', h, h₁, h₃⟩, h₄, h₅, h₆⟩
      cases h
      exact ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, hmark.2 h₄⟩, fun hi => h₅ (innermost_iff.2 hi)⟩,
        fun hi => h₆ (innermost_iff.2 hi)⟩

/-- Tokens in the order of a text: no later one is on an earlier line. -/
def Ordered (ts : List Placed) : Prop := ts.Pairwise fun a b => a.line ≤ b.line

theorem insertFrom_inserted {u ts : List Placed} {marked : Bool} (ho : Ordered (u ++ ts))
    (hm : ∀ t v, ts = t :: v → Marked u t marked) :
    Inserted u ts (insertFrom (levels (marks u)) marked ts) := by
  induction ts generalizing u marked with
  | nil => exact .done
  | cons t v ih =>
    have hmt := hm t v rfl
    have hlev : t.tok.marks.foldl step (levels (marks u)) = levels (marks (u ++ [t])) := by
      rw [marks_append, levels_append]
      simp [marks]
    have ho' : Ordered ((u ++ [t]) ++ v) := by simpa using ho
    have hpair := List.pairwise_append.1 ho
    have hrest := ih (u := u ++ [t]) (marked := nextMarked marked t v) ho' (by
      rintro n w rfl
      refine hmt.next (fun b hb => hpair.2.2 b hb t (by simp)) ?_
      exact (List.pairwise_cons.1 hpair.2.1).1 n (by simp))
    simp only [insertFrom, hlev]
    split
    · exact .terminated ((endsHere_iff hmt).1 ‹_›) hrest
    · exact .goesOn (fun h => ‹¬ _› ((endsHere_iff hmt).2 h)) hrest

theorem Inserted.unique {u ts out out' : List Placed} (h : Inserted u ts out)
    (h' : Inserted u ts out') : out = out' := by
  induction h generalizing out' with
  | done => cases h'; rfl
  | terminated ht _ ih =>
    cases h' with
    | terminated _ h' => rw [ih h']
    | goesOn hn _ => exact absurd ht hn
  | goesOn hn _ ih =>
    cases h' with
    | terminated ht _ => exact absurd ht hn
    | goesOn _ h' => rw [ih h']

/-- One pass over the tokens of a file puts a terminator after a token exactly when the rule
does. -/
theorem insert_iff {ts out : List Placed} (ho : Ordered ts) :
    insert ts = out ↔ Inserted [] ts out := by
  have h : Inserted [] ts (insert ts) := by
    refine insertFrom_inserted (u := []) (by simpa using ho) ?_
    rintro t v rfl
    exact ⟨t, ⟨[], [], rfl, by simp, by simp⟩, by simp⟩
  exact ⟨fun e => e ▸ h, h.unique⟩

theorem place_isOrdered (o l : Nat) (ps : List Piece) : Ordered (place o l ps) :=
  (place_ordered o l ps).2.imp fun h => h.2

/-! ## What follows from the rule -/

/-- The binary operators (expressions.precedence), apart from `else`. -/
def binaryOperators : List Punct :=
  [.star, .slash, .percent, .starWrap, .plus, .minus, .plusWrap, .minusWrap, .shl, .shr, .amp,
    .caret, .pipe, .eqEq, .bangEq, .lt, .le, .gt, .ge, .ampAmp, .pipePipe]

/-- A line that ends with a binary operator goes on, unless the operator is `>` or `>>`, which can
close a generic type. So `a >` ends its line, and `a >=` goes on (lexical.continuing-expression). -/
theorem Terminates.not_binary {u v : List Placed} {t : Placed} (h : Terminates u t v) {p : Punct}
    (ht : t.tok = .punct p) (hp : p ∈ binaryOperators) : p = .gt ∨ p = .shr := by
  have := h.ends
  rw [ht] at this
  revert this
  revert hp
  cases p <;> decide

/-- A line that begins with `..`, `..=`, `||`, `?`, `-`, `(` or `[` continues nothing
(lexical.continuation-lines). -/
theorem not_continues {n : Placed} {w : List Placed} {p : Punct} (hn : n.tok = .punct p)
    (hp : p ∈ [.dotDot, .dotDotEq, .pipePipe, .question, .minus, .lparen, .lbracket]) :
    continues n w = false := by
  revert hp
  cases p <;> simp [continues, hn]

/-- The terminators put after a token are on its line, and only tokens get them: without the
terminators, the tokens are those of the file (lexical.terminator-positions). -/
theorem Inserted.sublist {u ts out : List Placed} (h : Inserted u ts out) : ts.Sublist out := by
  induction h with
  | done => exact .slnil
  | terminated _ _ ih => exact .cons_cons _ (.cons _ ih)
  | goesOn _ _ ih => exact .cons_cons _ ih

end Stilt.Lexical
