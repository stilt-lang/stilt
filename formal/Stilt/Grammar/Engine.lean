import Stilt.Grammar.Rx

/-!
# The parser

One parser for every grammar of this form. It reads a production one symbol at a
time, and the class of the next token says which symbol to take: at each point the
symbols that can come next begin with different classes, but for the few that
`special` settles. It goes on as long as it can, so it ends a production only at a
token that nothing at that point can begin with.

The trees that it builds are exactly those that `Canon` describes (`run_eq_done`).
-/

namespace Stilt.Grammar

/-- A grammar, with what the parser needs to know of its symbols. A set of token classes is a
number, whose bit `c` says whether it holds the class `c`. -/
structure Grammar (T N : Type) where
  /-- The production of a name. -/
  rhs : N → Rx T N
  /-- The classes that a terminal stands for. -/
  mask : T → Nat
  /-- A terminal that is taken before any other symbol that begins with its classes: a keyword of
  the context, for one. -/
  special : T → Bool
  /-- The classes of the first tokens of what a name generates. -/
  first : N → Nat

/-- A row of trees: tokens, each under its terminal, and productions, each with the row of its own
trees. -/
inductive Forest (T N A : Type) where
  | nil
  | leaf (t : T) (a : A) (rest : Forest T N A)
  | node (n : N) (kids rest : Forest T N A)
  deriving DecidableEq, Repr

namespace Forest

variable {T N A : Type}

/-- The tokens of a row of trees. -/
def yield : Forest T N A → List A
  | nil => []
  | leaf _ a r => a :: r.yield
  | node _ k r => k.yield ++ r.yield

/-- The symbols at the top of a row of trees. -/
def syms : Forest T N A → List (Sym T N)
  | nil => []
  | leaf t _ r => .term t :: r.syms
  | node n _ r => .node n :: r.syms

end Forest

/-- What the parser finds. -/
inductive Result (T N A : Type) where
  /-- A row of trees, and the tokens after it. -/
  | done (f : Forest T N A) (rest : List A)
  /-- No tree: the first token that can't go on, with those after it. -/
  | stuck (rest : List A)
  /-- The bound on the depth of the recursion was too small. -/
  | shallow

section

variable {T N A : Type} [DecidableEq T] [DecidableEq N]
variable (g : Grammar T N) (cls : A → Nat)

namespace Grammar

/-- The classes of the first tokens of a symbol. -/
def begins : Sym T N → Nat
  | .term t => g.mask t
  | .node n => g.first n

def isSpecial : Sym T N → Bool
  | .term t => g.special t
  | .node _ => false

/-- At the point `p`, a token of class `c` begins the symbol `s`, and no special one that `s`
isn't. -/
def Takes (p : Point T N) (s : Sym T N) (c : Nat) : Prop :=
  s ∈ p.heads ∧ (g.begins s).testBit c ∧
    (g.isSpecial s ∨ ∀ s' ∈ p.heads, g.isSpecial s' → (g.begins s').testBit c = false)

/-- At the point `p`, a token of class `c` begins nothing. -/
def Ends (p : Point T N) (c : Nat) : Prop := ∀ s ∈ p.heads, (g.begins s).testBit c = false

/-- The symbol that a token of class `c` begins at the point `p`. -/
def choose (p : Point T N) (c : Nat) : Option (Sym T N) :=
  match p.heads.find? fun s => g.isSpecial s && (g.begins s).testBit c with
  | some s => some s
  | none => p.heads.find? fun s => (g.begins s).testBit c

/-- Reads trees from a point to the end of its production. -/
def run : (fuel : Nat) → Point T N → List A → Result T N A
  | 0, _, _ => .shallow
  | fuel + 1, p, ts =>
    let stop : Result T N A := if p.nullable then .done .nil ts else .stuck ts
    match ts with
    | [] => stop
    | a :: ts =>
      match g.choose p (cls a) with
      | none => stop
      | some (.term t) =>
        match run fuel (p.next (.term t)) ts with
        | .done f rest => .done (.leaf t a f) rest
        | r => r
      | some (.node n) =>
        match run fuel [g.rhs n] (a :: ts) with
        | .done kids ts =>
          match run fuel (p.next (.node n)) ts with
          | .done f rest => .done (.node n kids f) rest
          | r => r
        | r => r

/-! ## The trees that the parser builds -/

/-- `Canon p f rest`: the trees `f` finish a production from the point `p`, before the tokens
`rest`. Each takes the symbol that its first token begins, and the production ends where the next
token begins nothing. -/
inductive Canon : Point T N → Forest T N A → List A → Prop where
  | nil {p : Point T N} {rest : List A} : p.nullable →
      (∀ a, rest.head? = some a → g.Ends p (cls a)) → Canon p .nil rest
  | leaf {p : Point T N} {t : T} {a : A} {f : Forest T N A} {rest : List A} :
      g.Takes p (.term t) (cls a) → Canon (p.next (.term t)) f rest → Canon p (.leaf t a f) rest
  | node {p : Point T N} {n : N} {kids f : Forest T N A} {rest : List A} :
      (∀ a, kids.yield.head? = some a → g.Takes p (.node n) (cls a)) →
      Canon [g.rhs n] kids (f.yield ++ rest) → Canon (p.next (.node n)) f rest →
      Canon p (.node n kids f) rest

/-- The points inside the production of a name. -/
inductive Reach (n : N) : Point T N → Prop where
  | start : Reach n [g.rhs n]
  | step {p : Point T N} {s : Sym T N} : Reach n p → s ∈ p.heads → Reach n (p.next s)

/-- What the parser needs of a grammar. `rank` and `bound` say that no name begins with itself. -/
structure Sound (rank : N → Nat) (bound : Nat) : Prop where
  /-- No production generates the empty word. -/
  nonempty : ∀ n, (g.rhs n).nullable = false
  /-- `first` holds the class of each first token. -/
  first : ∀ n, ∀ s ∈ (g.rhs n).heads, ∀ c, (g.begins s).testBit c → (g.first n).testBit c
  /-- Two symbols that can come next at a point begin with different classes, but for a special
  one and one that isn't. -/
  apart : ∀ n p, g.Reach n p → ∀ s ∈ p.heads, ∀ s' ∈ p.heads, s ≠ s' →
    g.isSpecial s = g.isSpecial s' → ∀ c, (g.begins s).testBit c → (g.begins s').testBit c = false
  /-- A name that begins another's production has a smaller rank. -/
  lower : ∀ n m, .node m ∈ (g.rhs n).heads → rank m < rank n
  bounded : ∀ n, rank n < bound

variable {g cls}

theorem choose_takes {p : Point T N} {c : Nat} {s : Sym T N} (h : g.choose p c = some s) :
    g.Takes p s c := by
  unfold choose at h
  split at h
  · rename_i s' hs
    cases h
    have := List.find?_some hs
    simp only [Bool.and_eq_true] at this
    exact ⟨List.mem_of_find?_eq_some hs, this.2, .inl this.1⟩
  · rename_i hn
    have hb := List.find?_some h
    refine ⟨List.mem_of_find?_eq_some h, hb, .inr fun s' hs' hsp => ?_⟩
    have := List.find?_eq_none.1 hn s' hs'
    simpa [hsp] using this

theorem choose_eq_none {p : Point T N} {c : Nat} : g.choose p c = none ↔ g.Ends p c := by
  unfold choose
  constructor
  · intro h
    split at h
    · cases h
    · intro s hs
      simpa using List.find?_eq_none.1 h s hs
  · intro h
    split
    · rename_i s hs
      have h₁ := List.find?_some hs
      have h₂ := h s (List.mem_of_find?_eq_some hs)
      simp [h₂] at h₁
    · rw [List.find?_eq_none]
      intro s hs
      simp [h s hs]

/-- Where classes are apart, one symbol at most takes a token. -/
theorem Takes.unique {p : Point T N} {c : Nat} {s s' : Sym T N}
    (ha : ∀ s ∈ p.heads, ∀ s' ∈ p.heads, s ≠ s' → g.isSpecial s = g.isSpecial s' →
      ∀ c, (g.begins s).testBit c → (g.begins s').testBit c = false)
    (h : g.Takes p s c) (h' : g.Takes p s' c) : s = s' := by
  obtain ⟨hm, hb, hs⟩ := h
  obtain ⟨hm', hb', hs'⟩ := h'
  by_cases he : s = s'
  · exact he
  · exfalso
    by_cases hsp : g.isSpecial s = g.isSpecial s'
    · rw [ha s hm s' hm' he hsp c hb] at hb'
      cases hb'
    · cases h₁ : g.isSpecial s with
      | true =>
        rcases hs' with hs' | hs'
        · exact hsp (by rw [h₁, hs'])
        · rw [hs' s hm h₁] at hb
          cases hb
      | false =>
        rcases hs with hs | hs
        · rw [h₁] at hs
          cases hs
        · rw [hs s' hm' (by cases h₂ : g.isSpecial s' <;> simp_all)] at hb'
          cases hb'

theorem choose_eq {p : Point T N} {c : Nat} {s : Sym T N}
    (ha : ∀ s ∈ p.heads, ∀ s' ∈ p.heads, s ≠ s' → g.isSpecial s = g.isSpecial s' →
      ∀ c, (g.begins s).testBit c → (g.begins s').testBit c = false)
    (h : g.Takes p s c) : g.choose p c = some s := by
  cases hc : g.choose p c with
  | none =>
    have := choose_eq_none.1 hc s h.1
    rw [h.2.1] at this
    cases this
  | some s' => rw [(choose_takes hc).unique ha h]

/-- A finished production of a grammar whose productions are never empty holds a token. -/
theorem Canon.yield_ne_nil {n : N} {f : Forest T N A} {rest : List A}
    (hn : ∀ n, (g.rhs n).nullable = false) (h : g.Canon cls [g.rhs n] f rest) :
    f.yield ≠ [] := by
  induction f generalizing n rest with
  | nil =>
    cases h with
    | nil hp _ => simp [Point.nullable, hn n] at hp
  | leaf t a f _ => simp [Forest.yield]
  | node m kids f ihk _ =>
    cases h with
    | node _ hk _ =>
      have := ihk hk
      simp [Forest.yield, this]

/-- The parser builds only trees that `Canon` describes, and their tokens are those it read. -/
theorem run_sound (hn : ∀ n, (g.rhs n).nullable = false) {fuel : Nat} {p : Point T N}
    {ts rest : List A} {f : Forest T N A} (h : g.run cls fuel p ts = .done f rest) :
    ts = f.yield ++ rest ∧ g.Canon cls p f rest := by
  induction fuel generalizing p ts rest f with
  | zero => cases h
  | succ fuel ih =>
    have stop : ∀ {ts : List A}, (∀ a, ts.head? = some a → g.Ends p (cls a)) →
        (if p.nullable then Result.done .nil ts else .stuck ts) = Result.done f rest →
        ts = f.yield ++ rest ∧ g.Canon cls p f rest := by
      intro ts he h
      split at h
      · cases h
        exact ⟨rfl, .nil ‹_› he⟩
      · cases h
    cases ts with
    | nil => exact stop (by simp) h
    | cons a ts =>
      simp only [run] at h
      split at h
      · rename_i hc
        refine stop (fun b hb => ?_) h
        cases hb
        exact choose_eq_none.1 hc
      · rename_i t hc
        split at h
        · rename_i f' rest' hr
          cases h
          obtain ⟨rfl, hk⟩ := ih hr
          exact ⟨rfl, .leaf (choose_takes hc) hk⟩
        · rename_i hr
          rw [h] at hr
          exact absurd rfl (hr _ _)
      · rename_i n hc
        split at h
        · rename_i kids ts' hk
          split at h
          · rename_i f' rest' hr
            cases h
            obtain ⟨hy, hk⟩ := ih hk
            obtain ⟨rfl, hf⟩ := ih hr
            refine ⟨by rw [hy]; simp [Forest.yield], .node (fun b hb => ?_) hk hf⟩
            obtain ⟨c, v, hv⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hn)
            rw [hv] at hb hy
            cases hb
            cases hy
            exact choose_takes hc
          · rename_i hr
            rw [h] at hr
            exact absurd rfl (hr _ _)
        · rename_i hr
          rw [h] at hr
          exact absurd rfl (hr _ _)

/-- How deep the parser recurs to build a tree. -/
def Forest.depth : Forest T N A → Nat
  | .nil => 1
  | .leaf _ _ r => Forest.depth r + 1
  | .node _ k r => max (Forest.depth k) (Forest.depth r) + 1

/-- The parser builds every tree that `Canon` describes. -/
theorem run_complete {rank : N → Nat} {bound : Nat} (hg : g.Sound rank bound) {n : N}
    {p : Point T N} {f : Forest T N A} {rest : List A} (h : g.Canon cls p f rest)
    (hp : g.Reach n p) {fuel : Nat} (hf : Forest.depth f ≤ fuel) :
    g.run cls fuel p (f.yield ++ rest) = .done f rest := by
  induction f generalizing n p rest fuel with
  | nil =>
    cases h with
    | nil hn he =>
      cases fuel with
      | zero => simp [Forest.depth] at hf
      | succ fuel =>
        cases rest with
        | nil => simp [run, Forest.yield, hn]
        | cons a rest =>
          have := choose_eq_none.2 (he a rfl)
          simp [run, Forest.yield, hn, this]
  | leaf t a f ih =>
    cases h with
    | leaf ht hr =>
      cases fuel with
      | zero => simp [Forest.depth] at hf
      | succ fuel =>
        have hc := choose_eq (hg.apart n p hp) ht
        have := ih hr (hp.step ht.1) (fuel := fuel) (by simp [Forest.depth] at hf; omega)
        simp only [Forest.yield, List.cons_append, run, hc, this]
  | node m kids f ihk ihf =>
    cases h with
    | node ht hk hr =>
      cases fuel with
      | zero => simp [Forest.depth] at hf
      | succ fuel =>
        obtain ⟨a, v, hv⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hg.nonempty)
        have ht := ht a (by rw [hv]; rfl)
        have hc := choose_eq (hg.apart n p hp) ht
        simp only [Forest.depth] at hf
        have h₁ := ihk hk .start (fuel := fuel) (by omega)
        have h₂ := ihf hr (hp.step ht.1) (fuel := fuel) (by omega)
        have he : (Forest.node m kids f).yield ++ rest = a :: (v ++ (f.yield ++ rest)) := by
          simp [Forest.yield, hv]
        rw [hv, List.cons_append] at h₁
        rw [he]
        simp only [run, hc, h₁, h₂]

end Grammar

end

end Stilt.Grammar
