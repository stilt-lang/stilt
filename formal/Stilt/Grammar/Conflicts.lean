import Stilt.Grammar.Total

/-!
# Where a grammar leaves a choice

The parser goes on as long as it can and takes a special terminal first. Those are
choices only where another tree exists: where the end of a production and its next
symbol begin with the same class. `Listed` holds, for each name, the classes at which
that happens. `canon_of_obeys` shows that a tree of the grammar that settles these,
and no more, is the parser's. So everywhere else the grammar allows one tree.
-/

namespace Stilt.Grammar

variable {T N A : Type} [DecidableEq T] [DecidableEq N]

namespace Grammar

variable (g : Grammar T N) (cls : A → Nat)

/-- `Derives g cls f`: each production of the trees `f` generates its symbols, and each token has a
class of its terminal. This is what the productions alone say of a tree. -/
def Derives : Forest T N A → Prop
  | .nil => True
  | .leaf t a r => (g.mask t).testBit (cls a) ∧ Derives r
  | .node n k r => (g.rhs n).Gen k.syms ∧ Derives k ∧ Derives r

/-- The point after some symbols. -/
def pointAfter (p : Point T N) : List (Sym T N) → Point T N
  | [] => p
  | s :: w => pointAfter (p.next s) w

/-- The choices of a grammar. -/
structure Choices (T N : Type) where
  /-- The classes that go on with the production of a name, though it could end before them. -/
  goesOn : N → Nat
  /-- The special terminals that are taken before another symbol of the production of a name that
  begins with one of their classes. -/
  first : N → List T

variable {g cls} in
/-- `Obeys c p f next`: the trees `f`, which finish a production of `m` from the point `p` before
the token `next`, settle each choice of `c` as the rules say. -/
def Obeys (g : Grammar T N) (cls : A → Nat) (c : Choices T N) (m : N) :
    Point T N → Forest T N A → Option A → Prop
  | p, .nil, next => ∀ a, next = some a → (c.goesOn m).testBit (cls a) → g.Ends p (cls a)
  | p, .leaf t a r, next =>
    (∀ s ∈ c.first m, .term s ∈ p.heads → (g.mask s).testBit (cls a) → s = t)
      ∧ Obeys g cls c m (p.next (.term t)) r next
  | p, .node n k r, next =>
    (∀ s ∈ c.first m, .term s ∈ p.heads → ∀ a, k.yield.head? = some a →
        (g.mask s).testBit (cls a) = false)
      ∧ Obeys g cls c n [g.rhs n] k (r.yield.head?.or next)
      ∧ Obeys g cls c m (p.next (.node n)) r next

/-- What makes `c` hold every choice of a grammar. `follow` gives the classes of the tokens that
can come after a name. -/
structure Listed (c : Choices T N) (follow : N → Nat) : Prop where
  /-- What comes next at a point after a name can follow it. -/
  inside : ∀ m p, g.Reach m p → ∀ n, .node n ∈ p.heads → ∀ s ∈ (p.next (.node n)).heads, ∀ x,
    (g.begins s).testBit x → (follow n).testBit x
  /-- What can follow a production can follow its last name. -/
  last : ∀ m p, g.Reach m p → ∀ n, .node n ∈ p.heads → (p.next (.node n)).nullable → ∀ x,
    (follow m).testBit x → (follow n).testBit x
  /-- Where a production can end, a class that also goes on with it is listed, if it can follow the
  production. -/
  ends : ∀ m p, g.Reach m p → p.nullable → ∀ s ∈ p.heads, ∀ x, (g.begins s).testBit x →
    (follow m).testBit x → (c.goesOn m).testBit x
  /-- A special terminal that shares a class with another symbol of its point is listed. -/
  shared : ∀ m p, g.Reach m p → ∀ t, g.special t → .term t ∈ p.heads → ∀ s ∈ p.heads,
    s ≠ .term t → ∀ x, (g.begins s).testBit x → (g.mask t).testBit x → t ∈ c.first m

variable {g cls} {rank : N → Nat} {bound : Nat} {c : Choices T N} {follow : N → Nat}

/-- The first token of the trees that a production generates has a class of the production's. -/
theorem Derives.first (hg : g.Sound rank bound) {n : N} {k : Forest T N A}
    (hk : (g.rhs n).Gen k.syms) (hd : g.Derives cls k) :
    ∃ a, k.yield.head? = some a ∧ (g.first n).testBit (cls a) := by
  induction k generalizing n with
  | nil =>
    have := Rx.nullable_iff.2 hk
    rw [hg.nonempty n] at this
    cases this
  | leaf t a r _ =>
    exact ⟨a, rfl, hg.first n _ (Rx.mem_heads hk) _ hd.1⟩
  | node m k r ihk _ =>
    obtain ⟨a, ha, hm⟩ := ihk hd.1 hd.2.1
    refine ⟨a, ?_, hg.first n _ (Rx.mem_heads hk) _ hm⟩
    simp [Forest.yield, List.head?_append, ha]

/-- What comes first in the trees that finish a production from a point begins one of the point's
symbols. -/
theorem Derives.head (hg : g.Sound rank bound) {p : Point T N} {f : Forest T N A}
    (hf : p.Gen f.syms) (hd : g.Derives cls f) {a : A} (ha : f.yield.head? = some a) :
    ∃ s ∈ p.heads, (g.begins s).testBit (cls a) := by
  cases f with
  | nil => cases ha
  | leaf t b r =>
    cases ha
    exact ⟨_, Point.mem_heads hf, hd.1⟩
  | node n k r =>
    obtain ⟨b, hb, hn⟩ := Derives.first hg hd.1 hd.2.1
    simp only [Forest.yield, List.head?_append, hb, Option.some_or, Option.some.injEq] at ha
    subst ha
    exact ⟨_, Point.mem_heads hf, hn⟩

theorem yield_eq_nil (hg : g.Sound rank bound) {f : Forest T N A} (hd : g.Derives cls f)
    (h : f.yield.head? = none) : f = .nil := by
  cases f with
  | nil => rfl
  | leaf t b r => cases h
  | node n k r =>
    obtain ⟨b, hb, _⟩ := Derives.first hg hd.1 hd.2.1
    simp [Forest.yield, List.head?_append, hb] at h

/-- A tree of the grammar that settles the listed choices as the rules say is the one that the
parser builds. -/
theorem canon_of_obeys (hg : g.Sound rank bound) (hc : g.Listed c follow) {m : N}
    {p : Point T N} {f : Forest T N A} {rest : List A} (hp : g.Reach m p) (hf : p.Gen f.syms)
    (hd : g.Derives cls f) (ho : g.Obeys cls c m p f rest.head?)
    (hr : ∀ a, rest.head? = some a → (follow m).testBit (cls a)) : g.Canon cls p f rest := by
  induction f generalizing m p rest with
  | nil =>
    refine .nil (Point.nullable_iff.2 hf) fun a ha s hs => ?_
    cases hb : (g.begins s).testBit (cls a) with
    | false => rfl
    | true =>
      have := hc.ends m p hp (Point.nullable_iff.2 hf) s hs _ hb (hr a ha)
      rw [ho a ha this s hs] at hb
      cases hb
  | leaf t a r ih =>
    have hm := Point.mem_heads hf
    refine .leaf ⟨hm, hd.1, ?_⟩ (ih (hp.step hm) (Point.gen_cons.1 hf) hd.2 ho.2 hr)
    by_cases hs : g.isSpecial (.term t)
    · exact .inl hs
    · refine .inr fun s' hs' hsp => ?_
      cases s' with
      | node n => cases hsp
      | term t' =>
        cases hb : (g.begins (.term t')).testBit (cls a) with
        | false => rfl
        | true =>
          have hne : (Sym.term t : Sym T N) ≠ .term t' := by rintro ⟨⟩; exact hs hsp
          have := ho.1 t' (hc.shared m p hp t' hsp hs' _ hm hne _ hd.1 hb) hs' hb
          subst this
          exact absurd rfl hne
  | node n k r ihk ihr =>
    have hm := Point.mem_heads hf
    have hnext := Point.gen_cons.1 hf
    obtain ⟨b, hb, hn⟩ := Derives.first hg hd.1 hd.2.1
    refine .node (fun a ha => ?_) (ihk (rest := r.yield ++ rest) .start ⟨_, by simp, hd.1⟩ hd.2.1
      (by simpa [List.head?_append] using ho.2.1) ?_) (ihr (hp.step hm) hnext hd.2.2 ho.2.2 hr)
    · rw [hb] at ha
      cases ha
      refine ⟨hm, hn, .inr fun s' hs' hsp => ?_⟩
      cases s' with
      | node n' => cases hsp
      | term t' =>
        cases hb' : (g.begins (.term t')).testBit (cls b) with
        | false => rfl
        | true =>
          have := ho.1 t' (hc.shared m p hp t' hsp hs' _ hm (by simp) _ hn hb') hs' b hb
          rw [show (g.mask t').testBit (cls b) = true from hb'] at this
          cases this
    · intro a ha
      cases hy : r.yield.head? with
      | some d =>
        simp only [List.head?_append, hy, Option.some_or, Option.some.injEq] at ha
        subst ha
        obtain ⟨s, hs, hsb⟩ := Derives.head hg hnext hd.2.2 hy
        exact hc.inside m p hp n hm s hs _ hsb
      | none =>
        have := yield_eq_nil hg hd.2.2 hy
        subst this
        simp only [Forest.yield, List.nil_append] at ha
        exact hc.last m p hp n hm (Point.nullable_iff.2 hnext) _ (hr a ha)

/-! ## The parser's trees settle every choice -/

theorem Canon.derives {p : Point T N} {f : Forest T N A} {rest : List A}
    (h : g.Canon cls p f rest) : p.Gen f.syms ∧ g.Derives cls f := by
  induction f generalizing p rest with
  | nil =>
    cases h with
    | nil hn _ => exact ⟨Point.nullable_iff.1 hn, trivial⟩
  | leaf t a r ih =>
    cases h with
    | leaf ht hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨Point.gen_cons.2 h₁, ht.2.1, h₂⟩
  | node n k r ihk ihr =>
    cases h with
    | node _ hk hr =>
      obtain ⟨h₁, h₂⟩ := ihk hk
      obtain ⟨h₃, h₄⟩ := ihr hr
      refine ⟨Point.gen_cons.2 h₃, ?_, h₂, h₄⟩
      obtain ⟨r', hr', h⟩ := h₁
      simp only [List.mem_singleton] at hr'
      rwa [hr'] at h

theorem Canon.obeys (hg : g.Sound rank bound) {m : N} {p : Point T N} {f : Forest T N A}
    {rest : List A} (hs : ∀ m, ∀ t ∈ c.first m, g.special t) (hp : g.Reach m p)
    (h : g.Canon cls p f rest) : g.Obeys cls c m p f rest.head? := by
  induction f generalizing m p rest with
  | nil =>
    cases h with
    | nil _ he => exact fun a ha _ => he a ha
  | leaf t a r ih =>
    cases h with
    | leaf ht hr =>
      refine ⟨fun s hs' hm hb => ?_, ih (hp.step ht.1) hr⟩
      rcases ht.2.2 with hsp | hsp
      · by_cases he : s = t
        · exact he
        · have := hg.apart m p hp _ hm _ ht.1 (by simpa using he)
            (by rw [hsp]; exact hs m s hs') _ hb
          rw [ht.2.1] at this
          cases this
      · have := hsp _ hm (hs m s hs')
        rw [show (g.begins (.term s)).testBit (cls a) = true from hb] at this
        cases this
  | node n k r ihk ihr =>
    cases h with
    | node ht hk hr =>
      obtain ⟨b, v, hv⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil hg.nonempty)
      have hm := (ht b (by rw [hv]; rfl)).1
      refine ⟨fun s hs' hms a ha => ?_, ?_, ihr (hp.step hm) hr⟩
      · rcases (ht a ha).2.2 with hsp | hsp
        · cases hsp
        · exact hsp _ hms (hs m s hs')
      · simpa [List.head?_append] using ihk (m := n) .start hk

end Grammar

end Stilt.Grammar
