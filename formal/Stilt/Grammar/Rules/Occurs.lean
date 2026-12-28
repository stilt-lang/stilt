import Stilt.Grammar.ClassSets
import Stilt.Grammar.Rules.Neighbours
import Stilt.Grammar.Unambiguous

/-!
# What a production holds, wherever it is

The chapter's rules speak of a form in every program: a function type never has a projection's
result, a `catch` belongs to the innermost `try`. `Occurs n k x` says that the production `n`
occurs in the tree of some text, as the trees `k`, with the token `x` after it. A rule about `n` is
then a property of `k.syms`, the symbols that the production was read as, and of `x`.

`Watch` checks such a property by the kernel. It goes through every point of the production,
with a state that remembers what the rule needs of the symbols before the point.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-- The trees of a text. -/
abbrev Trees := Forest Term Name Seen

/-- A symbol of the grammar. -/
abbrev Symbol := Sym Term Name

/-- `Holds f y n k x`: among the trees `f`, at any depth, is the production `n`, as the trees `k`.
The token after `f` is `y`, and the token after `k` is `x`. -/
inductive Holds : Trees → Option Seen → Name → Trees → Option Seen → Prop where
  | here {n : Name} {k r : Trees} {y : Option Seen} :
      Holds (.node n k r) y n k (r.yield.head?.or y)
  | inside {n m : Name} {k r j : Trees} {y x : Option Seen} :
      Holds k (r.yield.head?.or y) m j x → Holds (.node n k r) y m j x
  | afterToken {t : Term} {a : Seen} {r j : Trees} {m : Name} {y x : Option Seen} :
      Holds r y m j x → Holds (.leaf t a r) y m j x
  | afterNode {n m : Name} {k r j : Trees} {y x : Option Seen} :
      Holds r y m j x → Holds (.node n k r) y m j x

/-- The production `n` occurs in the tree of some text, as the trees `k`, and `x` is the token after
it, if there is one. The text is a file, or any part of one that is a production. -/
def Occurs (n : Name) (k : Trees) (x : Option Seen) : Prop :=
  ∃ m us f, parseAs m us = .tree f ∧ (Holds f none n k x ∨ m = n ∧ f = k ∧ x = none)

theorem Holds.canon {f : Trees} {y : Option Seen} {n : Name} {k : Trees} {x : Option Seen}
    (h : Holds f y n k x) : ∀ {p : Point Term Name} {rest : List Seen},
      grammar.Canon Seen.index p f rest → rest.head? = y →
      ∃ rest', grammar.Canon Seen.index [production n] k rest' ∧ rest'.head? = x := by
  induction h with
  | here =>
    intro p rest hc hy
    cases hc with
    | node _ hk _ => exact ⟨_, hk, by rw [List.head?_append, hy]⟩
  | inside _ ih =>
    intro p rest hc hy
    cases hc with
    | node _ hk _ => exact ih hk (by rw [List.head?_append, hy])
  | afterToken _ ih =>
    intro p rest hc hy
    cases hc with
    | leaf _ hr => exact ih hr hy
  | afterNode _ ih =>
    intro p rest hc hy
    cases hc with
    | node _ _ hr => exact ih hr hy

theorem Occurs.canon {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    ∃ rest, grammar.Canon Seen.index [production n] k rest ∧ rest.head? = x := by
  obtain ⟨m, us, f, hf, h | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact h.canon ((Grammar.parse_eq_tree sound).1 hf).1 rfl
  · exact ⟨[], ((Grammar.parse_eq_tree sound).1 hf).1, rfl⟩

/-- A production in one that occurs occurs. -/
theorem Occurs.inner {n m : Name} {k j : Trees} {x y : Option Seen} (h : Occurs n k x)
    (hj : Holds k x m j y) : Occurs m j y := by
  obtain ⟨m', us, f, hf, h | ⟨rfl, rfl, rfl⟩⟩ := h
  · refine ⟨m', us, f, hf, .inl ?_⟩
    clear hf
    generalize none = z at h ⊢
    revert hj
    induction h with
    | here => exact fun hj => .inside hj
    | inside _ ih => exact fun hj => .inside (ih hj)
    | afterToken _ ih => exact fun hj => .afterToken (ih hj)
    | afterNode _ ih => exact fun hj => .afterNode (ih hj)
  · exact ⟨m', us, f, hf, .inl hj⟩

/-- What a production occurs as is what its right-hand side generates. -/
theorem Occurs.gen {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    (production n).Gen k.syms := by
  obtain ⟨rest, hc, _⟩ := h.canon
  obtain ⟨⟨r, hr, hg⟩, _⟩ := hc.derives
  rwa [List.mem_singleton.1 hr] at hg

/-- Each token of a production that occurs is one that its terminal stands for. -/
theorem Occurs.derives {n : Name} {k : Trees} {x : Option Seen} (h : Occurs n k x) :
    grammar.Derives Seen.index k := by
  obtain ⟨rest, hc, _⟩ := h.canon
  exact hc.derives.2

/-- A token by its spelling, a keyword and a production, as symbols. -/
def tok (p : Punct) : Symbol := .term (.punct p)
def word (k : Keyword) : Symbol := .term (.keyword k)
def node (n : Name) : Symbol := .node n

/-! ## Going through a production -/

theorem gen_pointAfter {p : Point Term Name} {u v : List Symbol} :
    p.Gen (u ++ v) ↔ (Grammar.pointAfter p u).Gen v := by
  induction u generalizing p with
  | nil => exact .rfl
  | cons x u ih => exact Point.gen_cons.trans ih

theorem pointAfter_append (p : Point Term Name) (u v : List Symbol) :
    Grammar.pointAfter p (u ++ v) = Grammar.pointAfter (Grammar.pointAfter p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => exact ih (p.next x)

/-- Whether a production generates a word is found by going through it. -/
theorem gen_of_nullable {n : Name} {w : List Symbol}
    (h : (Grammar.pointAfter [production n] w).nullable) : (production n).Gen w := by
  obtain ⟨r, hr, hg⟩ := (gen_pointAfter (p := [production n]) (u := w) (v := [])).2
    (Point.nullable_iff.1 h)
  rw [List.mem_singleton.1 hr, List.append_nil] at hg
  exact hg

/-- What a check remembers of the symbols it has read, and what it asks of each point. -/
structure Watch (σ : Type) where
  start : σ
  step : σ → Symbol → σ
  fine : Point Term Name → σ → Bool

namespace Watch

variable {σ : Type} [DecidableEq σ] (w : Watch σ)

/-- Whether each point of a production is fine, with whatever leads to it. -/
def check (n : Name) : Bool :=
  match Grammar.collect (fun s : Point Term Name × σ =>
      s.1.heads.map fun x => (s.1.next x, w.step s.2 x)) 100000 [([production n], w.start)] [] with
  | none => false
  | some ss => ss.all fun s => w.fine s.1 s.2

/-- The points that a check goes through. -/
inductive At (n : Name) : Point Term Name → σ → Prop where
  | start : At n [production n] w.start
  | step {p : Point Term Name} {s : σ} {x : Symbol} : At n p s → x ∈ p.heads →
      At n (p.next x) (w.step s x)

variable {w}

theorem check_at {n : Name} (h : w.check n) {p : Point Term Name} {s : σ} (hp : w.At n p s) :
    w.fine p s := by
  unfold check at h
  split at h
  · cases h
  · rename_i ss hss
    obtain ⟨h₁, _, h₃⟩ := Grammar.collect_spec hss (by simp)
    have hm : (p, s) ∈ ss := by
      induction hp with
      | start => exact h₁ _ (by simp)
      | step _ hx ih => exact h₃ _ ih _ (List.mem_map.2 ⟨_, hx, rfl⟩)
    exact List.all_eq_true.1 h _ hm

omit [DecidableEq σ] in
theorem at_after {n : Name} {p : Point Term Name} {s : σ} (hp : w.At n p s) :
    ∀ {u v : List Symbol}, p.Gen (u ++ v) →
      ∃ q, w.At n q (u.foldl w.step s) ∧ q.Gen v := by
  intro u
  induction u generalizing p s with
  | nil => exact fun h => ⟨p, hp, h⟩
  | cons x u ih =>
    intro v h
    exact ih (hp.step (Point.mem_heads h)) (Point.gen_cons.1 h)

omit [DecidableEq σ] in
theorem at_pointAfter {n : Name} {p : Point Term Name} {s : σ} (hp : w.At n p s)
    {u v : List Symbol} (h : p.Gen (u ++ v)) :
    w.At n (Grammar.pointAfter p u) (u.foldl w.step s) := by
  induction u generalizing p s with
  | nil => exact hp
  | cons x u ih => exact ih (hp.step (Point.mem_heads h)) (Point.gen_cons.1 h)

/-- At each place of a production that occurs, the point there is fine. -/
theorem place {n : Name} (h : w.check n) {k : Trees} {x : Option Seen} (hk : Occurs n k x)
    {u v : List Symbol} (hs : k.syms = u ++ v) :
    ∃ q, w.At n q (u.foldl w.step w.start) ∧ w.fine q (u.foldl w.step w.start) ∧ q.Gen v := by
  obtain ⟨q, hq, hg⟩ := at_after (w := w) (n := n) .start (u := u) (v := v)
    ⟨_, List.mem_singleton_self _, hs ▸ hk.gen⟩
  exact ⟨q, hq, check_at h hq, hg⟩

omit [DecidableEq σ] in
theorem ends_at {p : Point Term Name} {f : Trees} {rest : List Seen}
    (h : grammar.Canon Seen.index p f rest) : ∀ {n : Name} {s : σ}, w.At n p s →
      ∃ q, w.At n q (f.syms.foldl w.step s) ∧ q.nullable
        ∧ ∀ a, rest.head? = some a → grammar.Ends q a.index := by
  induction h with
  | nil hn he => exact fun hp => ⟨_, hp, hn, he⟩
  | leaf ht _ ih => exact fun hp => ih (hp.step ht.1)
  | node ht hk _ _ ih =>
    intro n s hp
    obtain ⟨b, v, hb⟩ := List.exists_cons_of_ne_nil (hk.yield_ne_nil sound.nonempty)
    exact ih (hp.step (ht b (by rw [hb]; rfl)).1)

/-- At the end of a production that occurs, the point is fine, and the token after it begins
nothing that the production could go on with. -/
theorem finish {n : Name} (h : w.check n) {k : Trees} {x : Option Seen} (hk : Occurs n k x) :
    ∃ q, w.fine q (k.syms.foldl w.step w.start) ∧ q.nullable
      ∧ ∀ a, x = some a → grammar.Ends q a.index := by
  obtain ⟨rest, hc, rfl⟩ := hk.canon
  obtain ⟨q, hq, hn, he⟩ := ends_at (w := w) hc .start
  exact ⟨q, check_at h hq, hn, he⟩

end Watch

/-! ## The rules that a check decides -/

/-- What comes just after each symbol of `w` that is `p` is `q`. `none` is the end of `w`. -/
def Followed (p : Symbol → Bool) (q : Option Symbol → Bool) (w : List Symbol) : Prop :=
  ∀ u s v, w = u ++ s :: v → p s → q v.head?

/-- What comes just before each symbol of `w` that is `q` is `p`. `none` is the start of `w`. -/
def Preceded (p : Option Symbol → Bool) (q : Symbol → Bool) (w : List Symbol) : Prop :=
  ∀ u s v, w = u ++ s :: v → q s → p u.getLast?

/-- Every symbol of a production that occurs is `q`. -/
theorem every {q : Symbol → Bool} {n : Name} (h : (production n).every q) {k : Trees}
    {x : Option Seen} (hk : Occurs n k x) : ∀ s ∈ k.syms, q s :=
  Rx.every_spec hk.gen h

/-- A symbol that a production never has. -/
theorem lacks {n : Name} (s : Symbol) (h : (production n).every (· ≠ s)) {k : Trees}
    {x : Option Seen} (hk : Occurs n k x) : s ∉ k.syms :=
  fun hs => by simpa using every h hk s hs

/-- What holds of each production's name holds of any. -/
theorem all_names {q : Name → Bool} (h : Name.all.all q) (n : Name) : q n :=
  List.all_eq_true.1 h n n.mem_all

/-- Whether a production has no `p`, or a `q` just after each. The first is quick to see. -/
def nextIs (p : Symbol → Bool) (q : Option Symbol → Bool) (n : Name) : Bool :=
  (production n).every (!p ·) || ((production n).beside (fun s t => !p s || q (some t))
    && (q none || (production n).lasts.all (!p ·)))

theorem followed {p : Symbol → Bool} {q : Option Symbol → Bool} {n : Name} (h : nextIs p q n)
    {k : Trees} {x : Option Seen} (hk : Occurs n k x) : Followed p q k.syms := by
  intro u s v hs hp
  have h := (Bool.or_eq_true ..▸ h).resolve_left fun hn => by
    simpa [hp] using every hn hk s (by simp [hs])
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  cases v with
  | nil =>
    refine h.2.resolve_right fun hl => ?_
    simpa [hp] using List.all_eq_true.1 hl s (Rx.mem_lasts hk.gen hs)
  | cons t v => simpa [hp] using Rx.beside_spec hk.gen h.1 _ _ _ _ hs

def prevIs (p : Option Symbol → Bool) (q : Symbol → Bool) (n : Name) : Bool :=
  (production n).every (!q ·) || ((production n).beside (fun s t => !q t || p (some s))
    && (p none || (production n).heads.all (!q ·)))

theorem preceded {p : Option Symbol → Bool} {q : Symbol → Bool} {n : Name} (h : prevIs p q n)
    {k : Trees} {x : Option Seen} (hk : Occurs n k x) : Preceded p q k.syms := by
  intro u s v hs hq
  have h := (Bool.or_eq_true ..▸ h).resolve_left fun hn => by
    simpa [hq] using every hn hk s (by simp [hs])
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases List.eq_nil_or_concat u with rfl | ⟨u', t, rfl⟩
  · refine h.2.resolve_right fun hl => ?_
    simpa [hq] using List.all_eq_true.1 hl s (Rx.mem_heads (hs ▸ hk.gen))
  · simpa [hq] using Rx.beside_spec hk.gen h.1 u' t s v (by simpa using hs)

/-- What holds of all the words of a production that repeats nothing. -/
theorem of_words {q : List Symbol → Bool} {n : Name}
    (h : (match (production n).words with | some l => l.all q | none => false) = true) {k : Trees}
    {x : Option Seen} (hk : Occurs n k x) : q k.syms := by
  split at h
  · exact List.all_eq_true.1 h _ (Rx.words_spec hk.gen ‹_›)
  · cases h

/-- What the first symbol of a production says of the rest. -/
theorem by_head {q : Symbol → Rx Term Name → Bool} {n : Name}
    (h : (!(production n).nullable && (production n).heads.all fun s =>
      (Rx.after s (production n)).all (q s)) = true) {k : Trees} {x : Option Seen}
    (hk : Occurs n k x) : ∃ s v r, k.syms = s :: v ∧ r.Gen v ∧ q s r := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hg := hk.gen
  cases hs : k.syms with
  | nil => rw [Rx.nullable_iff.2 (hs ▸ hg)] at h; cases h.1
  | cons s v =>
    rw [hs] at hg
    obtain ⟨r, hr, hv⟩ := Rx.gen_cons.1 hg
    exact ⟨s, v, r, rfl, hv, List.all_eq_true.1 (List.all_eq_true.1 h.2 s (Rx.mem_heads hg)) r hr⟩

/-! ### Runs of symbols -/

def betweenWatch (p q : Symbol → Bool) (r : Option Symbol → Bool) : Watch Bool where
  start := false
  step _ s := p s
  fine t b := !b || t.heads.all fun s =>
    !q s || ((!(t.next s).nullable || r none) && (t.next s).heads.all (r <| some ·))

def betweenIs (p q : Symbol → Bool) (r : Option Symbol → Bool) (n : Name) : Bool :=
  (production n).every (!q ·) || (betweenWatch p q r).check n

/-- What comes just after a `q` that follows a `p`. -/
theorem between {p q : Symbol → Bool} {r : Option Symbol → Bool} {n : Name}
    (h : betweenIs p q r n) {k : Trees} {x : Option Seen} (hk : Occurs n k x)
    {u v : List Symbol} {a s : Symbol} (hs : k.syms = u ++ a :: s :: v) (ha : p a) (hq : q s) :
    r v.head? := by
  have h := (Bool.or_eq_true ..▸ h).resolve_left fun hn => by
    simpa [hq] using every hn hk s (by simp [hs])
  obtain ⟨t, _, hf, hg⟩ := Watch.place h hk (u := u ++ [a]) (v := s :: v) (by simp [hs])
  simp only [betweenWatch, List.foldl_append, List.foldl_cons, List.foldl_nil, ha, Bool.not_true,
    Bool.false_or] at hf
  have := List.all_eq_true.1 hf s (Point.mem_heads hg)
  simp only [hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at this
  have hv := Point.gen_cons.1 hg
  cases v with
  | nil =>
    refine this.1.resolve_left fun hn => ?_
    rw [Point.nullable_iff.2 hv] at hn
    cases hn
  | cons c v => exact List.all_eq_true.1 this.2 c (Point.mem_heads hv)

def afterWatch (p q : Symbol → Bool) : Watch Bool where
  start := false
  step b s := b || p s
  fine t b := !b || t.heads.all (!q ·)

theorem after_foldl {p q : Symbol → Bool} (w : List Symbol) :
    w.foldl (afterWatch p q).step true = true := by
  induction w with
  | nil => rfl
  | cons s w ih => simpa [afterWatch] using ih

/-- After a `p`, no `q` ever comes. -/
theorem never_after {p q : Symbol → Bool} {n : Name} (h : (afterWatch p q).check n) {k : Trees}
    {x : Option Seen} (hk : Occurs n k x) {u v : List Symbol} {s : Symbol}
    (hs : k.syms = u ++ s :: v) (hp : p s) : ∀ t ∈ v, q t = false := by
  intro t ht
  obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem ht
  obtain ⟨r, _, hf, hg⟩ := Watch.place h hk (u := u ++ s :: v₁) (v := t :: v₂) (by simp [hs])
  rw [List.foldl_append, List.foldl_cons, show (afterWatch p q).step _ s = true by
    simp [afterWatch, hp], after_foldl] at hf
  have hf : (r.heads.all (!q ·)) = true := by
    simpa only [afterWatch, Bool.not_true, Bool.false_or] using hf
  simpa using List.all_eq_true.1 hf t (Point.mem_heads hg)

def runWatch (s : Symbol) (l : List Symbol) : Watch (List Symbol) where
  start := []
  step b a := if a = s then l else b.tail
  fine t b := match b with
    | [] => true
    | c :: _ => !t.nullable && t.heads.all (· = c)

def runIs (s : Symbol) (l : List Symbol) (n : Name) : Bool :=
  (production n).every (· ≠ s) || (!l.contains s && (runWatch s l).check n)

/-- What comes after each `s` is `l`. -/
theorem comes_after {s : Symbol} {l : List Symbol} {n : Name} (h : runIs s l n)
    {k : Trees} {x : Option Seen}
    (hk : Occurs n k x) {u v : List Symbol} (hs : k.syms = u ++ s :: v) : l <+: v := by
  have h := (Bool.or_eq_true ..▸ h).resolve_left fun hn => lacks s hn hk (by simp [hs])
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  have key : ∀ (l' w v' : List Symbol), s ∉ l' →
      k.syms = w ++ v' → w.foldl (runWatch s l).step (runWatch s l).start = l' → l' <+: v' := by
    intro l'
    induction l' with
    | nil => exact fun _ _ _ _ _ => List.nil_prefix
    | cons c l' ih =>
      intro w v' hl hw hb
      obtain ⟨t, _, hf, hg⟩ := Watch.place h.2 hk hw
      rw [hb] at hf
      simp only [runWatch, Bool.and_eq_true, Bool.not_eq_true'] at hf
      cases v' with
      | nil => rw [Point.nullable_iff.2 hg] at hf; cases hf.1
      | cons d v' =>
        have hd : d = c := by simpa using List.all_eq_true.1 hf.2 d (Point.mem_heads hg)
        subst hd
        simp only [List.mem_cons, not_or] at hl
        have := ih (w ++ [d]) v' hl.2 (by simp [hw])
          (by rw [List.foldl_append, hb]; simp [runWatch, Ne.symm hl.1])
        obtain ⟨z, hz⟩ := this
        exact ⟨z, by simp [← hz]⟩
  exact key l (u ++ [s]) v h.1 (by simp [hs]) (by simp [runWatch])

/-! ### What a production has, together -/

/-- Which kinds of symbols a production that occurs has, together. -/
theorem flags (ps : List (Symbol → Bool)) (q : List Bool → Bool) {n : Name}
    (h : ((production n).mixes ps).all q) {k : Trees} {x : Option Seen} (hk : Occurs n k x) :
    q (ps.map k.syms.any) :=
  List.all_eq_true.1 h _ (Rx.mixes_spec hk.gen)

/-- Which of the symbols `l` a production that occurs has, together. -/
theorem members (l : List Symbol) (q : List Bool → Bool) {n : Name}
    (h : ((production n).mixes (l.map fun s t => decide (t = s))).all q) {k : Trees}
    {x : Option Seen}
    (hk : Occurs n k x) : q (l.map (decide <| · ∈ k.syms)) := by
  have := flags _ q h hk
  rwa [List.map_map, show (k.syms.any ∘ fun s t => decide (t = s)) = (decide <| · ∈ k.syms) from
    funext fun s => by simp [List.any_eq]] at this

end Stilt.Grammar
