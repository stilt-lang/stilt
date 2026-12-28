import Stilt.Grammar.Productions

/-!
# What declarations can't be written as

Several paragraphs say that something is a syntax error because the grammar has no place for it:
an empty `<>`, a type alias, a `because` beside a guard, the name of a tier after `without`. Each
is a claim about every text, and this file proves each of the productions themselves: which
symbols a production's words hold (`Rx.symbols`), and which stand side by side in them
(`Rx.pairs`), are computed from its right-hand side, and `symbols_sound` and `pairs_sound` say
that no word escapes the computation.

The statements are of a production's own symbols. That a text has at most the tree that these
productions give it is `one_tree`, of the syntax chapter's model.
-/

namespace Stilt.Grammar

namespace Rx

variable {T N : Type}

/-- The symbols of a right-hand side. -/
def symbols : Rx T N → List (Sym T N)
  | eps => []
  | sym s => [s]
  | seq a b | alt a b => symbols a ++ symbols b
  | star a => symbols a

theorem symbols_sound {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) : ∀ s ∈ w, s ∈ r.symbols := by
  induction h with
  | eps | none => simp
  | sym s => simp [symbols]
  | seq _ _ iha ihb =>
      intro s hs
      exact List.mem_append.mpr ((List.mem_append.mp hs).imp (iha s) (ihb s))
  | left _ ih => exact fun s hs => List.mem_append_left _ (ih s hs)
  | right _ ih => exact fun s hs => List.mem_append_right _ (ih s hs)
  | more _ _ iha ihb => exact fun s hs => (List.mem_append.mp hs).elim (iha s) (ihb s)

/-- The symbols that end a word. -/
def lasts : Rx T N → List (Sym T N)
  | eps => []
  | sym s => [s]
  | seq a b => lasts b ++ if nullable b then lasts a else []
  | alt a b => lasts a ++ lasts b
  | star a => lasts a

/-- The symbols that begin a word, and those that end one, side by side. -/
def cross (a b : List (Sym T N)) : List (Sym T N × Sym T N) := a.flatMap fun x => b.map (x, ·)

theorem mem_cross {a b : List (Sym T N)} {x y : Sym T N} :
    (x, y) ∈ cross a b ↔ x ∈ a ∧ y ∈ b := by
  simp [cross]

/-- The symbols that stand side by side in a word. -/
def pairs : Rx T N → List (Sym T N × Sym T N)
  | eps | sym _ => []
  | seq a b => pairs a ++ (pairs b ++ cross (lasts a) (heads b))
  | alt a b => pairs a ++ pairs b
  | star a => pairs a ++ cross (lasts a) (heads a)

theorem mem_firsts {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ∀ {s v}, w = s :: v → s ∈ heads r := by
  induction h with
  | eps | none => intro s v e; cases e
  | sym s => intro s v e; cases e; simp [heads]
  | @seq a b u v ha hb iha ihb =>
      intro s t e
      simp only [heads, List.mem_append]
      cases u with
      | nil =>
          right
          rw [ite_eq_left (nullable_iff.mpr ha)]
          exact ihb e
      | cons x u =>
          left
          simp only [List.cons_append, List.cons.injEq] at e
          exact iha (by rw [e.1])
  | left _ ih => exact fun e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun e => List.mem_append_right _ (ih e)
  | @more a u v _ _ iha ihb =>
      intro s t e
      cases u with
      | nil => exact ihb e
      | cons x u =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact iha (by rw [e.1])

theorem mem_lasts {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ∀ {s v}, w = v ++ [s] → s ∈ lasts r := by
  induction h with
  | eps | none => intro s v e; simp at e
  | sym s =>
      intro t v e
      cases v with
      | nil => simp at e; simp [lasts, e]
      | cons x v => simp at e
  | @seq a b u v ha hb iha ihb =>
      intro s t e
      simp only [lasts, List.mem_append]
      rcases List.eq_nil_or_concat v with rfl | ⟨v, x, rfl⟩
      · right
        rw [ite_eq_left (nullable_iff.mpr hb)]
        exact iha (by simpa using e)
      · left
        rw [List.concat_eq_append, ← List.append_assoc] at e
        obtain ⟨_, hx⟩ := List.append_inj' e rfl
        exact ihb (v := v) (by rw [List.concat_eq_append, hx])
  | left _ ih => exact fun e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun e => List.mem_append_right _ (ih e)
  | @more a u v _ _ iha ihb =>
      intro s t e
      rcases List.eq_nil_or_concat v with rfl | ⟨v, x, rfl⟩
      · exact iha (by simpa using e)
      · rw [List.concat_eq_append, ← List.append_assoc] at e
        obtain ⟨_, hx⟩ := List.append_inj' e rfl
        exact ihb (v := v) (by rw [List.concat_eq_append, hx])

/-- Two symbols side by side in two words, one after the other, are so in one of them, or end
the first and begin the second. -/
theorem split_pair {u v p q : List (Sym T N)} {x y : Sym T N} (h : u ++ v = p ++ x :: y :: q) :
    (∃ q', u = p ++ x :: y :: q') ∨ (∃ p', v = p' ++ x :: y :: q) ∨
      (u = p ++ [x] ∧ v = y :: q) := by
  rcases List.append_eq_append_iff.mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, hm⟩
  · exact .inr (.inl ⟨m, rfl⟩)
  · cases m with
    | nil => exact .inr (.inl ⟨[], by simpa using hm.symm⟩)
    | cons a m =>
        simp only [List.cons_append, List.cons.injEq] at hm
        obtain ⟨rfl, hm⟩ := hm
        cases m with
        | nil => exact .inr (.inr ⟨rfl, by simpa using hm.symm⟩)
        | cons b m =>
            simp only [List.cons_append, List.cons.injEq] at hm
            obtain ⟨rfl, _⟩ := hm
            exact .inl ⟨m, rfl⟩

/-- Every two symbols side by side in a word of a right-hand side are among its `pairs`. -/
theorem pairs_sound {r : Rx T N} {w : List (Sym T N)} (h : Gen r w) :
    ∀ {p q x y}, w = p ++ x :: y :: q → (x, y) ∈ pairs r := by
  induction h with
  | eps | none => intro p q x y e; simp at e
  | sym s =>
      intro p q x y e
      have := congrArg List.length e
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
  | @seq a b u v ha hb iha ihb =>
      intro p q x y e
      simp only [pairs, List.mem_append]
      rcases split_pair e with ⟨q', h⟩ | ⟨p', h⟩ | ⟨h, h'⟩
      · exact .inl (iha h)
      · exact .inr (.inl (ihb h))
      · exact .inr (.inr (mem_cross.mpr ⟨mem_lasts ha h, mem_firsts hb h'⟩))
  | left _ ih => exact fun e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun e => List.mem_append_right _ (ih e)
  | @more a u v ha hb iha ihb =>
      intro p q x y e
      rcases split_pair e with ⟨q', h⟩ | ⟨p', h⟩ | ⟨h, h'⟩
      · exact List.mem_append_left _ (iha h)
      · exact ihb h
      · exact List.mem_append_right _
          (mem_cross.mpr ⟨mem_lasts ha h, by simpa [heads] using mem_firsts hb h'⟩)

end Rx

/-- A word of a production. -/
abbrev Writes (n : Name) (w : List (Sym Term Name)) : Prop := (production n).Gen w

/-- In a word of `n`, `x` is never right before `y`. -/
theorem never {n : Name} {x y : Sym Term Name} (h : (x, y) ∉ (production n).pairs)
    {p q : List (Sym Term Name)} : ¬Writes n (p ++ x :: y :: q) :=
  fun hw => h (Rx.pairs_sound hw rfl)

/-- In no production does a `>` that closes a list follow the `<` that opens it: `fn f<>()`,
`type P<> = …`, `impl<> P` and `List<>` are syntax errors (declarations.generic-lists). -/
theorem no_empty_list (n : Name) {p q : List (Sym Term Name)} :
    ¬Writes n (p ++ .term (.punct .lt) :: .term .close :: q) := by
  have : ∀ n ∈ Name.all, ((.term (.punct .lt), .term .close) : Sym Term Name × Sym Term Name) ∉
      (production n).pairs := by decide +kernel
  exact never (this n (Name.mem_all n))

/-- The right side of a `type` is a record's braces, or holds a `|`: it is never a type, nor a
variant alone, so `type Ids = List<i64>` and `type UserId = UserId(i64)` are syntax errors
(declarations.no-aliases). -/
theorem no_alias {w : List (Sym Term Name)} (h : Side.typeDef.Gen w) :
    (.node .type ∉ w) ∧
      ((∃ fields, w = .term (.punct .lbrace) :: fields ++ [.term (.punct .rbrace)]) ∨
        .term (.punct .pipe) ∈ w) := by
  refine ⟨fun ht => ?_, ?_⟩
  · have := Rx.symbols_sound h _ ht
    revert this
    decide +kernel
  · simp only [Side.typeDef, Side.any, Side.all, Side.braces, Side.p, Side.t] at h
    cases h with
    | left h =>
        left
        cases h with
        | seq h1 h2 => cases h1; cases h2 with
          | seq h3 h4 => cases h4; exact ⟨_, rfl⟩
    | right h =>
        right
        cases h with
        | left h => cases h with
          | seq h1 _ => cases h1; simp
        | right h => cases h with
          | seq _ h2 => cases h2 with
            | seq h3 _ => cases h3; simp

/-- And what follows the `=` of a `type` is such a right side, or a `?`. -/
theorem type_side {p q : List (Sym Term Name)} {s : Sym Term Name}
    (h : Writes .typeDecl (p ++ .term (.punct .eq) :: s :: q)) :
    s ∈ [.term (.punct .lbrace), .term (.punct .pipe), .node .variant,
      .term (.punct .question)] := by
  have := Rx.pairs_sound h rfl
  revert this
  have all : ∀ e ∈ (production .typeDecl).pairs, e.1 = .term (.punct .eq) →
      e.2 ∈ [.term (.punct .lbrace), .term (.punct .pipe), .node .variant,
        .term (.punct .question)] := by decide +kernel
  exact fun h => all _ h rfl

/-- An arm of a `catch` has a guard or a reason, never both, and a reason is a string literal
with no interpolation (effects.reasons-only-on-catch-alls).

Missing from effects.reasons-only-on-catch-alls: E0504, on an arm that isn't a catch-all. -/
theorem guard_or_reason {head : Bool} {w : List (Sym Term Name)} (h : Writes (.catchArm head) w) :
    ¬(.term (.keyword .if) ∈ w ∧ .term (.word .because) ∈ w) ∧
      ∀ p s q, w = p ++ .term (.word .because) :: s :: q → s = .term .str := by
  constructor
  · rintro ⟨hi, hb⟩
    simp only [Writes, production, items, declarations, macros, typesAndPatterns, expressions,
      Option.getD, HOrElse.hOrElse, Side.all, Side.any, Side.maybe,
      Rx.opt, Side.k, Side.w, Side.t, Side.n, Side.p, Side.expression] at h
    cases h with
    | seq h1 h2 =>
    cases h1
    cases h2 with
    | seq h2 h3 =>
    cases h3 with
    | seq h3 h4 =>
    cases h3
    cases h4
    cases h2 with
    | right h => cases h; simp at hi
    | left h =>
        cases h with
        | left h =>
            cases h with
            | seq a b => cases a; cases b; simp at hb
        | right h =>
            cases h with
            | seq a b => cases a; cases b; simp at hi
  · rintro p s q rfl
    have := Rx.pairs_sound h rfl
    revert this
    have all : ∀ b, ∀ e ∈ (production (.catchArm b)).pairs, e.1 = .term (.word .because) →
        e.2 = .term .str := by decide +kernel
    exact fun h => all head _ h rfl

/-- Two arms of a `catch` have a terminator or a comma between them: no two arms stand side by
side (effects.catch-syntax).

Missing from effects.catch-syntax: which `try` a `catch` belongs to. -/
theorem arms_apart (n : Name) (a b : Bool) {p q : List (Sym Term Name)} :
    ¬Writes n (p ++ .node (.catchArm a) :: .node (.catchArm b) :: q) := by
  have : ∀ n ∈ Name.all, ∀ a b, ((.node (.catchArm a), .node (.catchArm b)) :
      Sym Term Name × Sym Term Name) ∉ (production n).pairs := by decide +kernel
  exact never (this n (Name.mem_all n) a b)

/-- The limits that a clause names (declarations.limits, program.module-header). -/
def limitWords : List Lexical.Contextual :=
  [.panic, .overflow, .alloc, .div, .copy, .fs, .net, .clock, .env, .console, .rand, .spawn,
    .exec, .locks]

/-- What follows a `without` in a clause is a limit, so a tier's name there, and any other word,
is a syntax error (program.header-limits). -/
theorem limit_follows {p q : List (Sym Term Name)} {s : Sym Term Name}
    (h : Writes .limits (p ++ .term (.word .without) :: s :: q)) :
    s = .term (.keyword .unsafe) ∨ ∃ l ∈ limitWords, s = .term (.word l) := by
  have := Rx.pairs_sound h rfl
  revert this
  have all : ∀ e ∈ (production .limits).pairs, e.1 = .term (.word .without) →
      e.2 ∈ .term (.keyword .unsafe) :: limitWords.map fun l => .term (.word l) := by
    decide +kernel
  intro h
  rcases List.mem_cons.mp (all _ h rfl) with h | h
  · exact .inl h
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    exact .inr ⟨l, hl, e.symm⟩

/-- A clause stands in a header, after a signature or in a function type, and nowhere else: these
are the only productions whose words hold a `without` (program.header-limits,
declarations.limits). -/
theorem clause_places {n : Name} {w : List (Sym Term Name)} (h : Writes n w) :
    (.term (.word .without) ∈ w → n = .limits) ∧
      (.node .limits ∈ w → n ∈ [.file, .item, .fn, .traitMember, .macro]) := by
  have all : ∀ n ∈ Name.all,
      (.term (.word .without) ∈ (production n).symbols → n = .limits) ∧
        (.node .limits ∈ (production n).symbols →
          n ∈ [.file, .item, .fn, .traitMember, .macro]) := by
    decide +kernel
  exact ⟨fun hw => (all n (Name.mem_all n)).1 (Rx.symbols_sound h _ hw),
    fun hw => (all n (Name.mem_all n)).2 (Rx.symbols_sound h _ hw)⟩

/-- A function that a trait declares without a body takes no clause: what follows its limits is
its body (declarations.limits). -/
theorem clause_needs_body {w : List (Sym Term Name)} (h : Writes .traitMember w) :
    (∀ p, w ≠ p ++ [.node .limits]) ∧
      ∀ p s q, w = p ++ .node .limits :: s :: q →
        s = .node .block ∨ s = .term (.punct .eq) := by
  constructor
  · rintro p rfl
    have := Rx.mem_lasts h rfl
    revert this
    decide +kernel
  · rintro p s q rfl
    have := Rx.pairs_sound h rfl
    revert this
    have all : ∀ e ∈ (production .traitMember).pairs, e.1 = .node .limits →
        e.2 ∈ [.node .block, .term (.punct .eq)] := by decide +kernel
    intro h
    simpa using all _ h rfl

/-- The computation finds what a looser grammar allows: with `<` list(generic) `>`, the empty
list is a word, and its two symbols are a pair. -/
example :
    let loose : Side := Side.all [Side.p .lt, Side.list (Side.n .generic), Side.t .close]
    (.term (.punct .lt), .term .close) ∈ loose.pairs ∧
      Rx.Gen loose [.term (.punct .lt), .term .close] := by
  refine ⟨by decide +kernel, ?_⟩
  exact .seq (.sym _) (.seq (u := []) (.right .eps) (.sym _))

end Stilt.Grammar
