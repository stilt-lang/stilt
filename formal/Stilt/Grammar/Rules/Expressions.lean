import Stilt.Grammar.Rules.Tokens

/-!
# The rules of blocks and expressions

What the chapter says of statements and expressions beside their productions, as theorems about
every program's tree. `h` is whether the production is a head's. `Stilt.Grammar.Examples` has the
trees of texts that these rules settle, and texts that they reject.
-/

namespace Stilt.Grammar

open Stilt.Lexical

variable {n : Name} {k : Trees} {x : Option Seen} {h : Bool}

/-- An expression, or a head. -/
abbrev exprNode (h : Bool) : Symbol := node (.expr .fallback h)

/-! ## Statements -/

/-- `m` times `x`, with an `s` between each two. -/
def joined (s x : Symbol) : Nat → List Symbol
  | 0 => []
  | 1 => [x]
  | m + 2 => x :: s :: joined s x (m + 1)

theorem gen_more {s : Term} {a : Name} {w : List Symbol} :
    (Side.many [Side.t s, Side.n a]).Gen w
      ↔ ∃ m, node a :: w = joined (.term s) (node a) (m + 1) := by
  constructor
  · intro hw
    generalize hr : Side.many [Side.t s, Side.n a] = r at hw
    induction hw with
    | none => exact ⟨0, rfl⟩
    | more ha _ _ ih =>
      cases hr
      obtain ⟨m, hm⟩ := ih rfl
      cases ha with
      | seq h₁ h₂ =>
        cases h₁
        cases h₂
        exact ⟨m + 1, congrArg (fun w => node a :: .term s :: w) hm⟩
    | _ => cases hr
  · rintro ⟨m, hm⟩
    induction m generalizing w with
    | zero => cases hm; exact .none
    | succ m ih =>
      simp only [joined, List.cons.injEq, true_and] at hm
      subst hm
      obtain ⟨w, hw⟩ : ∃ w, joined (.term s) (node a) (m + 1) = node a :: w := by
        cases m <;> exact ⟨_, rfl⟩
      rw [hw]
      exact .more (u := [.term s, node a]) (.seq (u := [_]) (.sym _) (.sym _)) (ih hw.symm)

/-- A block is a sequence of statements, separated by `SEP`, in braces (syntax.blocks). -/
theorem block_iff {w : List Symbol} : (production .block).Gen w
    ↔ ∃ m, w = tok .lbrace :: (joined (.term .sep) (node .stmt) m ++ [tok .rbrace]) := by
  have ha : Rx.after (tok .lbrace) (production .block)
      = [.seq (Side.lines (Side.n .stmt)) (Side.p .rbrace)] := by decide +kernel
  have hh : (production .block).heads = [tok .lbrace] := by decide +kernel
  have hl : ∀ {v}, (Side.lines (Side.n .stmt)).Gen v
      ↔ ∃ m, v = joined (.term .sep) (node .stmt) m := by
    intro v
    constructor
    · intro hv
      cases hv with
      | left hv =>
        cases hv with
        | seq h₁ h₂ =>
          cases h₁
          obtain ⟨m, hm⟩ := gen_more.1 h₂
          exact ⟨m + 1, hm⟩
      | right hv => cases hv; exact ⟨0, rfl⟩
    · rintro ⟨m, rfl⟩
      cases m with
      | zero => exact .right .eps
      | succ m =>
        obtain ⟨w, hw⟩ : ∃ w, joined (.term .sep) (node .stmt) (m + 1) = node .stmt :: w := by
          cases m <;> exact ⟨_, rfl⟩
        rw [hw]
        exact .left (.seq (u := [_]) (.sym _) (gen_more.2 ⟨m, hw.symm⟩))
  constructor
  · intro hw
    cases w with
    | nil => exact absurd (Rx.nullable_iff.2 hw) (by decide +kernel)
    | cons s w =>
      have := Rx.mem_heads hw
      rw [hh, List.mem_singleton] at this
      subst this
      rw [Rx.gen_cons, ha] at hw
      simp only [List.mem_singleton, exists_eq_left] at hw
      cases hw with
      | seq h₁ h₂ =>
        obtain ⟨m, rfl⟩ := hl.1 h₁
        cases h₂
        exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    rw [Rx.gen_cons, ha]
    exact ⟨_, List.mem_singleton_self _, .seq (hl.2 ⟨m, rfl⟩) (.sym _)⟩

/-- `yield` is a statement, and nothing else holds one (syntax.statements). A `let` whose value is
`e else x` is one statement whose value is that whole expression: no `else` is a statement's own,
whatever its pattern. -/
theorem statements (hk : Occurs n k x) :
    (word .yield ∈ k.syms → n = .stmt ∧ k.syms = [word .yield, exprNode false])
      ∧ (n = .stmt → word .else ∉ k.syms
        ∧ (word .let ∈ k.syms → Followed (· = tok .eq) (· = some (exprNode false)) k.syms)) := by
  have hc := all_names (q := fun n => n = .stmt || (production n).every (· ≠ word .yield))
    (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hy => ?_, ?_⟩
  · obtain rfl := hc.resolve_right fun hn => lacks _ hn hk hy
    have := of_words (q := fun w => !w.contains (word .yield) || w = [word .yield, exprNode false])
      (by decide +kernel) hk
    simp only [List.contains_eq_mem, hy, decide_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at this
    exact ⟨rfl, this⟩
  · rintro rfl
    exact ⟨lacks _ (by decide +kernel) hk, fun _ => followed (by decide +kernel) hk⟩

/-! ## Forms that begin with a name -/

/-- A path that ends in an `Upper`: names, each with a `.` before it but the first. -/
def UpperPath (u : List Symbol) : Prop :=
  ∃ ts : List Term, (∀ t ∈ ts, t = .lower ∨ t = .upper)
    ∧ u = ts.flatMap (fun t => [.term t, tok .dot]) ++ [.term .upper]

theorem UpperPath.cons {t : Term} (ht : t = .lower ∨ t = .upper) {u : List Symbol}
    (h : UpperPath u) : UpperPath (.term t :: tok .dot :: u) := by
  obtain ⟨ts, hts, rfl⟩ := h
  exact ⟨t :: ts, by simpa [ht] using hts, by simp⟩

/-- How far a path has been read: nothing, a `lower`, an `Upper`, the `.` after either, a `Self`
alone, or something that is no path, begun with a name or not. -/
inductive PathState where
  | start | lower | upper | dot | self | past | other
  deriving DecidableEq

def PathState.step : PathState → Symbol → PathState
  | .start, .term .lower | .dot, .term .lower => .lower
  | .start, .term .upper | .dot, .term .upper => .upper
  | .start, .term (.keyword .Self) => .self
  | .start, _ | .other, _ => .other
  | .lower, .term (.punct .dot) | .upper, .term (.punct .dot) => .dot
  | _, _ => .past

theorem PathState.step_other {st : PathState} {s : Symbol}
    (h : s ∉ [.term .lower, .term .upper, tok .dot, word .Self]) :
    st.step s = if st = .start ∨ st = .other then .other else .past := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, tok, word] at h
  cases st <;> unfold PathState.step <;> split <;> simp_all

/-- What `u` is, when reading it from the state `st` ends in `goal`. -/
def PathReads (goal st : PathState) (u : List Symbol) : Prop :=
  match goal, st with
  | .upper, .start | .upper, .dot => UpperPath u
  | .upper, .lower => ∃ v, u = tok .dot :: v ∧ UpperPath v
  | .upper, .upper => u = [] ∨ ∃ v, u = tok .dot :: v ∧ UpperPath v
  | .self, .start => u = [word .Self]
  | .self, .self => u = []
  | .other, .start => u.head? ∉ [some (.term .lower), some (.term .upper), some (word .Self)]
  | .other, .other => True
  | _, _ => False

theorem path_reads (goal : PathState) (hg : goal ∈ [PathState.upper, .self, .other]) :
    ∀ (u : List Symbol) (st : PathState), u.foldl PathState.step st = goal →
      PathReads goal st u := by
  intro u
  induction u with
  | nil =>
    rintro st rfl
    simp only [List.foldl_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [PathReads]
  | cons s u ih =>
    intro st h
    have hn := ih _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    by_cases hs : s ∈ [.term .lower, .term .upper, tok .dot, word .Self]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hg with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;> cases st <;>
        simp only [PathState.step, PathReads, tok, word] at hn ⊢ <;> first
        | exact hn.elim
        | (obtain ⟨v, rfl, hv⟩ := hn; exact hv.cons (.inl rfl))
        | (rcases hn with rfl | ⟨v, rfl, hv⟩
           · exact ⟨[], by simp, rfl⟩
           · exact hv.cons (.inr rfl))
        | exact ⟨_, rfl, hn⟩
        | exact .inr ⟨_, rfl, hn⟩
        | simp_all
    · rw [PathState.step_other hs] at hn
      rcases hg with rfl | rfl | rfl <;> cases st <;> simp [PathReads] at hn ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.2⟩

def pathWatch : Watch PathState where
  start := .start
  step := PathState.step
  fine r b := !r.heads.contains (tok .lbrace) || decide (b ∈ [PathState.upper, .self, .other])

/-- Only a path of names that ends in an `Upper`, or `Self`, comes before the `{` of a struct
literal (syntax.expression-paths, expressions.struct-literals): that is all there is before a `{` in
an expression, unless it is one of the forms that begin with `match`, `handler` or `comptime`, whose
braces hold arms or functions. So none follows a call, an index, or a name after either. -/
theorem struct_literal (hk : Occurs (.postfix h) k x) {u v : List Symbol}
    (hs : k.syms = u ++ tok .lbrace :: v) :
    h = false ∧ (u = [word .Self] ∨ UpperPath u
      ∨ u.head? ∈ [some (word .match), some (word .handler), some (word .comptime)]) := by
  cases h with
  | true => exact absurd (by simp [hs]) (lacks (tok .lbrace) (by decide +kernel) hk)
  | false =>
    refine ⟨rfl, ?_⟩
    obtain ⟨q, _, hf, hg⟩ := Watch.place (w := pathWatch) (by decide +kernel) hk hs
    have hb := Point.mem_heads hg
    simp only [pathWatch, List.contains_eq_mem, hb, decide_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf
    · exact .inr (.inl (path_reads .upper (by simp) u .start hf))
    · exact .inl (path_reads .self (by simp) u .start hf)
    · have hn := path_reads .other (by simp) u .start hf
      obtain ⟨s, w, r, hw, hr, hq⟩ := by_head (q := fun s r => s ≠ tok .lbrace
        && (decide (some s ∈ [some (.term .lower), some (.term .upper), some (word .Self),
          some (word .match), some (word .handler), some (word .comptime)])
          || r.every (· ≠ tok .lbrace))) (by decide +kernel) hk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
      rw [hs] at hw
      cases u with
      | nil => exact absurd (List.cons.inj hw).1.symm hq.1
      | cons a u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        have := hq.2.resolve_right fun hn => by
          simpa using Rx.every_spec hr hn (tok .lbrace) (by simp)
        simp only [PathReads, List.head?_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or] at hn this ⊢
        exact .inr (.inr (by simpa [hn] using this))

/-- The `.` that starts a key path is a primary, before a field, a tuple's field or a method's name,
and the rest is built on it as fields, calls and indexes (syntax.key-paths, expressions.key-paths).

Missing from expressions.key-paths: that `K` means `|x| xK`, and where a key path is allowed. -/
theorem key_path {w : List Symbol} : (production (.postfix h)).Gen (tok .dot :: w)
    ↔ ∃ s v, w = s :: v ∧ (s = .term .lower ∨ s = .term .int)
      ∧ (Side.many [Side.suffix]).Gen v := by
  have ha : ∀ h, Rx.after (tok .dot) (production (.postfix h))
      = [.seq (Side.any [Side.t .lower, Side.t .int]) (Side.many [Side.suffix])] := by
    decide +kernel
  rw [Rx.gen_cons, ha]
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · intro hw
    cases hw with
    | seq h₁ h₂ =>
      cases h₁ with
      | left h => cases h; exact ⟨_, _, rfl, .inl rfl, h₂⟩
      | right h => cases h; exact ⟨_, _, rfl, .inr rfl, h₂⟩
  · rintro ⟨s, v, rfl, rfl | rfl, hv⟩
    · exact .seq (u := [_]) (.left (.sym _)) hv
    · exact .seq (u := [_]) (.right (.sym _)) hv

/-- `?` is always a hole, whatever comes after it, and what does is built on it: `?.len()` is a call
of the field `len` of a hole (syntax.holes-before-dots, types.hole-before-dot).

Missing from types.hole-before-dot: what such a hole reports. -/
theorem hole {w : List Symbol} : (production (.postfix h)).Gen (tok .question :: w)
    ↔ (Side.many [Side.suffix]).Gen w := by
  have ha : ∀ h, Rx.after (tok .question) (production (.postfix h))
      = [Side.many [Side.suffix]] := by decide +kernel
  rw [Rx.gen_cons, ha]
  simp

/-- A use of a macro is a primary, and its trailing block comes right after its group
(syntax.macro-uses). In a head, a pattern and a type, a use has none. -/
theorem trailing_block (hk : Occurs n k x) (hb : node .brace ∈ k.syms) :
    n ∈ [Name.postfix false, .paren, .bracket, .brace]
      ∧ (n = .postfix false → Preceded (· ∈ [some (node .paren), some (node .bracket)])
        (· = node .brace) k.syms) := by
  have hc := all_names (q := fun n => decide (n ∈ [Name.postfix false, .paren, .bracket, .brace])
    || (production n).every (· ≠ node .brace)) (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.resolve_right fun hn => lacks _ hn hk hb, ?_⟩
  rintro rfl
  exact preceded (by decide +kernel) hk

/-- `await` is only a member's name, after a `.`, and the handlers of a `with` are heads
(syntax.effect-forms). -/
theorem effect_forms (hk : Occurs n k x) :
    Preceded (· = some (tok .dot)) (· = word .await) k.syms
      ∧ Followed (· = word .with) (· = some (exprNode true)) k.syms := by
  have hc := all_names (q := fun n => prevIs (· = some (tok .dot)) (· = word .await) n
    && nextIs (· = word .with) (· = some (exprNode true)) n) (by decide +kernel) n
  simp only [Bool.and_eq_true] at hc
  exact ⟨preceded hc.1 hk, followed hc.2 hk⟩

/-! ## `if` and its annotations -/

/-- `comptime` stands only before an `if`, a `match` or a `for`, and what follows the `else` of an
`if` is a block or an `if` (syntax.staging-annotations). -/
theorem staging_annotations (hk : Occurs n k x) :
    Followed (· = word .comptime) (· ∈ [some (node .if), some (word .match), some (word .for)])
      k.syms := by
  exact followed (all_names (by decide +kernel) n) hk

/-- An `else` right after the block of an `if` belongs to that `if`, and a block or an `if` follows
it (syntax.else-attachment, expressions.else-after-if). The token after an `if` that has none is
no `else`. -/
theorem else_of_if (hk : Occurs .if k x) :
    Preceded (· = some (node .block)) (· = word .else) k.syms
      ∧ Followed (· = word .else) (· ∈ [some (node .block), some (node .if)]) k.syms
      ∧ (word .else ∉ k.syms → ∀ a, x = some a → a.class_ ≠ .keyword .else) := by
  refine ⟨preceded (by decide +kernel) hk, followed (by decide +kernel) hk, ?_⟩
  rintro he a rfl
  have := without_token (t := .keyword .else) [word .else] (by decide +kernel) hk (by simp [he])
  simpa [Term.classes] using this

/-- A bound test is the whole condition of an `if` (syntax.bound-tests): its `Upper` is right after
the `if`, a `:` and bounds follow it, and the bounds end at the block. No other production has one.
-/
theorem bound_tests (hk : Occurs n k x) (hu : .term .upperColon ∈ k.syms) :
    n = .if ∧ [word .if, .term .upperColon, tok .colon, node .bound] <+: k.syms
      ∧ Followed (· = node .bound) (· ∈ [some (tok .plus), some (node .block)]) k.syms := by
  have hc := all_names (q := fun n => n = .if || (production n).every (· ≠ .term .upperColon))
    (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain rfl := hc.resolve_right fun hn => lacks _ hn hk hu
  obtain ⟨u, v, hs⟩ := List.append_of_mem hu
  have h₁ := comes_after (s := .term .upperColon) (l := [tok .colon, node .bound])
    (by decide +kernel) hk hs
  have h₂ := preceded (p := (· = some (word .if))) (q := (· = .term .upperColon))
    (by decide +kernel) hk _ _ _ hs (by simp)
  obtain ⟨u, rfl⟩ : ∃ u', u = u' ++ [word .if] := by
    rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
    · simp at h₂
    · exact ⟨u, by simpa using h₂⟩
  have h₃ := preceded (p := (· = none)) (q := (· = word .if)) (by decide +kernel) hk u
    (word .if) (.term .upperColon :: v) (by simp [hs]) (by simp)
  obtain rfl : u = [] := by simpa using h₃
  obtain ⟨z, rfl⟩ := h₁
  exact ⟨rfl, ⟨z, by simp [hs]⟩, followed (by decide +kernel) hk⟩

/-- The pattern of an `if let` ends at the first `=` after it, since a pattern holds none, and no
separator can stand before the `=` or the block (syntax.if-let-heads). -/
theorem if_let :
    (∀ n ∈ [Name.pattern, .alt, .fieldPattern], ∀ {k x}, Occurs n k x → tok .eq ∉ k.syms)
      ∧ ∀ {k x}, Occurs .if k x → .term .sep ∉ k.syms
        ∧ Followed (· = word .let) (· = some (node .pattern)) k.syms
        ∧ Followed (· = node .pattern) (· = some (tok .eq)) k.syms
        ∧ Followed (· = exprNode true) (· = some (node .block)) k.syms := by
  refine ⟨fun n hn k x hk => ?_, fun hk => ⟨lacks _ (by decide +kernel) hk,
    followed (by decide +kernel) hk, followed (by decide +kernel) hk,
    followed (by decide +kernel) hk⟩⟩
  have hc : [Name.pattern, .alt, .fieldPattern].all fun n =>
      (production n).every (· ≠ tok .eq) := by decide +kernel
  exact lacks _ (List.all_eq_true.1 hc n hn) hk

/-! ## Operands -/

/-- A closure's parameter marked `inout` is a name, never another pattern
(syntax.closure-parameters). -/
theorem closure_inout (hk : Occurs (.unary h) k x) :
    Followed (· = word .inout) (· = some (.term .lower)) k.syms := by
  cases h <;> exact followed (by decide +kernel) hk

/-- At the start of an operand, `|` and `||` begin a closure, and after an operand they are
operators (expressions.bar-token). In a pattern and in a type's variants, `|` separates
alternatives. -/
theorem bar_token (hk : Occurs n k x) :
    (tok .pipe ∈ k.syms → n ∈ [Name.unary false, .unary true, .expr .bitOr false, .expr .bitOr true,
      .pattern, .typeDecl])
      ∧ (n = .unary h → (tok .pipe ∈ k.syms → k.syms.head? = some (tok .pipe))
        ∧ Preceded (· = none) (· = tok .pipePipe) k.syms)
      ∧ (n = .expr .bitOr h → Preceded (· = some (node (.expr .bitXor h))) (· = tok .pipe) k.syms)
      ∧ (n = .expr .or h → Preceded (· = some (node (.expr .and h))) (· = tok .pipePipe) k.syms)
      := by
  have hc := all_names (q := fun n => decide (n ∈ [Name.unary false, .unary true,
    .expr .bitOr false, .expr .bitOr true, .pattern, .typeDecl])
    || (production n).every (· ≠ tok .pipe)) (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hs => hc.resolve_right fun hn => lacks _ hn hk hs, ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨fun hp => ?_, by cases h <;> exact preceded (by decide +kernel) hk⟩
    obtain ⟨s, v, r, hs, hv, hq⟩ := by_head
      (q := fun s r => s = tok .pipe || r.every (· ≠ tok .pipe)) (by cases h <;> decide +kernel) hk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with rfl | hq
    · simp [hs]
    · rw [hs] at hp
      rcases List.mem_cons.1 hp with e | hp
      · simp [hs, ← e]
      · simpa using Rx.every_spec hv hq _ hp
  · rintro rfl
    cases h <;> exact preceded (by decide +kernel) hk
  · rintro rfl
    cases h <;> exact preceded (by decide +kernel) hk

/-- A `catch` belongs to the innermost `try` whose operand is still open
(syntax.catch-attachment, expressions.catch-attachment): the token after a `try` that has no `catch`
is none. A `try` in parentheses is a node inside them, so a `catch` after the `)` is not its own. -/
theorem catch_of_try {a : Seen} (hk : Occurs (.unary h) k (some a)) (ht : word .try ∈ k.syms)
    (hc : word .catch ∉ k.syms) : a.class_ ≠ .keyword .catch := by
  have := not_next_token (c := (· = word .try)) (p := (· = word .catch)) (t := .keyword .catch)
    (by cases h <;> decide +kernel) hk ⟨_, ht, by simp⟩
    (fun s hm => decide_eq_false fun e : s = word .catch => hc (e ▸ hm))
  simpa [Term.classes] using this

/-- `return` takes an operand whenever the next token can start one, and in a head no `{` can.
`break`, `continue` and a `return` without one are complete (syntax.longest-operands). `longest`
says that an operand extends as far as it can. -/
theorem return_operand {a : Seen} (hk : Occurs (.unary h) k (some a))
    (hr : k.syms = [word .return]) :
    (grammar.begins (exprNode h)).testBit a.index = false := by
  exact not_next (c := (· = word .return)) (p := (· = exprNode h))
    (by cases h <;> decide +kernel) hk (by simp [hr]) (by simp [hr, word, node])

/-! ## Ranges -/

/-- `..=`, and `..` after an expression, are only between the two heads of a `for`'s iterable
(syntax.range-precedence, expressions.ranges). So a range is no value, and since each side is a
whole expression, `..` binds more loosely than every operator. -/
theorem ranges (hk : Occurs n k x) :
    (tok .dotDotEq ∈ k.syms → n = .iterable)
      ∧ (∀ u v, ∀ l h, k.syms = u ++ node (.expr l h) :: tok .dotDot :: v → n = .iterable)
      ∧ (n = .iterable → k.syms ∈ [[exprNode true], [exprNode true, tok .dotDot, exprNode true],
        [exprNode true, tok .dotDotEq, exprNode true]]) := by
  have hc := all_names (q := fun n => n = .iterable || ((production n).every (· ≠ tok .dotDotEq)
    && nextIs (fun s => match s with | .node (.expr _ _) => true | _ => false)
      (· ≠ some (tok .dotDot)) n)) (by decide +kernel) n
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hs => hc.resolve_right fun hn => lacks _ hn.1 hk hs, fun u v l h hs =>
    hc.resolve_right fun hn => ?_, ?_⟩
  · simpa using followed hn.2 hk _ _ _ hs rfl
  · rintro rfl
    simpa using of_words (q := (· ∈ [[exprNode true], [exprNode true, tok .dotDot, exprNode true],
      [exprNode true, tok .dotDotEq, exprNode true]])) (by decide +kernel) hk

/-! ## Lists -/

/-- The brackets that close a list. -/
def closers : List Symbol := [tok .rparen, tok .rbracket, tok .rbrace, .term .close]

/-- At each point of a production where a comma can come as well as a closing bracket, the bracket
can come after the comma, and leave all that it left. -/
def commaWatch : Watch Unit where
  start := ()
  step _ _ := ()
  fine r _ := closers.all fun c => !r.heads.contains (tok .comma) || !r.heads.contains c
    || (r.next c).all ((r.next (tok .comma)).next c).contains

theorem commas_checked : Name.all.all commaWatch.check := by decide +kernel

/-- Every comma-separated list may end with a comma (expressions.trailing-commas): in every
production, where a comma can come as well as the bracket that closes the list, the bracket can come
after the comma too, and all that could follow it still can. -/
theorem trailing_comma {c : Symbol} (hc : c ∈ closers) {u v v' : List Symbol}
    (hl : (production n).Gen (u ++ c :: v)) (hm : (production n).Gen (u ++ tok .comma :: v')) :
    (production n).Gen (u ++ tok .comma :: c :: v) := by
  have hg := gen_pointAfter.1 ⟨_, List.mem_singleton_self _, hl⟩
  have hf := Watch.check_at (all_names commas_checked n)
    (Watch.at_pointAfter (w := commaWatch) .start ⟨_, List.mem_singleton_self _, hl⟩)
  have hf := List.all_eq_true.1 hf c hc
  have hm := Point.mem_heads (gen_pointAfter.1 ⟨_, List.mem_singleton_self _, hm⟩)
  simp only [List.contains_eq_mem, Point.mem_heads hg, hm, decide_true, Bool.not_true,
    Bool.false_or, List.all_eq_true, decide_eq_true_eq] at hf
  obtain ⟨r, hr, hv⟩ := Point.gen_cons.1 hg
  have := gen_pointAfter.2 (Point.gen_cons.2 (Point.gen_cons.2 ⟨r, hf r hr, hv⟩))
  obtain ⟨r, hr, hv⟩ := this
  rw [List.mem_singleton.1 hr] at hv
  exact hv

end Stilt.Grammar
