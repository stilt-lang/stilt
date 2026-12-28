import Stilt.Grammar.Rules.Tokens

/-!
# The rules of types and patterns

What the chapter says of types, rows and patterns beside their productions, as theorems about every
program's tree. `Stilt.Grammar.DeclExamples` has texts that each rejects.
-/

namespace Stilt.Grammar

open Stilt.Lexical

variable {n : Name} {k : Trees} {x : Option Seen}

/-! ## Types -/

/-- A `lower` type takes no type arguments (syntax.lowercase-types): a `lower` in a type ends it, or
goes on as a path or a use of a macro, and a `<` comes only after an `Upper` or `Self`. -/
theorem lower_type (h : Occurs .type k x) :
    Followed (· = .term .lower) (· ∈ [none, some (tok .dot), some (tok .bang)]) k.syms
      ∧ Preceded (· ∈ [some (.term .upper), some (word .Self)]) (· = tok .lt) k.syms :=
  ⟨followed (by decide +kernel) h, preceded (by decide +kernel) h⟩

/-- A value argument is never computed (syntax.value-arguments): a type holds no expression, a
number or a boolean in it is a whole argument, and so is a type, which one of these tokens follows.
A `-` is a number's. -/
theorem value_arguments (h : Occurs .type k x) :
    (∀ l hd, node (.expr l hd) ∉ k.syms)
      ∧ Followed (· ∈ [.term .int, word .true, word .false])
        (· ∈ [some (tok .comma), some (.term .close)]) k.syms
      ∧ Followed (· = node .type) (· ∈ [none, some (tok .comma), some (.term .close),
        some (tok .rparen), some (tok .slash)]) k.syms
      ∧ Followed (· = tok .minus) (· = some (.term .int)) k.syms := by
  refine ⟨fun l hd hs => ?_, followed (by decide +kernel) h, followed (by decide +kernel) h,
    followed (by decide +kernel) h⟩
  have := every (q := fun s => match s with | .node (.expr _ _) => false | _ => true)
    (by decide +kernel) h _ hs
  simp [node] at this

/-- `..` in a type opens a record, after a comma and before its `}`, or spreads a pack among a
tuple's elements (syntax.record-types-and-spreads). In a function type, it is before a type
parameter of its generics or the type of a parameter. -/
theorem type_rests :
    (∀ {k x}, Occurs .type k x →
      Followed (· = tok .dotDot) (· ∈ [some (tok .rbrace), some (node .type)]) k.syms
        ∧ Preceded (· ∈ [some (tok .comma), some (tok .lparen)]) (· = tok .dotDot) k.syms)
      ∧ ∀ {k x}, Occurs .fnType k x →
        Followed (· = tok .dotDot) (· ∈ [some (.term .upper), some (node .type)]) k.syms :=
  ⟨fun h => ⟨followed (by decide +kernel) h, preceded (by decide +kernel) h⟩,
    followed (by decide +kernel)⟩

/-- A `/` gives its row to the innermost function type or handler type that has none yet
(syntax.rows): the token after one that ends without a row is no `/`. A function type's row is
before its limits, so one that has its limits has had its chance of a row. -/
theorem innermost_row {a : Seen} :
    (∀ {k}, Occurs .fnType k (some a) → tok .slash ∉ k.syms → .term .withoutBrace ∉ k.syms →
      a.class_ ≠ .punct .slash)
      ∧ ∀ {k}, Occurs .type k (some a) → word .handler ∈ k.syms → tok .slash ∉ k.syms →
        a.class_ ≠ .punct .slash := by
  refine ⟨fun h hs hw => ?_, fun h hk hs => ?_⟩
  · have := without_token (t := .punct .slash) [tok .slash, .term .withoutBrace]
      (by decide +kernel) h (by simp [hs, hw])
    simpa [Term.classes] using this
  · have := not_next_token (c := (· = word .handler)) (p := (· = tok .slash)) (t := .punct .slash)
      (by decide +kernel) h ⟨_, hk, by simp⟩
      (fun s hm => decide_eq_false fun e : s = tok .slash => hs (e ▸ hm))
    simpa [Term.classes] using this

/-- A `/` in a type is one row's, which comes after it (syntax.rows). -/
theorem one_row (hn : n ∈ [Name.fnType, .type]) (h : Occurs n k x) {u v : List Symbol}
    (hs : k.syms = u ++ tok .slash :: v) : v.head? = some (node .row) ∧ tok .slash ∉ v := by
  have hc : [Name.fnType, .type].all fun n => nextIs (· = tok .slash) (· = some (node .row)) n
      && (afterWatch (· = tok .slash) (· = tok .slash)).check n := by decide +kernel
  have hc := List.all_eq_true.1 hc n hn
  simp only [Bool.and_eq_true] at hc
  exact ⟨by simpa using followed hc.1 h _ _ _ hs (by simp),
    fun hm => by simpa using never_after hc.2 h hs (by simp) _ hm⟩

/-- A `without {` gives its limits to the innermost function type that has none yet
(syntax.function-type-limits): the token after one that ends without limits is no `without` with a
`{` after it. -/
theorem innermost_limits {a : Seen} (h : Occurs .fnType k (some a))
    (hw : .term .withoutBrace ∉ k.syms) : a.class_ ≠ .withoutBrace := by
  have := without_token (t := .withoutBrace) [.term .withoutBrace] (by decide +kernel) h
    (by simp [hw])
  simpa [Term.classes] using this

/-- A function type's limits are in braces, and `unsafe` is none of them
(syntax.function-type-limits). No other production has limits written so. -/
theorem limits_in_braces (h : Occurs n k x) :
    (.term .withoutBrace ∈ k.syms → n = .fnType)
      ∧ (n = .fnType → word .unsafe ∉ k.syms
        ∧ Followed (· = .term .withoutBrace) (· = some (tok .lbrace)) k.syms) := by
  have hc := all_names (q := fun n => n = .fnType
    || (production n).every (· ≠ .term .withoutBrace)) (by decide +kernel) n
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨fun hs => hc.resolve_right fun hn => lacks _ hn h hs, ?_⟩
  rintro rfl
  exact ⟨lacks _ (by decide +kernel) h, followed (by decide +kernel) h⟩

/-! ## Patterns -/

/-- An anonymous record's pattern names a field or holds `..`, so `{}` is no pattern
(syntax.patterns): only the braces after a variant's or a record's name can be empty. -/
theorem record_pattern (h : Occurs .alt k x) {v : List Symbol} (hs : k.syms = tok .lbrace :: v) :
    v.head? = some (node .fieldPattern) ∨ v.head? = some (tok .dotDot) := by
  have hg := h.gen
  rw [hs, Rx.gen_cons] at hg
  obtain ⟨r, hr, hg⟩ := hg
  have hc : (Rx.after (tok .lbrace) (production .alt)).all fun r => !r.nullable
      && r.heads.all (· ∈ [node .fieldPattern, tok .dotDot]) := by decide +kernel
  have hc := List.all_eq_true.1 hc r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  cases v with
  | nil => rw [Rx.nullable_iff.2 hg] at hc; cases hc.1
  | cons s v => simpa using List.all_eq_true.1 hc.2 s (Rx.mem_heads hg)

/-- No other form is a pattern (patterns.no-other-forms): in a pattern there is no string with an
interpolation, no `..=`, no `@` and no operator but the `|` between alternatives and the `-` before
a number, and a list's pattern has none after its `..`. -/
theorem no_other_patterns (hn : n ∈ [Name.pattern, .alt, .fieldPattern]) (h : Occurs n k x) :
    (∀ s ∈ [.term .strHead, tok .dotDotEq, tok .atSign, tok .plus, tok .star], s ∉ k.syms)
      ∧ Followed (· = tok .minus) (· = some (.term .int)) k.syms
      ∧ ∀ u v, k.syms = u ++ tok .dotDot :: v → node .pattern ∉ v := by
  have hc : [Name.pattern, .alt, .fieldPattern].all fun n =>
      ([Sym.term Term.strHead, tok .dotDotEq, tok .atSign, tok .plus, tok .star].all fun s =>
        (production n).every (· ≠ s))
      && nextIs (· = tok .minus) (· = some (.term .int)) n
      && (afterWatch (· = tok .dotDot) (· = node .pattern)).check n := by decide +kernel
  have hc := List.all_eq_true.1 hc n hn
  simp only [Bool.and_eq_true] at hc
  exact ⟨fun s hs => lacks s (List.all_eq_true.1 hc.1.1 s hs) h, followed hc.1.2 h,
    fun u v hs hm => by simpa using never_after hc.2 h hs (by simp) _ hm⟩

end Stilt.Grammar
