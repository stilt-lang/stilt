import Stilt.Analysis.Agree.Straight
import Stilt.Analysis.Middles

/-!
# The middle of a search

The release run meets the bounds that `midRes` gives `a + (b - a) / c` and `(a + b) / 2`
(facts.relative-bounds, `agree_midRes`). It rests on what an expression of a linear form reaches:
the state it started from, and the value of its term there plus its number (`linear_reaches`).
-/

namespace Stilt

variable {D : Decls} {w : WriteBack}

local notation "M" => Copy.memoryWith w

theorem eval_marked_reaches {n : Nat} {f : Form} {e : Expr} {s s' : Copy.State} {v : Value}
    (h : (eval D M n (.form f e) s).Reaches v s') : ∃ m, (eval D M m e s).Reaches v s' := by
  cases n with
  | zero => cases h
  | succ m => exact ⟨m, h⟩

/-- An arithmetic operation, marked or not, evaluates its operands one after the other and gives
what it computes. -/
theorem arith_reaches {o : Arith} : ∀ {e a b : Expr}, e.arith? o = some (a, b) →
    ∀ {n : Nat} {s s' : Copy.State} {v : Value}, (eval D M n e s).Reaches v s' →
      ∃ (k : IntTy) (m : Nat) (s₁ : Copy.State) (x y r : Int), (eval D M m a s).Reaches (.int x) s₁ ∧ (eval D M m b s₁).Reaches (.int y) s' ∧
        k.arith o x y = .ok r ∧ v = .int r := by
  intro e a b h n s s' v hr
  unfold Expr.arith? at h
  split at h
  · rename_i o' k a' b'
    split at h
    · rename_i ho
      cases h
      subst ho
      obtain ⟨m, vs, hl, ha⟩ := eval_op_reaches hr (fun _ h => by cases h)
      obtain ⟨u, s₁, x, h₁, h₂, rfl⟩ := Eval.list_pair_reaches hl
      obtain ⟨p, q, r, rfl, rfl, hk, rfl⟩ := arith_apply ha
      exact ⟨k, m, s₁, p, q, r, h₁, h₂, hk, rfl⟩
    · cases h
  · obtain ⟨m, hr⟩ := eval_marked_reaches hr
    exact arith_reaches h hr
  · cases h
termination_by e => e

/-- An expression of a linear form leaves the state as it was and gives its term's value there plus
its number (facts.linear-forms). -/
theorem linear_reaches : ∀ {e : Expr} {t : Term} {c : Int}, e.linear = some (t, c) →
    ∀ {n : Nat} {s s' : Copy.State} {v : Value}, (eval D M n e s).Reaches v s' →
      s' = s ∧ ∀ st u, v.intOr = s.1.nu st u t + c := by
  intro e t c h n s s' v hr
  unfold Expr.linear at h
  split at h
  · cases h
    obtain ⟨rfl, hl⟩ := eval_var_reaches hr
    exact ⟨rfl, fun _ _ => by simp [Copy.Frame.nu, hl]⟩
  · cases h
    obtain ⟨rfl, rfl⟩ := eval_int_reaches hr
    exact ⟨rfl, fun _ _ => by simp [Copy.Frame.nu, Value.intOr]⟩
  · cases h
    obtain ⟨m, vs, hl, ha⟩ := eval_op_reaches hr (fun _ h => by cases h)
    obtain ⟨u, h₁, rfl⟩ := Eval.list_single_reaches hl
    obtain ⟨rfl, hx⟩ := eval_var_reaches h₁
    refine ⟨rfl, fun _ _ => ?_⟩
    obtain ⟨xs, rfl, rfl⟩ := len_apply ha
    simp [Copy.Frame.nu, hx, Value.lenOr, Value.intOr]
  · obtain ⟨m, vs, hl, ha⟩ := eval_op_reaches hr (fun _ h => by cases h)
    obtain ⟨u, h₁, rfl⟩ := Eval.list_single_reaches hl
    obtain ⟨a, rfl, rfl⟩ := convert_apply ha
    exact linear_reaches h h₁
  · rename_i k e' c'
    obtain ⟨⟨t', d⟩, hl', he⟩ := Option.map_eq_some_iff.1 h
    cases he
    obtain ⟨_, m, s₁, x, y, r, h₁, h₂, hk, rfl⟩ := arith_reaches (o := .add) (a := e') (b := .int c')
      (by simp [Expr.arith?]) hr
    obtain ⟨rfl, hx⟩ := linear_reaches hl' h₁
    obtain ⟨hy, rfl⟩ := eval_int_reaches h₂
    cases hy
    obtain ⟨rfl, -⟩ := IntTy.check_ok hk
    refine ⟨rfl, fun st u => ?_⟩
    have := hx st u
    simp only [Value.intOr] at this ⊢
    omega
  · rename_i k e' c'
    obtain ⟨⟨t', d⟩, hl', he⟩ := Option.map_eq_some_iff.1 h
    cases he
    obtain ⟨_, m, s₁, x, y, r, h₁, h₂, hk, rfl⟩ := arith_reaches (o := .sub) (a := e') (b := .int c')
      (by simp [Expr.arith?]) hr
    obtain ⟨rfl, hx⟩ := linear_reaches hl' h₁
    obtain ⟨hy, rfl⟩ := eval_int_reaches h₂
    cases hy
    obtain ⟨rfl, -⟩ := IntTy.check_ok hk
    refine ⟨rfl, fun st u => ?_⟩
    have := hx st u
    simp only [Value.intOr] at this ⊢
    omega
  · obtain ⟨m, hr⟩ := eval_marked_reaches hr
    exact linear_reaches h hr
  · cases h
termination_by e => e

/-- A quotient that a type holds, by a literal that isn't zero, is the exact one. -/
theorem IntTy.div_ok {k : IntTy} {x y r : Int} (h : k.arith .div x y = .ok r) : r = x.tdiv y := by
  simp only [IntTy.arith, IntTy.within] at h
  split at h
  · split at h
    · cases h
    · exact (IntTy.check_ok h).1
  · cases h

/-- The middle of `a` and `b`, which a literal at least 2 divides, lies between them, and below `b`
when `a` does. -/
theorem half_between {x c : Int} (hx : 0 ≤ x) (hc : 2 ≤ c) :
    0 ≤ x.tdiv c ∧ 2 * x.tdiv c ≤ x := by
  rw [Int.tdiv_eq_ediv_of_nonneg hx]
  have h₁ := Int.ediv_nonneg hx (show 0 ≤ c by omega)
  have h₂ := Int.ediv_mul_le x (b := c) (by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left hc h₁
  omega

/-- What `middleOf` reads off an operation: where `a ≤ b` for the two linear forms, and `a` is at
least 0 when the operation is `(a + b) / 2`, its value lies between them, strictly below `b` when
`a` does, and its evaluation leaves the state as it was. -/
theorem middleOf_reaches {o : Op} {es : List Expr} {t u : Term} {c k : Int} {half : Bool}
    (h : middleOf o es = some ((t, c), (u, k), half)) {n : Nat} {s s' : Copy.State} {v : Value}
    (hr : (eval D M n (.op o es) s).Reaches v s') :
    s' = s ∧ ∀ (st : List Value) (x : Value),
      let a := s.1.nu st x t + c
      let b := s.1.nu st x u + k
      a ≤ b → (half = true → 0 ≤ a) → a ≤ v.intOr ∧ v.intOr ≤ b ∧ (a < b → v.intOr < b) := by
  unfold middleOf at h
  split at h
  · rename_i kt e
    split at h
    · rename_i a b hs
      split at h
      · rename_i la lb ha hb
        cases h
        obtain ⟨_, m, s₁, x, y, r, h₁, h₂, hk, rfl⟩ :=
          arith_reaches (o := .div) (a := e) (b := .int 2) (by simp [Expr.arith?]) hr
        obtain ⟨_, m', s₂, p, q, r', h₃, h₄, hk', he⟩ := arith_reaches hs h₁
        obtain ⟨rfl, hp⟩ := linear_reaches ha h₃
        obtain ⟨rfl, hq⟩ := linear_reaches hb h₄
        obtain ⟨hy, rfl⟩ := eval_int_reaches h₂
        cases hy; cases he
        obtain ⟨rfl, -⟩ := IntTy.check_ok hk'
        obtain rfl := IntTy.div_ok hk
        refine ⟨rfl, fun st z => ?_⟩
        have h₅ := hp st z; have h₆ := hq st z
        simp only [Value.intOr] at h₅ h₆ ⊢
        intro hab h0
        have h0 := h0 trivial
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
        omega
      · cases h
    · cases h
  · rename_i kt a e
    split at h
    · rename_i e' c' hd
      split at h
      · rename_i b a' hs
        split at h
        · rename_i la lb la' ha hb ha'
          split at h
          · rename_i hc
            obtain ⟨hc, rfl⟩ := hc
            cases h
            obtain ⟨_, m, s₁, x, y, r, h₁, h₂, hk, rfl⟩ :=
              arith_reaches (o := .add) (a := a) (b := e) (by simp [Expr.arith?]) hr
            obtain ⟨_, m', s₂, p, q, r', h₃, h₄, hk', he⟩ := arith_reaches hd h₂
            obtain ⟨_, m'', s₃, p', q', r'', h₅, h₆, hk'', he'⟩ := arith_reaches hs h₃
            obtain ⟨rfl, hx⟩ := linear_reaches ha h₁
            obtain ⟨rfl, hp⟩ := linear_reaches hb h₅
            obtain ⟨rfl, hq⟩ := linear_reaches ha' h₆
            obtain ⟨hy, rfl⟩ := eval_int_reaches h₄
            cases hy; cases he; cases he'
            obtain ⟨rfl, -⟩ := IntTy.check_ok hk
            obtain ⟨rfl, -⟩ := IntTy.check_ok hk''
            obtain rfl := IntTy.div_ok hk'
            refine ⟨rfl, fun st z => ?_⟩
            have h₇ := hx st z; have h₈ := hp st z; have h₉ := hq st z
            simp only [Value.intOr] at h₇ h₈ h₉ ⊢
            intro hab _
            have := half_between (x := p' - q') (by omega) hc
            omega
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The bounds of a middle hold of the value that the operation gives. -/
theorem middleBounds_holds {F : Facts} {fr : Copy.Frame} {st : List Value} {v : Value}
    {t u : Term} {c k : Int} {half : Bool} (hF : F.Holds (fr.nu st .unit))
    (ht : fr.nu st v t = fr.nu st .unit t) (hu : fr.nu st v u = fr.nu st .unit u)
    (h : fr.nu st .unit t + c ≤ fr.nu st .unit u + k → (half = true → 0 ≤ fr.nu st .unit t + c) →
      fr.nu st .unit t + c ≤ v.intOr ∧ v.intOr ≤ fr.nu st .unit u + k ∧
        (fr.nu st .unit t + c < fr.nu st .unit u + k → v.intOr < fr.nu st .unit u + k)) :
    ∀ d ∈ middleBounds F ((t, c), (u, k), half), d.Holds (fr.nu st v) := by
  intro d hd
  simp only [middleBounds] at hd
  split at hd
  · rename_i m hm
    split at hd
    · rename_i hc
      have h₁ := hF.bound hm
      obtain ⟨h₂, h₃, h₄⟩ := h (by omega) fun hh => by
        obtain ⟨z, hz, hzc⟩ := (Option.any_eq_true _ _).1 (hc.2 hh)
        have := hF.bound hz
        simp only [decide_eq_true_eq] at hzc
        rw [Copy.Frame.nu_zero] at this
        omega
      have hres : fr.nu st v .res = v.intOr := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp only [Diff.Holds, hres, ht, hu]
      · omega
      · split
        · have := h₄ (by omega); omega
        · omega
    · cases hd
  · cases hd

/-- The term of a linear form isn't the value of the expression under way. -/
theorem linear_term {e : Expr} : ∀ {t : Term} {c : Int}, e.linear = some (t, c) →
    ∀ (fr : Copy.Frame) (st : List Value) (v : Value), fr.nu st v t = fr.nu st .unit t := by
  intro t c h fr st v
  unfold Expr.linear at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · exact linear_term h fr st v
  · obtain ⟨⟨t', d⟩, hl', he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact linear_term hl' fr st v
  · obtain ⟨⟨t', d⟩, hl', he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact linear_term hl' fr st v
  · exact linear_term h fr st v
  · cases h
termination_by e

theorem middleOf_terms {o : Op} {es : List Expr} {t u : Term} {c k : Int} {half : Bool}
    (h : middleOf o es = some ((t, c), (u, k), half)) (fr : Copy.Frame) (st : List Value)
    (v : Value) : fr.nu st v t = fr.nu st .unit t ∧ fr.nu st v u = fr.nu st .unit u := by
  unfold middleOf at h
  repeat' split at h
  all_goals first
    | cases h; exact ⟨linear_term (by assumption) fr st v, linear_term (by assumption) fr st v⟩
    | cases h

/-- What an operation gives with the bounds of a middle: they hold too (facts.relative-bounds). -/
theorem agree_midRes {n : Nat} {L : Bool} {F : Facts} {o : Op} {es : List Expr} {r : Res}
    {st : List Value} {s : Copy.State} {m' : Eval Copy.State Value}
    (hF : F.Holds (s.1.nu st .unit)) (h : r.Agrees st m' (eval D M (n + 1) (.op o es)) s) :
    (midRes L F o es r).Agrees st m' (eval D M (n + 1) (.op o es)) s := by
  unfold midRes
  split
  · rename_i m hm
    obtain ⟨⟨t, c⟩, ⟨u, k⟩, half⟩ := m
    refine h.withReach.mono ?_ (fun _ h => h) (fun _ h => h)
    rintro v s' ⟨hd, hr⟩
    obtain ⟨rfl, hb⟩ := middleOf_reaches hm hr
    have ht := middleOf_terms hm s'.1 st v
    have hds := middleBounds_holds (v := v) (hF.close rfl) ht.1 ht.2 (hb st .unit)
    exact ⟨(hd.1.insertAll hds).tidy rfl L, fun e => ((hd.2.1 e).insertAll hds).tidy rfl L,
      fun e => ((hd.2.2 e).insertAll hds).tidy rfl L⟩
  · exact h

end Stilt
