import Stilt.Edits.Keeps

/-!
# A program that is edited while it runs never goes wrong

`never_stuck`: when each program in force has no errors, and each edit keeps what running code
relies on, no run gets stuck, whatever the moments of the edits. The calls under way go on with the
code that they began with, on values that they made before an edit, and call code that they were
not compiled with. A run only writes after what it has written, and it stops only where an edit starts
the program again (`Outcome`).
-/

namespace Stilt.Edits.Live

/-- The state of a run is typed in the program in force: the constants that it has read hold values
of the types that they declare. -/
def StateTy (P : Prog) (s : State) : Prop :=
  ∀ c v, s.consts.lookup c = some v → ∃ d, P.const? c = some d ∧ ValTy P v d.type

theorem StateTy.mono {P P' : Prog} (h : Keeps P P') {s : State} (hs : StateTy P s) :
    StateTy P' s := by
  intro c v hc
  obtain ⟨d, hd, hv⟩ := hs c v hc
  obtain ⟨d', hd', ht⟩ := h.consts c d hd
  exact ⟨d', hd', ht ▸ hv.mono h⟩

/-- Every program in force has no errors, and an edit from any to a later one keeps what running
code relies on. -/
structure Live.Patched (L : Live) : Prop where
  checks : ∀ t, (L.code t).Checks
  keeps : ∀ t u, t ≤ u → Keeps (L.code t) (L.code u)

/-- The state comes after another one of the run: later, and with what that one had written and
perhaps more. -/
def State.After (s s₀ : State) : Prop := s₀.now ≤ s.now ∧ s₀.out <+: s.out

theorem State.After.refl (s : State) : s.After s := ⟨Nat.le_refl _, List.prefix_rfl⟩

theorem State.After.trans {s₀ s₁ s₂ : State} (h : s₁.After s₀) (h' : s₂.After s₁) : s₂.After s₀ :=
  ⟨Nat.le_trans h.1 h'.1, h.2.trans h'.2⟩

/-- The outcome of code of the type `τ` that began in `s₀` with variables of the types `Γ`: its
value, its variables and its state have their types in the program that is in force when it ends,
or it stopped or needs more fuel. It is never stuck. -/
def Outcome (L : Live) (Γ : Ctx) (τ : Ty) (s₀ : State) : Res → Prop
  | .done v ρ s => s.After s₀ ∧ ValTy (L.code s.now) v τ ∧ EnvTy (L.code s.now) ρ Γ ∧
      StateTy (L.code s.now) s
  | .stopped s => s.After s₀ ∧ L.stop.any (· ≤ s.now)
  | .outOfFuel => True
  | .stuck => False

theorem Outcome.from {L : Live} {Γ : Ctx} {τ : Ty} {s₀ s : State} {r : Res}
    (h : Outcome L Γ τ s r) (hs : s.After s₀) : Outcome L Γ τ s₀ r := by
  cases r with
  | done => exact ⟨hs.trans h.1, h.2⟩
  | stopped => exact ⟨hs.trans h.1, h.2⟩
  | _ => exact h

theorem Outcome.bind {L : Live} {Γ Γ' : Ctx} {σ τ : Ty} {s₀ : State} {r : Res}
    {f : Val → Env → State → Res} (h : Outcome L Γ σ s₀ r)
    (hf : ∀ v ρ s, s.After s₀ → ValTy (L.code s.now) v σ → EnvTy (L.code s.now) ρ Γ →
      StateTy (L.code s.now) s → Outcome L Γ' τ s (f v ρ s)) : Outcome L Γ' τ s₀ (r.bind f) := by
  cases r with
  | done v ρ s => exact (hf v ρ s h.1 h.2.1 h.2.2.1 h.2.2.2).from h.1
  | stopped => exact h
  | outOfFuel => trivial
  | stuck => exact h

/-- Evaluation with the fuel `n` ends as `Outcome` says. -/
def SoundAt (L : Live) (n : Nat) : Prop :=
  ∀ {Γ : Ctx} {e : Expr} {τ : Ty} {ρ : Env} {s : State}, HasTy (L.code s.now) Γ e τ →
    EnvTy (L.code s.now) ρ Γ → StateTy (L.code s.now) s → Outcome L Γ τ s (eval L n ρ s e)

section

variable {L : Live} (hL : L.Patched) {n : Nat} (ih : SoundAt L n)
include hL ih

/-- A call runs the body of the program in force, whoever made the function value and whatever
program the caller's code is of. -/
theorem enter_ok {Γ : Ctx} {f v : Val} {a r : Ty} {ρ : Env} {s : State}
    (hf : ValTy (L.code s.now) f (.fn a r)) (hv : ValTy (L.code s.now) v a)
    (hρ : EnvTy (L.code s.now) ρ Γ) (hs : StateTy (L.code s.now) s) :
    Outcome L Γ r s (match f.body? (L.code s.now) v with
      | some (ρ', body) => (eval L n ρ' s body).bind fun w _ s => .done w ρ s
      | none => .stuck) := by
  obtain ⟨ρ', body, Γ', hb, hρ', ht⟩ := hf.body (hL.checks _) hv
  rw [hb]
  exact Outcome.bind (ih ht hρ' hs) fun w _ s' h' hw _ hs' =>
    ⟨.refl _, hw, hρ.mono (hL.keeps _ _ h'.1), hs'⟩

/-- Two operands, from left to right. -/
theorem both_ok {Γ : Ctx} {a b : Expr} {σ σ' τ : Ty} {ρ : Env} {s : State}
    {f : Val → Val → Env → State → Res} (ha : HasTy (L.code s.now) Γ a σ)
    (hb : HasTy (L.code s.now) Γ b σ') (hρ : EnvTy (L.code s.now) ρ Γ)
    (hs : StateTy (L.code s.now) s)
    (hf : ∀ v w ρ s, ValTy (L.code s.now) v σ → ValTy (L.code s.now) w σ' →
      EnvTy (L.code s.now) ρ Γ → StateTy (L.code s.now) s → Outcome L Γ τ s (f v w ρ s)) :
    Outcome L Γ τ s ((eval L n ρ s a).bind fun v ρ s => (eval L n ρ s b).bind fun w ρ s =>
      f v w ρ s) :=
  Outcome.bind (ih ha hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ =>
    Outcome.bind (ih (hb.mono (hL.keeps _ _ h₁.1)) hρ₁ hs₁) fun w _ _ h₂ hw hρ₂ hs₂ =>
      hf v w _ _ (hv.mono (hL.keeps _ _ h₂.1)) hw hρ₂ hs₂

/-- The first read of a constant computes its value, which the run keeps, and a later one reads
that value, whatever value the program in force gives the constant by then. -/
theorem const_ok {Γ : Ctx} {c : Name} {d : Const} {ρ : Env} {s : State}
    (hc : (L.code s.now).const? c = some d) (hρ : EnvTy (L.code s.now) ρ Γ)
    (hs : StateTy (L.code s.now) s) :
    Outcome L Γ d.type s (match s.consts.lookup c with
      | some v => .done v ρ s
      | none => match (L.code s.now).const? c with
        | some d => (eval L n [] s d.value).bind fun v _ s =>
            .done v ρ { s with consts := (c, v) :: s.consts }
        | none => .stuck) := by
  cases hv : s.consts.lookup c with
  | some v =>
    obtain ⟨d', hd', hv'⟩ := hs c v hv
    rw [hc] at hd'
    cases hd'
    exact ⟨.refl _, hv', hρ, hs⟩
  | none =>
    simp only [hc]
    refine Outcome.bind (ih ((hL.checks _).consts c d hc) .nil hs) fun v _ s' h' hv' _ hs' => ?_
    have hk := hL.keeps _ _ h'.1
    refine ⟨.refl _, hv', hρ.mono hk, fun c' w hw => ?_⟩
    simp only [List.lookup_cons] at hw
    by_cases hcc : c' = c
    · subst hcc
      simp only [beq_self_eq_true, Option.some.injEq] at hw
      subst hw
      obtain ⟨d', hd', ht⟩ := hk.consts _ d hc
      exact ⟨d', hd', ht ▸ hv'⟩
    · rw [show (c' == c) = false from beq_eq_false_iff_ne.2 hcc] at hw
      exact hs' c' w hw

/-- The step of `never_stuck`: each form of expression, at the moment after `s₀`. -/
theorem step_ok {Γ : Ctx} {e : Expr} {τ : Ty} {ρ : Env} {s₀ : State}
    (he : HasTy (L.code s₀.now) Γ e τ) (hρ : EnvTy (L.code s₀.now) ρ Γ)
    (hs : StateTy (L.code s₀.now) s₀) : Outcome L Γ τ s₀ (eval L (n + 1) ρ s₀ e) := by
  unfold eval
  split
  · rename_i hstop
    exact ⟨.refl _, hstop⟩
  have hk := hL.keeps s₀.now (s₀.now + 1) (Nat.le_succ _)
  have hafter : State.After { s₀ with now := s₀.now + 1 } s₀ := ⟨Nat.le_succ _, List.prefix_rfl⟩
  refine Outcome.from ?_ hafter
  replace he := he.mono hk
  replace hρ := hρ.mono hk
  replace hs : StateTy (L.code (s₀.now + 1)) { s₀ with now := s₀.now + 1 } := hs.mono hk
  generalize hs₁ : ({ s₀ with now := s₀.now + 1 } : State) = s at hs ⊢
  have hnow : s₀.now + 1 = s.now := by rw [← hs₁]
  rw [hnow] at he hρ hs
  clear hafter hk hnow hs₁
  dsimp only
  have value : ∀ {v τ}, ValTy (L.code s.now) v τ → Outcome L Γ τ s (.done v ρ s) :=
    fun hv => ⟨.refl _, hv, hρ, hs⟩
  cases he with
  | int => exact value .int
  | bool => exact value .bool
  | unit => exact value .unit
  | var hx =>
    obtain ⟨v, hv, ht⟩ := hρ.lookup hx
    simp only [hv]
    exact value ht
  | letIn ha hb =>
    exact Outcome.bind (ih ha hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ =>
      Outcome.bind (ih (hb.mono (hL.keeps _ _ h₁.1)) (.cons hv hρ₁) hs₁)
        fun w ρ' _ _ hw hρ₂ hs₂ => by
          cases hρ₂ with
          | cons _ hρ₂ => exact ⟨.refl _, hw, hρ₂, hs₂⟩
  | assign hx ha =>
    exact Outcome.bind (ih ha hρ hs) fun v _ _ _ hv hρ₁ hs₁ => ⟨.refl _, .unit, hρ₁.set hx hv, hs₁⟩
  | seq ha hb =>
    exact Outcome.bind (ih ha hρ hs) fun _ _ _ h₁ _ hρ₁ hs₁ =>
      ih (hb.mono (hL.keeps _ _ h₁.1)) hρ₁ hs₁
  | ite hc ha hb =>
    refine Outcome.bind (ih hc hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ => ?_
    cases hv with
    | @bool b =>
      cases b
      · exact ih (hb.mono (hL.keeps _ _ h₁.1)) hρ₁ hs₁
      · exact ih (ha.mono (hL.keeps _ _ h₁.1)) hρ₁ hs₁
  | «while» hc hb =>
    refine Outcome.bind (ih hc hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ => ?_
    have hk := hL.keeps _ _ h₁.1
    cases hv with
    | @bool b =>
      cases b
      · exact ⟨.refl _, .unit, hρ₁, hs₁⟩
      · exact Outcome.bind (ih (hb.mono hk) hρ₁ hs₁) fun _ _ _ h₂ _ hρ₂ hs₂ =>
          have hk₂ := hL.keeps _ _ h₂.1
          ih (.while ((hc.mono hk).mono hk₂) ((hb.mono hk).mono hk₂)) hρ₂ hs₂
  | add ha hb =>
    refine both_ok hL ih ha hb hρ hs fun v w _ _ hv hw hρ hs => ?_
    cases hv
    cases hw
    exact ⟨.refl _, .int, hρ, hs⟩
  | lt ha hb =>
    refine both_ok hL ih ha hb hρ hs fun v w _ _ hv hw hρ hs => ?_
    cases hv
    cases hw
    exact ⟨.refl _, .bool, hρ, hs⟩
  | pair ha hb =>
    exact both_ok hL ih ha hb hρ hs fun v w _ _ hv hw hρ hs => ⟨.refl _, .pair hv hw, hρ, hs⟩
  | fst ha =>
    refine Outcome.bind (ih ha hρ hs) fun v _ _ _ hv hρ₁ hs₁ => ?_
    cases hv with
    | pair h _ => exact ⟨.refl _, h, hρ₁, hs₁⟩
  | snd ha =>
    refine Outcome.bind (ih ha hρ hs) fun v _ _ _ hv hρ₁ hs₁ => ?_
    cases hv with
    | pair _ h => exact ⟨.refl _, h, hρ₁, hs₁⟩
  | wrap hR ha =>
    exact Outcome.bind (ih ha hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ =>
      ⟨.refl _, .wrap ((hL.keeps _ _ h₁.1).types _ _ hR) hv, hρ₁, hs₁⟩
  | field hR ha =>
    refine Outcome.bind (ih ha hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ => ?_
    have hR' := (hL.keeps _ _ h₁.1).types _ _ hR
    cases hv with
    | wrap hR'' hw =>
      rw [hR'] at hR''
      cases hR''
      simp only [↓reduceIte]
      exact ⟨.refl _, hw, hρ₁, hs₁⟩
  | const hc => exact const_ok hL ih hc hρ hs
  | fnRef hf => exact value (.fnRef hf)
  | call hf ha =>
    refine Outcome.bind (ih ha hρ hs) fun v _ _ h₁ hv hρ₁ hs₁ => ?_
    exact enter_ok hL ih ((ValTy.fnRef hf).mono (hL.keeps _ _ h₁.1)) hv hρ₁ hs₁
  | closure hc hb =>
    obtain ⟨vals, hvals, ht⟩ := hρ.captures hc
    simp only [hvals]
    exact value (.clos (l := ⟨_, _, _, _, _, _⟩) hb ht)
  | app hf ha =>
    exact both_ok hL ih hf ha hρ hs fun g v _ _ hg hv hρ hs => enter_ok hL ih hg hv hρ hs
  | print ha =>
    refine Outcome.bind (ih ha hρ hs) fun v _ _ _ hv hρ₁ hs₁ => ?_
    cases hv with
    | int => exact ⟨⟨Nat.le_refl _, List.prefix_append _ _⟩, .unit, hρ₁, hs₁⟩

end

/-- **A program that is edited while it runs never goes wrong** (run.patches): with the program in
force without errors at each moment, and each edit keeping what running code relies on
(repl.bindings-across-edits), typed code ends with a value of its type, stops where an edit starts
the program again, or goes on. It is never stuck, whatever the moments of the edits. -/
theorem never_stuck {L : Live} (hL : L.Patched) : ∀ n, SoundAt L n
  | 0 => fun _ _ _ => trivial
  | n + 1 => fun he hρ hs => step_ok hL (never_stuck hL n) he hρ hs

/-- A run of `main` ends as its type says. -/
theorem Live.run_ok {L : Live} (hL : L.Patched) {s : State} (hm : (L.code s.now).HasMain)
    (hs : StateTy (L.code s.now) s) (n : Nat) : Outcome L [] .unit s (L.run n s) := by
  unfold Prog.HasMain at hm
  split at hm
  · rename_i f hf
    refine never_stuck hL n ?_ .nil hs
    exact hm.2 ▸ .call hf (hm.1 ▸ .unit)
  · exact hm.elim

end Stilt.Edits.Live
