import Stilt.Analysis.Agree.Coarse

/-!
# The arms of a `match`

The release run of a `match` agrees with the run that keeps every check, and meets the analysis
(`agree_match`): an arm without a guard whose pattern matches the scrutinee's value runs from the
facts its pattern adds, an integer literal's value or the join of an or-pattern's literals
(facts.match-arms), with the names it binds bound to parts the facts say nothing of, and its
facts, those names' dropped, join the later arms'; the arms from the first with a guard on keep
the facts on the bindings they don't write.
-/

namespace Stilt

namespace Facts

theorem restrict_restrict_self (F : Facts) (p : Term → Bool) :
    (F.restrict p).restrict p = F.restrict p := by
  simp [Facts.restrict, List.filter_filter, Bool.and_self]

variable {F : Facts} {st : List Value}

/-- Binding one of the names `bs` keeps the facts on the terms that read none of them. -/
theorem Holds.freeOf_bind {bs : List Name} {x : Name} (hx : x ∈ bs) {fr : Copy.Frame}
    {v u : Value} (h : (F.freeOf bs).Holds (fr.nu st v)) :
    (F.freeOf bs).Holds (Copy.Frame.nu ((x, u) :: fr) st v) := by
  have h' := h.restrict (keep := Term.free bs) (ν' := Copy.Frame.nu ((x, u) :: fr) st v)
    fun t ht => Copy.Frame.nu_bind fun hx' => by
      simp only [Term.free, decide_eq_true_eq] at ht; exact ht x hx' hx
  unfold Facts.freeOf at h' ⊢
  rwa [restrict_restrict_self] at h'

end Facts

theorem Res.unbindAll_ok (R : Res) : ∀ xs : List Name, (R.unbindAll xs).ok = R.ok
  | [] => rfl
  | _ :: xs => Res.unbindAll_ok R xs

theorem Res.done_joinL {a b : Res} {st : List Value} {v : Value} {s : Copy.State}
    (h : a.Done st v s) : (a.joinR b).Done st v s :=
  ⟨Facts.holds_join (.inl h.1), fun e => Facts.holds_join (.inl (h.2.1 e)),
    fun e => Facts.holds_join (.inl (h.2.2 e))⟩

theorem Res.done_joinR {a b : Res} {st : List Value} {v : Value} {s : Copy.State}
    (h : b.Done st v s) : (a.joinR b).Done st v s :=
  ⟨Facts.holds_join (.inr h.1), fun e => Facts.holds_join (.inr (h.2.1 e)),
    fun e => Facts.holds_join (.inr (h.2.2 e))⟩

/-- A scope's outcome, its newest binding `x` gone: what it meets, without the facts on `x`. -/
theorem Outcome.meets_unbindR (w : WriteBack) {x : Name} {v : Value} {fr : Copy.Frame}
    {W L : List Name} {R : Res} {st : List Value} :
    ∀ {o : Outcome Copy.State Value}, o.Keeps W L (fun _ => True) ((x, v) :: fr) → o.Meets R st →
      (o.unbind (Copy.memoryWith w)).Meets (R.unbindR x) st
  | .done _ s, ⟨_, k⟩, h => by
    obtain ⟨u, rest, he⟩ := k.cons_inv
    obtain ⟨fr', wd⟩ := s
    simp only at he
    subst he
    exact ⟨h.1.unbind, fun e => (h.2.1 e).unbind, fun e => (h.2.2 e).unbind⟩
  | .jumped .brk s, k, h => by
    obtain ⟨u, rest, he⟩ := Frame.Keeps.cons_inv k
    obtain ⟨fr', wd⟩ := s
    simp only at he
    subst he
    exact Facts.Holds.unbind h
  | .jumped .cont s, k, h => by
    obtain ⟨u, rest, he⟩ := Frame.Keeps.cons_inv k
    obtain ⟨fr', wd⟩ := s
    simp only at he
    subst he
    exact Facts.Holds.unbind h
  | .jumped (.ret _) _, _, _ => trivial
  | .performed _ _ _ _, ⟨_, hk⟩, h => fun w' x' => Outcome.meets_unbindR w (hk w' x') (h w' x')
  | .raised _ _, _, _ | .panicked _ _, _, _ | .outOfFuel, _, _ | .stuck, _, _ => trivial

/-- What a pattern that matched the scrutinee's value adds holds (facts.match-arms). -/
theorem patFacts_holds {L : Bool} {C : Facts} {ν : Valuation} (hC : C.Holds ν) (hz : ν .zero = 0)
    {v : Value} (hres : ν .res = v.intOr) :
    ∀ (p : Pattern) {us : List Value}, p.matchOn v = some us → (patFacts L C p).Holds ν
  | .int c, us, hm => by
    cases v <;> simp [Pattern.matchOn] at hm
    obtain ⟨rfl, -⟩ := hm
    exact (hC.equate (by rw [hres, hz]; simp [Value.intOr])).tidy hz L
  | .or p q, us, hm => by
    simp only [Pattern.matchOn] at hm
    split at hm
    · rename_i us' h
      exact Facts.holds_join (.inl (patFacts_holds hC hz hres p h))
    · exact Facts.holds_join (.inr (patFacts_holds hC hz hres q hm))
  | .wild, _, _ | .bind _, _, _ | .bool _, _, _ | .str _, _, _ | .unit, _, _ | .tuple _, _, _
  | .record _ _, _, _ | .variant _ _ _, _, _ | .list _ _, _, _ | .const _ _, _, _ => by
    simpa [patFacts] using hC

variable {runR run : Expr → Eval Copy.State Value} (w : WriteBack)

/-- Code run with names of `bs` bound, from where the facts on the terms that read none of them
hold: what it meets, the facts on those names dropped where their bindings end. -/
theorem agree_withVars {R : Res} {st : List Value} {W L : List Name} {m' m : Eval Copy.State Value}
    {bs : List Name} {F₀ : Facts} (hk : Eval.Keeps W L (fun _ => True) m)
    (hm : ∀ s, (F₀.freeOf bs).Holds (s.1.nu st .unit) → R.Agrees st m' m s) :
    ∀ (xs : List (Name × Value)), (∀ p ∈ xs, p.1 ∈ bs) → ∀ s,
      (F₀.freeOf bs).Holds (s.1.nu st .unit) →
      (R.unbindAll (xs.map Prod.fst)).Agrees st (Eval.withVars (Copy.memoryWith w) xs m')
        (Eval.withVars (Copy.memoryWith w) xs m) s
  | [], _, s, h => hm s h
  | (x, u) :: xs, hx, s, h => by
    have ih := agree_withVars hk hm xs (fun p hp => hx p (List.mem_cons_of_mem _ hp))
      ((x, u) :: s.1, s.2) (h.freeOf_bind (hx _ List.mem_cons_self))
    refine ⟨?_, ?_⟩
    · show (Eval.withVars _ xs m' ((x, u) :: s.1, s.2)).unbind _ =
        (Eval.withVars _ xs m ((x, u) :: s.1, s.2)).unbind _
      rw [ih.1]
    · exact Outcome.meets_unbindR w (Eval.Keeps.withVars w hk xs ((x, u) :: s.1, s.2)) ih.2

/-- The arms of a `match`, from where the facts after its scrutinee hold with its value `v`
(facts.match-arms). -/
theorem agree_select (ih : AgreeRun runR run) (hk : KeepsRun run) {L : Bool} {d : Nat}
    {lin : Bool} {st : List Value} (hd : st.length = d) {v : Value} :
    ∀ (arms : List Arm) (C : Facts) (s : Copy.State), (anArms L d lin C arms).ok = true →
      C.Holds (s.1.nu st v) →
      (anArms L d lin C arms).Agrees st (Eval.select (Copy.memoryWith w) runR arms v)
        (Eval.select (Copy.memoryWith w) run arms v) s
  | [], _, _, _, _ => ⟨rfl, trivial⟩
  | ⟨p, bs, none, body⟩ :: arms, C, s, hok, hC => by
    simp only [anArms, Res.joinR, Res.unbindAll_ok, Bool.and_eq_true] at hok
    have hrest := agree_select ih hk hd arms C s hok.2 hC
    simp only [anArms, Eval.select]
    cases hmo : p.matchOn v with
    | none =>
      exact hrest.mono (fun _ _ h => Res.done_joinR h) (fun _ h => Facts.holds_join (.inr h))
        (fun _ h => Facts.holds_join (.inr h))
    | some us =>
      dsimp only
      split
      · have hpre : (if lin then patFacts L C p else C).Holds (s.1.nu st v) := by
          split
          · exact patFacts_holds hC rfl rfl p hmo
          · exact hC
        have hstart := (hpre.noRes (v' := .unit)).restrict (keep := Term.free bs) fun _ _ => rfl
        have hz := agree_withVars w (R := an L d (armStart L lin C p bs) body)
          (hk body body.writes body.resizes (List.Subset.refl _) (List.Subset.refl _))
          (fun s' hs' => ih L d _ body st s' hok.1 hd hs') (bs.zip us)
          (fun q hq => (List.of_mem_zip hq).1) s hstart
        rw [List.map_fst_zip (by omega)] at hz
        exact hz.mono (fun _ _ h => Res.done_joinL h) (fun _ h => Facts.holds_join (.inl h))
          (fun _ h => Facts.holds_join (.inl h))
      · exact ⟨rfl, trivial⟩
  | ⟨p, bs, some g, body⟩ :: arms, C, s, hok, hC => by
    simp only [anArms, Res.after] at hok ⊢
    have hok' : okArms L d (⟨p, bs, some g, body⟩ :: arms) = true := by
      simpa [okArms, okGuard] using hok
    exact ⟨congrFun (Eval.select_congr (okArms_all ih hok') v) s,
      Outcome.Keeps.meets hC.noRes (Eval.Keeps.select w hk (List.Subset.refl _)
        (List.Subset.refl _) v s)⟩

/-- A `match`: its scrutinee, then its arms from the facts after it (facts.match-arms). -/
theorem agree_match (ih : AgreeRun runR run) (hk : KeepsRun run) {L : Bool} {d : Nat}
    {F : Facts} {e : Expr} {τ : Ty} {arms : List Arm} {st : List Value} {s : Copy.State}
    (hok : (an L d F (.match e τ arms)).ok = true) (hd : st.length = d)
    (hF : F.Holds (s.1.nu st .unit)) :
    (an L d F (.match e τ arms)).Agrees st
      (do let v ← runR e; Eval.select (Copy.memoryWith w) runR arms v)
      (do let v ← run e; Eval.select (Copy.memoryWith w) run arms v) s := by
  simp only [an, Bool.and_eq_true] at hok
  dsimp only [an]
  refine (ih L d F e st s hok.1 hd hF).bind (fun _ h => Facts.holds_join (.inl h))
    (fun _ h => Facts.holds_join (.inl h)) fun v s₁ hv => ?_
  exact (agree_select w ih hk hd arms _ s₁ hok.2 hv.1).mono (fun _ _ h => h)
    (fun _ h => Facts.holds_join (.inr h)) (fun _ h => Facts.holds_join (.inr h))

end Stilt
