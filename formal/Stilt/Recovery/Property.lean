import Stilt.Recovery.Generated
import Stilt.Recovery.Candidates
import Stilt.Recovery.Shrink
import Stilt.Quiet.Theorem

/-!
# A property that checks runs on every case

`Property.Checks`: what the checker asks of a property, the closure literal of a doc line. A case
calls the closure with the values that it generates (`Property.run`). `case_ends` proves what
tests.running-cases counts on: whatever the case, the call gives a `bool`, raises an error of the
type that the closure's row holds, or panics, unless the fuel runs out. It never gets stuck, and the
world's output, input and requests are as they were before it. So does the run of each candidate
that shrinking tries, as `counterexample_ends` says, and the counterexample fails as the case did.

`Made.sem` is what joins the two halves: a generated value has the run-time type that type soundness
reads its parameter's type as.
-/

namespace Stilt.Recovery

variable {D : Decls}

/-! ## A generated value has its type -/

theorem Generable.args_length {T : Name} {args : List Ty} {r : RecordDecl}
    (h : Generable D (.record T args)) (hr : D.record? T = some r) :
    args.length = r.typeParams.length := by
  cases h.inhabited _ .self with
  | record hr' hl _ => cases hr.symm.trans hr'; exact hl

theorem Generable.args_length' {T : Name} {args : List Ty} {t : VariantDecl}
    (h : Generable D (.variant T args)) (ht : D.variant? T = some t) :
    args.length = t.typeParams.length := by
  cases h.inhabited _ .self with
  | variant ht' hl _ _ => cases ht.symm.trans ht'; exact hl

theorem elems_all {σ : STy} : ∀ {n vs}, Elems.Typed D vs (List.replicate n σ) →
    ∀ v ∈ vs, Value.Typed D v σ
  | 0, _, .nil => fun _ h => nomatch h
  | _ + 1, _, .cons h hs => fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h
    · exact elems_all hs v hv

theorem elems_fields {η : REnv} {ps : List Name} {args : List Ty} :
    ∀ {fs : List (Name × Ty)} {vs},
      Elems.Typed D vs (fs.map fun f => (f.2.substTys (ps.zip args)).close η) →
      (∀ f ∈ fs, f.2.Closed) →
        Fields.Typed D ((fs.map Prod.fst).zip vs) fs (ps.zip (closeTys η args))
  | [], _, .nil, _ => .nil
  | f :: _, _, .cons h hs, hc =>
    .cons (Ty.semAt_of_closed (hc f List.mem_cons_self) ps args η ▸ h)
      (elems_fields hs fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem elems_values {η : REnv} {ps : List Name} {args : List Ty} :
    ∀ {τs : List Ty} {vs}, Elems.Typed D vs (τs.map fun τ => (τ.substTys (ps.zip args)).close η) →
      (∀ τ ∈ τs, τ.Closed) → Values.Typed D vs τs (ps.zip (closeTys η args))
  | [], _, .nil, _ => .nil
  | τ :: _, _, .cons h hs, hc =>
    .cons (Ty.semAt_of_closed (hc τ List.mem_cons_self) ps args η ▸ h)
      (elems_values hs fun g hg => hc g (List.mem_cons_of_mem _ hg))

mutual

/-- A value of a case has its type at run time, under any environment of rows, as `Value.Typed`
reads it: a type that can be generated holds no function type and so no row. -/
theorem Made.sem (hD : D.WellFormed) (η : REnv) :
    ∀ {τ v}, Made D τ v → Generable D τ → Value.Typed D v (τ.close η)
  | _, _, .int h, _ => .int h
  | _, _, .float h, _ => by subst h; exact .float
  | _, _, .bool, _ => .bool
  | _, _, .str, _ => .str
  | _, _, .unit, _ => .unit
  | _, _, .tuple h, hg => by
    rw [Ty.close, closeTys_eq_map]
    exact .tuple (h.sem hD η fun σ hσ => hg.part (.tuple hσ))
  | _, _, .record (args := args) (r := r) hr h, hg => by
    have hs := h.sem hD η fun σ hσ => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hσ
      exact hg.part (.field hr hf)
    refine .record hr (by rw [length_closeTys]; exact hg.args_length hr) ?_
    simp only [RecordDecl.fieldsAt, List.map_map] at hs ⊢
    exact elems_fields hs (hD.fieldsClosed r (List.mem_of_find?_eq_some hr))
  | _, _, .variant (args := args) (t := t) ht hc h, hg => by
    have hs := h.sem hD η fun σ hσ => hg.part (.payload ht hc hσ)
    have hmem := List.mem_of_find?_eq_some ht
    obtain ⟨⟨C, τs⟩, hc', he⟩ := List.mem_map.1 hc
    cases he
    rw [List.map_map] at hs
    exact .variant ht (by rw [length_closeTys]; exact hg.args_length' ht)
      (lookup_of_mem_nodup (hD.ctorNames t hmem) hc')
      (elems_values hs (hD.payloadsClosed t hmem _ hc'))
  | _, _, .list h, hg => by
    have hs := h.sem hD η fun σ hσ => (List.eq_of_mem_replicate hσ) ▸ hg.part .list
    rw [List.map_replicate] at hs
    exact .list (elems_all hs)
  | _, _, .map hk hv, hg => by
    have hk := hk.sem hD η fun σ hσ => (List.eq_of_mem_replicate hσ) ▸ hg.part .key
    have hv := hv.sem hD η fun σ hσ => (List.eq_of_mem_replicate hσ) ▸ hg.part .value
    rw [List.map_replicate] at hk hv
    exact .map (fun e he => elems_all hk _ (List.mem_map_of_mem he))
      (fun e he => elems_all hv _ (List.mem_map_of_mem he)) fun _ h => nomatch h

theorem MadeAll.sem (hD : D.WellFormed) (η : REnv) :
    ∀ {τs vs}, MadeAll D τs vs → (∀ σ ∈ τs, Generable D σ) →
      Elems.Typed D vs (τs.map (Ty.close η))
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hg =>
    .cons (h.sem hD η (hg _ List.mem_cons_self))
      (hs.sem hD η fun σ hσ => hg σ (List.mem_cons_of_mem _ hσ))

end

/-! ## The check of a property -/

/-- A property: a closure literal, with the row that its body has. A parameter that is a pattern
reads as a name that the body takes apart. -/
structure Property where
  params : List Param
  row : Row
  body : Expr

/-- What the checker asks of a property: one parameter or more, each a value (tests.property-form)
of a type that can be generated (tests.generable-types), and a body of type `bool`, whose errors
implement `Show`, that performs no `io` and no operation of an effect, with no type parameter in
scope (tests.property-checking, tests.property-io).

Missing from tests.property-checking: the codes of the errors, E0311 and E0318, and that a property
is exempt from every `without`. -/
structure Property.Checks (D : Decls) (p : Property) : Prop where
  takes : p.params ≠ []
  byValue : ∀ q ∈ p.params, q.mode = .let
  names : (p.params.map Param.name).Nodup
  generable : ∀ q ∈ p.params, Generable D q.type
  io : p.row.io = false
  shown : ∀ E, p.row.raise = some E → D.Implements .closed .show E
  closed : p.row.vars = [] ∧ p.row.effects = [] ∧ p.row.resume = none
  typed : ∃ σ, HasType D .closed (Ctx.params [] p.params) (Effects.body p.row .bool) p.body σ ∧
    Fits σ .bool

/-- The types of a property's parameters. -/
def Property.types (p : Property) : List Ty := p.params.map Param.type

/-- A case: a call of the closure with its values, in the world that the case before it left. -/
def Property.run (D : Decls) (p : Property) (n : Nat) (vs : List Value) (w : World) :
    Outcome Copy.State Value :=
  Eval.call D Copy.memory (eval D Copy.memory n) (.closure [] p.params .bool p.row p.body)
    (vs.map .value) ([], w)

/-- The verdict of a run that ended (tests.running-cases). -/
def verdict? : Outcome Copy.State Value → Option Verdict
  | .done (.bool true) _ => some .holds
  | .done (.bool false) _ => some .isFalse
  | .raised _ _ => some .raises
  | .ended (.panic k) _ => some (.panics k.ctorIdx)
  | _ => none

/-- What a case may end as: a verdict, with the world's output, standard error, input and requests
as they were and an error, if it raises one, of the type that the row holds; a raise after a
`resume`, with which the program ends (handlers.raise-after-resume); or no fuel. -/
def Property.Ends (D : Decls) (p : Property) (w : World) (o : Outcome Copy.State Value) : Prop :=
  o = .outOfFuel ∨ (∃ s, o = .ended .raisedAfterResume s) ∨ ((∃ v, verdict? o = some v) ∧ (∀ w' ∈ o.world, World.Typed D w' ∧ w'.io = w.io) ∧
    ∀ e s, o = .raised e s → ∃ E, p.row.raise = some E ∧ D.Implements .closed .show E ∧
      Value.Typed D e E.sem)

private theorem params_typed {ps : List Param} {vs : List Value}
    (hl : ∀ q ∈ ps, q.mode = .let) (h : Elems.Typed D vs ((ps.map Param.type).map Ty.sem)) :
    Passed.Typed D [] (fun _ => []) (vs.map .value) (ps.map Param.sig) := by
  induction ps generalizing vs with
  | nil => cases h; exact .nil
  | cons q ps ih =>
    cases h with
    | cons h hs =>
      simp only [List.map_cons, Param.sig, hl q List.mem_cons_self]
      exact .value h (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hs)

/-- A row without variables, effects or `resume` lets code perform no operation. -/
theorem performs_none {r : Row} (hr : r.vars = [] ∧ r.effects = [] ∧ r.resume = none)
    {op : Operation} {τ ρ : STy} (h : performsOf D (r.close fun _ => []) op τ ρ) : False := by
  have key : ∀ x ∈ r.close fun _ => [], x = .io ∨ ∃ E : Ty, x = E.close fun _ => [] := by
    intro x hx
    rcases Row.mem_close.1 hx with ⟨E, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩
    · exact .inr ⟨E, h⟩
    · rw [hr.1] at h; exact nomatch h
    · rw [hr.2.1] at h; exact nomatch h
    · rw [hr.2.2] at h; exact nomatch h
    · exact .inl h
  simp only [performsOf] at h
  split at h
  · obtain ⟨B, R, h, _⟩ := h
    rcases key _ h with h | ⟨E, h⟩
    · exact nomatch h
    · exact Ty.close_not_label _ E (by rw [← h]; trivial)
  · rcases key _ h.1 with h | ⟨E, h⟩
    · exact nomatch h
    · exact Ty.close_not_label _ E (by rw [← h]; trivial)

/-- What code with such a row raises has the type that the row holds. -/
theorem raises_shown {r : Row} (hr : r.vars = [] ∧ r.effects = [] ∧ r.resume = none) {e : Value}
    {F : STy} (hF : F ∈ r.close fun _ => []) (he : Value.Typed D e F) :
    ∃ E, r.raise = some E ∧ Value.Typed D e E.sem := by
  rcases Row.mem_close.1 hF with ⟨E, hE, rfl⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, rfl⟩
  · exact ⟨E, hE, he⟩
  · rw [hr.1] at h; exact nomatch h
  · rw [hr.2.1] at h; exact nomatch h
  · rw [hr.2.2] at h; exact nomatch h
  · exact absurd trivial he.not_label

/-- **Every case of a property that checks ends with a verdict** (tests.property-checking,
tests.running-cases), and leaves the world's output, standard error, input and requests as they
were (tests.property-io): its closure returns `true` or `false`, raises an error that can be shown,
or panics. The one other end is a `with` in it whose handler raises after its `resume`.

Missing from tests.property-io: that E0510 is at the first call that performs `io`, and that a
case ends alike in worlds that differ, so that the verdict depends on the property's text alone. -/
theorem case_ends (hD : D.Typed) {p : Property} (hp : p.Checks D) {vs : List Value}
    (hv : MadeAll D p.types vs) {w : World} (hw : World.Typed D w) (n : Nat) :
    p.Ends D w (p.run D n vs w) := by
  obtain ⟨σ, hb, hfit⟩ := hp.typed
  have hvs := params_typed hp.byValue (hv.sem hD.wf (fun _ => []) fun τ hτ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hτ
    exact hp.generable q hq)
  have hf : Value.Typed D (.closure [] p.params .bool p.row p.body)
      ((Ty.fn (p.params.map Param.sig) .bool p.row).close fun _ => []) := by
    refine .closure (θ := []) (ps₀ := p.params) (Γ := []) ?_ ?_ hp.names REnv.respects_closed hb
      hfit .nil (.refl _) rfl
    · exact ((List.map_congr_left fun q _ => Param.substRows_nil q).trans (List.map_id _)).symm
    · rw [Expr.substRows_nil]
  have hio := Row.io_not_mem_close_closed hp.io
  have hok := call_ok (hD.sound n) hD hf hvs ([], w) ⟨.nil, hw⟩
  have hk := call_keeps (hD.quiet n) hD hf hvs hio ([], w) ⟨.nil, hw⟩
  change (p.run D n vs w).Ok D _ _ _ _ at hok
  change (p.run D n vs w).KeepsIo D _ _ at hk
  revert hok hk
  cases p.run D n vs w with
  | done v s =>
    rintro ⟨hv, hs⟩ hk
    obtain ⟨b, rfl⟩ := hv.bool_inv
    refine .inr (.inr ⟨by cases b <;> exact ⟨_, rfl⟩, ?_, fun _ _ h => nomatch h⟩)
    rintro _ ⟨⟩
    exact ⟨hs.2, hk⟩
  | raised e s =>
    rintro ⟨⟨F, hF, he⟩, hs⟩ hk
    refine .inr (.inr ⟨⟨_, rfl⟩, ?_, ?_⟩)
    · rintro _ ⟨⟩
      exact ⟨hs.2, hk⟩
    · rintro _ _ ⟨⟩
      obtain ⟨E, hE, he⟩ := raises_shown hp.closed hF he
      exact ⟨E, hE, hp.shown E hE, he⟩
  | jumped j s => exact fun h => h.1.elim
  | ended why s =>
    rintro hs hk
    cases why with
    | raisedAfterResume => exact .inr (.inl ⟨s, rfl⟩)
    | panic k =>
      refine .inr (.inr ⟨⟨_, rfl⟩, ?_, fun _ _ h => nomatch h⟩)
      rintro _ ⟨⟩
      exact ⟨hs.2, hk⟩
  | performed op v s k =>
    rintro ⟨⟨τ, ρ, h, _⟩, _⟩ _
    exact (performs_none hp.closed h).elim
  | outOfFuel => exact fun _ _ => .inl rfl
  | stuck => exact fun h => h.elim

/-- **So does every run that shrinking makes, down to the counterexample's** (tests.shrinking): its
values have the types of the parameters, since those of each candidate do, so the counterexample is
one that the property's closure could be called with. -/
theorem counterexample_ends (hD : D.Typed) {F : FloatCands} {p : Property} (hp : p.Checks D)
    {cands : List Value → List (List Value)}
    (hc : ∀ vs, ∀ ws ∈ cands vs, PartCand D F p.types vs ws) (run : List Value → Verdict)
    {vs : List Value} (hv : MadeAll D p.types vs) {w : World} (hw : World.Typed D w) (n : Nat) :
    run (counterexample cands run vs) = run vs ∧
      p.Ends D w (p.run D n (counterexample cands run vs) w) := by
  have hn : CtorNames D := fun _ t ht => hD.wf.ctorNames t (List.mem_of_find?_eq_some ht)
  exact ⟨counterexample_same vs, case_ends hD hp (shrink_keeps (P := MadeAll D p.types)
    (fun v c h hm => (hc v c hm).made hn h) _ _ _ hv
      fun c hm => (hc vs c hm).made hn hv) hw n⟩

/-! ## Examples -/

namespace PropertyExamples

private def nums : List Param := [⟨.let, "n", .i64, .none⟩]

/-- `|n: i64| 100 / n < 50`. -/
private def quotient : Property where
  params := nums
  row := .pure
  body := .op (.compare .lt .i64) [.op (.arith .div .i64) [.int 100, .var "n"], .int 50]

/-- `|n: i64| { print("hi"); true }`. -/
private def printing (ρ : Row) : Property where
  params := nums
  row := ρ
  body := .seq (.op (.world (.write false true)) [.op (.str "hi") []]) (.bool true)

private def none : Decls := ⟨[], [], [], [], [], [], [], []⟩

private theorem i64_generable (D : Decls) : Generable D .i64 := by
  have only : ∀ σ, Held D .i64 σ → σ = .i64 := by
    intro σ h
    induction h with
    | self => rfl
    | part _ hp ih => subst ih; exact nomatch hp
  exact ⟨fun σ h => by rw [only σ h]; rfl, fun σ h => by rw [only σ h]; exact .int _,
    [.i64], fun σ h => by rw [only σ h]; exact List.mem_cons_self⟩

/-- `/// prop: |n: i64| 100 / n < 50` checks. -/
example (D : Decls) : quotient.Checks D where
  takes := nofun
  byValue := by simp [quotient, nums]
  names := by decide
  generable := by simpa [quotient, nums] using i64_generable D
  io := rfl
  shown := nofun
  closed := ⟨rfl, rfl, rfl⟩
  typed := ⟨.bool, .op .compare (.cons (.op .arith (.cons (.int (k := .i64) (by decide)) (.refl _)
    (.cons (.var rfl) (.refl _) .nil)) (Op.keysIn_of_nil rfl) (Op.boundsIn_of_nil rfl)
    (Op.noIo rfl))
    (.refl _) (.cons (.int (k := .i64) (by decide)) (.refl _) .nil)) (Op.keysIn_of_nil rfl)
    (Op.boundsIn_of_nil rfl) (Op.noIo rfl), .refl _⟩

/-- `/// prop: |n: i64| { print("hi"); true }` doesn't check, whatever row its closure has: its body
needs `io` there (E0510). -/
example (D : Decls) (ρ : Row) : ¬ (printing ρ).Checks D := by
  intro h
  obtain ⟨σ, ht, _⟩ := h.typed
  cases ht with
  | seq ha _ _ =>
    cases ha with
    | op _ _ _ _ hio => exact absurd (hio rfl) (by simp [Effects.body, h.io])

/-- `/// prop: |inout n: i64| n < 50` doesn't check: no generated value is a place (E0332). -/
example (D : Decls) :
    ¬ Property.Checks D { quotient with params := [⟨.inout, "n", .i64, .none⟩] } :=
  fun h => nomatch h.byValue _ List.mem_cons_self

/-- Its cases with 4, 1 and 0 return `true`, return `false` and panic. -/
example : verdict? (quotient.run none 9 [.int 4] (.start "")) = some .holds ∧
    verdict? (quotient.run none 9 [.int 1] (.start "")) = some .isFalse ∧
    verdict? (quotient.run none 9 [.int 0] (.start ""))
      = some (.panics PanicKind.divideByZero.ctorIdx) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

end PropertyExamples

end Stilt.Recovery
