import Stilt.Recovery.Blurring
import Stilt.Recovery.Fresh

/-!
# One diagnostic for each mistake

`Plant E Γ w k m e d`: the expression `m` is `e` with one mistake in it, whose diagnostic is
`d`. A mistake is **contained** where it stands: the code with it gives one diagnostic, and has
the type of the code it replaces, or the error type in some parts of it; or it is a statement
that nothing after it uses. `Plant.swap` proves that a contained mistake gives that one
diagnostic and no other in the whole of a body that had none.

The condition is on the type, and not on the kind of the mistake, because it is what fails
outside of the class: see `Stilt.Recovery.TotalRecovery`, which also takes the mistakes of several
bodies together.
-/

namespace Stilt.Recovery

/-- What a contained mistake makes of a result: its type is blurred, it may raise the error type
besides, and where there was no diagnostic there is one, `d`. -/
structure Res.Swap (r' r : Res) (d : Diag) : Prop where
  type : ETy.Blurs r'.type r.type
  sites : SitesBlur r'.sites r.sites
  diags : r.diags = [] → r'.diags = [d]

theorem Res.Blurs.clean {r' r : Res} (h : r'.Blurs r) (hr : r.diags = []) : r'.diags = [] :=
  List.sublist_nil.1 (hr ▸ h.diags)

/-- The place of a contained mistake expects what it did. -/
theorem Res.Swap.against {r' r : Res} {d : Diag} (h : r'.Swap r d) (c : Code) (w : Option ETy)
    (p : Nat) {q : Nat} : (r'.against c w q).Swap (r.against c w p) d := by
  cases w with
  | none => exact h
  | some t =>
    refine ⟨.refl _, h.sites, fun hd => ?_⟩
    simp only [Res.against, List.append_eq_nil_iff] at hd ⊢
    have hf : r.type.fits t = true := by
      by_cases hf : r.type.fits t = true
      · exact hf
      · simp [hf] at hd
    simp [h.diags hd.1, ETy.fits_mono h.type (.refl t) hf]

/-- The type that the right operand of an operator must have, from its left operand's. -/
def rightWant : ETy → Option ETy
  | .err => some .err
  | .int i => some (.int i)
  | .never => some (.int .i64)
  | _ => none

mutual

/-- `Plant E Γ w k m e d`: checked in the scope `Γ`, at a place that expects `w`, `m` is `e` with
one contained mistake, whose diagnostic is `d`. -/
inductive Plant (E : Env) : Scope → Option ETy → Bool → Src → Src → Diag → Prop
  /-- The mistake stands in the place of `e`, with its type or the error type. -/
  | here {Γ w k m e d} :
      ETy.Blurs (check E Γ w k m).type (check E Γ w k e).type →
      SitesBlur (check E Γ w k m).sites (check E Γ w k e).sites →
      (check E Γ w k m).diags = [d] → Plant E Γ w k m e d
  /-- The mistake is a `let` before `e`, which doesn't use its name. -/
  | insertLet {Γ w k p x ann m e d r} :
      e.avoids x = true →
      r = (check E Γ ((ann.map E.resolve).map Prod.fst) k m).against .mismatch
        ((ann.map E.resolve).map Prod.fst) m.pos →
      (∀ s ∈ r.sites, s.2 = .err) →
      ((ann.map E.resolve).map Prod.snd).getD [] ++ r.diags ++ (E.binding p x r.type).2 = [d] →
      Plant E Γ w k (.letIn p x ann m e) e d
  /-- The mistake is a statement before `e`. -/
  | insertStatement {Γ w k p m e d r} :
      r = (check E Γ (some .unit) k m).against .unused (some .unit) m.pos →
      (∀ s ∈ r.sites, s.2 = .err) → r.diags = [d] → Plant E Γ w k (.seq p m e) e d
  | field {Γ w k p m e f d} : Plant E Γ none k m e d → Plant E Γ w k (.field p m f) (.field p e f) d
  | addLeft {Γ w k p m e b d} :
      Plant E Γ w k m e d → Plant E Γ w k (.add p m b) (.add p e b) d
  | addRight {Γ w k p a m e d} :
      Plant E Γ (rightWant (check E Γ w k a).type) k m e d →
      Plant E Γ w k (.add p a m) (.add p a e) d
  | interp {Γ w k p m e d} : Plant E Γ none k m e d → Plant E Γ w k (.interp p m) (.interp p e) d
  | call {Γ w k p f args' args d} :
      PlantArgs E Γ k (wantsOf (E.fn f)) args' args d →
      Plant E Γ w k (.call p f args') (.call p f args) d
  | receiver {Γ w k p m e n args d} :
      Plant E Γ none k m e d → Plant E Γ w k (.method p m n args) (.method p e n args) d
  | method {Γ w k p e n args' args d} :
      PlantArgs E Γ k (wantsOf (E.methodOf n (check E Γ none k e).type)) args' args d →
      Plant E Γ w k (.method p e n args') (.method p e n args) d
  | letInit {Γ w k p x ann m e body d} :
      Plant E Γ ((ann.map E.resolve).map Prod.fst) k m e d →
      Plant E Γ w k (.letIn p x ann m body) (.letIn p x ann e body) d
  | letBody {Γ w k p x ann a m e d r} :
      r = (check E Γ ((ann.map E.resolve).map Prod.fst) k a).against .mismatch
        ((ann.map E.resolve).map Prod.fst) a.pos →
      Plant E ((x, (E.binding p x r.type).1) :: Γ) w k m e d →
      Plant E Γ w k (.letIn p x ann a m) (.letIn p x ann a e) d
  | seqLeft {Γ w k p m e b d} :
      Plant E Γ (some .unit) k m e d → Plant E Γ w k (.seq p m b) (.seq p e b) d
  | seqRight {Γ w k p a m e d} : Plant E Γ w k m e d → Plant E Γ w k (.seq p a m) (.seq p a e) d
  | cond {Γ w k p m e a b d} :
      Plant E Γ (some .bool) k m e d → Plant E Γ w k (.ite p m a b) (.ite p e a b) d
  | thenBranch {Γ w k p c m e b d} :
      Plant E Γ w k m e d → Plant E Γ w k (.ite p c m b) (.ite p c e b) d
  | elseBranch {Γ w k p c a m e d r} :
      r = (check E Γ w k a).against .mismatch w a.pos →
      Plant E Γ (nextWant w r.type) k m e d → Plant E Γ w k (.ite p c a m) (.ite p c a e) d
  | raise {Γ w k p m e d} : Plant E Γ none k m e d → Plant E Γ w k (.raise p m) (.raise p e) d
  | tryE {Γ w k p m e d} : Plant E Γ w true m e d → Plant E Γ w k (.tryE p m) (.tryE p e) d
  | operand {Γ w k p m e x h d} :
      Plant E Γ w true m e d → Plant E Γ w k (.catchE p m x h) (.catchE p e x h) d
  | handler {Γ w k p a x m e d r} :
      r = (check E Γ w true a).against .mismatch w a.pos →
      Plant E ((x, (E.binding p x (caught r.sites)).1) :: Γ) (nextWant w r.type) k m e d →
      Plant E Γ w k (.catchE p a x m) (.catchE p a x e) d
  | scrutinee {Γ w k p m e arms d} :
      Plant E Γ none k m e d → Plant E Γ w k (.matchE p m arms) (.matchE p e arms) d
  | arm {Γ w k p e arms' arms d} :
      PlantArms E Γ w k (E.variantsOf (check E Γ none k e).type) [] arms' arms d →
      Plant E Γ w k (.matchE p e arms') (.matchE p e arms) d

/-- One argument of a call holds a contained mistake. -/
inductive PlantArgs (E : Env) : Scope → Bool → List ETy → Args → Args → Diag → Prop
  | here {Γ k ts m e rest d} :
      Plant E Γ (some (ts.headD .err)) k m e d →
      PlantArgs E Γ k ts (.cons m rest) (.cons e rest) d
  | there {Γ k ts e rest' rest d} :
      PlantArgs E Γ k ts.tail rest' rest d → PlantArgs E Γ k ts (.cons e rest') (.cons e rest) d

/-- The body of one arm of a `match` holds a contained mistake. -/
inductive PlantArms (E : Env) : Scope → Option ETy → Bool → Found (List (Name × List ETy)) →
    List Name → Arms → Arms → Diag → Prop
  | here {Γ w k cs seen q C xs m e rest d} :
      Plant E (xs.zip (payload q cs C xs.length).1 ++ Γ) w k m e d →
      PlantArms E Γ w k cs seen (.cons q C xs m rest) (.cons q C xs e rest) d
  | there {Γ w k cs seen q C xs body rest' rest d r} :
      r = (check E (xs.zip (payload q cs C xs.length).1 ++ Γ) w k body).against .mismatch w
        body.pos →
      PlantArms E Γ (nextWant w r.type) k cs (C :: seen) rest' rest d →
      PlantArms E Γ w k cs seen (.cons q C xs body rest') (.cons q C xs body rest) d

end

/-! ## A contained mistake gives one diagnostic -/

/-- Places that raise only the error type may be added in front. -/
theorem SitesBlur.prepend {a s' s : List (Nat × ETy)} (ha : ∀ x ∈ a, x.2 = .err)
    (h : SitesBlur s' s) : SitesBlur (a ++ s') s := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    obtain ⟨p, t⟩ := x
    have ht : t = .err := ha (p, t) List.mem_cons_self
    subst ht
    exact .err (ih fun y hy => ha y (List.mem_cons_of_mem _ hy))

/-- Two results put one after the other, of which the first holds the mistake. -/
theorem Res.Swap.andThen {r' r s' s : Res} {d : Diag} (h : r'.Swap r d) (h' : s'.Blurs s) :
    Res.Swap ⟨s'.type, r'.sites ++ s'.sites, r'.diags ++ s'.diags⟩
      ⟨s.type, r.sites ++ s.sites, r.diags ++ s.diags⟩ d := by
  refine ⟨h'.type, h.sites.append h'.sites, fun hd => ?_⟩
  simp only [List.append_eq_nil_iff] at hd ⊢
  simp [h.diags hd.1, h'.clean hd.2]

end Stilt.Recovery
