import Stilt.Edits.Live

/-!
# What running code relies on

`Keeps P P'` is the condition of repl.bindings-across-edits on an edit from the program `P` to `P'`,
for the declarations of this language. Under it, code and values keep their types: an expression
that `P` types has its type in `P'` (`HasTy.mono`), and so has the body of each closure that the
program holds (`ValTy.mono`). A closure that takes other code by the rule of
run.closures-across-edits keeps its type too (`renew_typed`).
-/

namespace Stilt.Edits.Live

/-- **An edit keeps what running code relies on** (repl.bindings-across-edits): each record type
holds what it held, and each function, member and constant is still there with its signature or its
type. A body, a parameter's name and a new declaration may change, and nothing else does. -/
structure Keeps (P P' : Prog) : Prop where
  types : ∀ R τ, P.type? R = some τ → P'.type? R = some τ
  fns : ∀ k f, P.fn? k = some f → ∃ f', P'.fn? k = some f' ∧ f'.arg = f.arg ∧ f'.res = f.res
  consts : ∀ c d, P.const? c = some d → ∃ d', P'.const? c = some d' ∧ d'.type = d.type

theorem Keeps.refl (P : Prog) : Keeps P P :=
  ⟨fun _ _ h => h, fun _ f h => ⟨f, h, rfl, rfl⟩, fun _ d h => ⟨d, h, rfl⟩⟩

theorem Keeps.trans {P Q R : Prog} (h : Keeps P Q) (h' : Keeps Q R) : Keeps P R where
  types T τ ht := h'.types T τ (h.types T τ ht)
  fns k f hf := by
    obtain ⟨g, hg, ha, hr⟩ := h.fns k f hf
    obtain ⟨g', hg', ha', hr'⟩ := h'.fns k g hg
    exact ⟨g', hg', ha'.trans ha, hr'.trans hr⟩
  consts c d hd := by
    obtain ⟨e, he, ht⟩ := h.consts c d hd
    obtain ⟨e', he', ht'⟩ := h'.consts c e he
    exact ⟨e', he', ht'.trans ht⟩

/-- Code keeps its type across an edit that keeps what it relies on. -/
theorem HasTy.mono {P P' : Prog} (h : Keeps P P') {Γ : Ctx} {e : Expr} {τ : Ty}
    (he : HasTy P Γ e τ) : HasTy P' Γ e τ := by
  induction he with
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | var hx => exact .var hx
  | letIn _ _ iha ihb => exact .letIn iha ihb
  | assign hx _ ih => exact .assign hx ih
  | seq _ _ iha ihb => exact .seq iha ihb
  | ite _ _ _ ihc iha ihb => exact .ite ihc iha ihb
  | «while» _ _ ihc ihb => exact .while ihc ihb
  | add _ _ iha ihb => exact .add iha ihb
  | lt _ _ iha ihb => exact .lt iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | wrap hR _ ih => exact .wrap (h.types _ _ hR) ih
  | field hR _ ih => exact .field (h.types _ _ hR) ih
  | const hc =>
    obtain ⟨d', hd', ht⟩ := h.consts _ _ hc
    exact ht ▸ .const hd'
  | fnRef hf =>
    obtain ⟨f', hf', ha, hr⟩ := h.fns _ _ hf
    exact ha ▸ hr ▸ .fnRef hf'
  | call hf _ ih =>
    obtain ⟨f', hf', ha, hr⟩ := h.fns _ _ hf
    exact hr ▸ .call hf' (ha ▸ ih)
  | closure hc _ ih => exact .closure hc ih
  | app _ _ ihf ihe => exact .app ihf ihe
  | print _ ih => exact .print ih

theorem Lambda.HasTy.mono {P P' : Prog} (h : Keeps P P') {l : Lambda} (hl : l.HasTy P) :
    l.HasTy P' :=
  Live.HasTy.mono h hl

/-- The closures of a typed expression are typed. -/
theorem HasTy.closures {P : Prog} {Γ : Ctx} {e : Expr} {τ : Ty} (he : HasTy P Γ e τ) :
    ∀ l ∈ e.closures, l.HasTy P := by
  induction he with
  | closure _ hb ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hb
    · exact ih l hl
  | ite _ _ _ ihc iha ihb =>
    intro l hl
    simp only [Expr.closures, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact ihc l hl
    · exact iha l hl
    · exact ihb l hl
  | letIn _ _ iha ihb | seq _ _ iha ihb | «while» _ _ iha ihb | add _ _ iha ihb | lt _ _ iha ihb
  | pair _ _ iha ihb | app _ _ iha ihb =>
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact iha l hl
    · exact ihb l hl
  | assign _ _ ih | fst _ ih | snd _ ih | wrap _ _ ih | field _ _ ih | call _ _ ih | print _ ih =>
    exact ih
  | _ => exact fun _ h => nomatch h

/-- The closure at a place of a program without errors is typed. -/
theorem Prog.Checks.closureAt {P : Prog} (h : P.Checks) {p : Place} {l : Lambda}
    (hl : P.closureAt p = some l) : l.HasTy P := by
  obtain ⟨⟨k, f⟩, hf, hm⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hl)
  exact (h.fns k f (h.reached k f hf)).closures l hm

/-- **A closure's code after an edit is typed as the closure is** (run.closures-across-edits): with
the types of what the closure captured, and its function type. -/
theorem renew_typed {P : Prog} (h : P.Checks) {l : Lambda} (hl : l.HasTy P) :
    (renew P l).HasTy P ∧ (renew P l).Fits l := by
  unfold renew
  split
  · rename_i l' hl'
    split
    · rename_i hf
      exact ⟨h.closureAt hl', hf⟩
    · exact ⟨hl, rfl, rfl, rfl⟩
  · exact ⟨hl, rfl, rfl, rfl⟩

/-! ## The types of values -/

mutual

/-- `ValTy P v τ`: the value `v` has the type `τ` in the program `P`. A closure's body is typed in
`P`, given the values that it captured, so `P` runs it. -/
inductive ValTy (P : Prog) : Val → Ty → Prop
  | int {n} : ValTy P (.int n) .int
  | bool {b} : ValTy P (.bool b) .bool
  | unit : ValTy P .unit .unit
  | pair {a b σ τ} : ValTy P a σ → ValTy P b τ → ValTy P (.pair a b) (.pair σ τ)
  | wrap {R v τ} : P.type? R = some τ → ValTy P v τ → ValTy P (.wrap R v) (.named R)
  | fnRef {k f} : P.fn? k = some f → ValTy P (.fnRef k) (.fn f.arg f.res)
  | clos {l vals} : l.HasTy P → ValsTy P vals (l.caps.map Prod.snd) →
      ValTy P (.clos l vals) (.fn l.arg l.res)

/-- Values of the types at their positions. -/
inductive ValsTy (P : Prog) : List Val → List Ty → Prop
  | nil : ValsTy P [] []
  | cons {v vs τ τs} : ValTy P v τ → ValsTy P vs τs → ValsTy P (v :: vs) (τ :: τs)

end

mutual

/-- A value keeps its type across an edit that keeps what running code relies on, and the body of
a closure in it does (repl.bindings-across-edits). -/
theorem ValTy.mono {P P' : Prog} (h : Keeps P P') : ∀ {v : Val} {τ : Ty}, ValTy P v τ → ValTy P' v τ
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .unit => .unit
  | _, _, .pair ha hb => .pair (ha.mono h) (hb.mono h)
  | _, _, .wrap hR hv => .wrap (h.types _ _ hR) (hv.mono h)
  | _, _, .fnRef hf => by
    obtain ⟨f', hf', ha, hr⟩ := h.fns _ _ hf
    exact ha ▸ hr ▸ .fnRef hf'
  | _, _, .clos hl hvs => .clos (hl.mono h) (hvs.mono h)

theorem ValsTy.mono {P P' : Prog} (h : Keeps P P') :
    ∀ {vs : List Val} {τs : List Ty}, ValsTy P vs τs → ValsTy P' vs τs
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (hv.mono h) (hvs.mono h)

end

/-- The variables hold values of their types. -/
inductive EnvTy (P : Prog) : Env → Ctx → Prop
  | nil : EnvTy P [] []
  | cons {x v τ ρ Γ} : ValTy P v τ → EnvTy P ρ Γ → EnvTy P ((x, v) :: ρ) ((x, τ) :: Γ)

theorem EnvTy.mono {P P' : Prog} (h : Keeps P P') {ρ : Env} {Γ : Ctx} (hρ : EnvTy P ρ Γ) :
    EnvTy P' ρ Γ := by
  induction hρ with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.mono h) ih

theorem EnvTy.lookup {P : Prog} {ρ : Env} {Γ : Ctx} (hρ : EnvTy P ρ Γ) {x : Name} {τ : Ty}
    (hx : Γ.lookup x = some τ) : ∃ v, ρ.lookup x = some v ∧ ValTy P v τ := by
  induction hρ with
  | nil => exact nomatch hx
  | @cons y v σ ρ Γ hv _ ih =>
    rw [List.lookup_cons] at hx ⊢
    cases hxy : x == y with
    | true =>
      rw [hxy] at hx
      cases hx
      exact ⟨v, rfl, hv⟩
    | false =>
      rw [hxy] at hx
      exact ih hx

theorem EnvTy.set {P : Prog} {ρ : Env} {Γ : Ctx} (hρ : EnvTy P ρ Γ) {x : Name} {τ : Ty} {v : Val}
    (hx : Γ.lookup x = some τ) (hv : ValTy P v τ) : EnvTy P (ρ.set x v) Γ := by
  induction hρ with
  | nil => exact .nil
  | @cons y w σ ρ Γ hw hρ ih =>
    unfold Env.set
    rw [List.lookup_cons] at hx
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      subst hx
      simpa using .cons hv hρ
    · rw [show (x == y) = false from beq_eq_false_iff_ne.2 hxy] at hx
      simpa [hxy] using .cons hw (ih hx)

/-- What a closure captures: the values of the variables that its literal writes. -/
theorem EnvTy.captures {P : Prog} {ρ : Env} {Γ : Ctx} (hρ : EnvTy P ρ Γ) :
    ∀ {caps : List (Name × Ty)}, (∀ c ∈ caps, Γ.lookup c.1 = some c.2) →
      ∃ vals, (caps.mapM fun c => ρ.lookup c.1) = some vals ∧ ValsTy P vals (caps.map Prod.snd)
  | [], _ => ⟨[], rfl, .nil⟩
  | c :: caps, h => by
    obtain ⟨v, hv, hvt⟩ := hρ.lookup (h c List.mem_cons_self)
    obtain ⟨vs, hvs, hvst⟩ := hρ.captures fun c' h' => h c' (List.mem_cons_of_mem _ h')
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs], .cons hvt hvst⟩

/-- Captured values, under the names of the code that runs, are the variables that it expects. -/
theorem ValsTy.env {P : Prog} : ∀ {caps : List (Name × Ty)} {vals : List Val},
    ValsTy P vals (caps.map Prod.snd) → EnvTy P ((caps.map Prod.fst).zip vals) caps
  | [], [], _ => .nil
  | (_, _) :: _, _ :: _, .cons hv hvs => .cons hv hvs.env

/-- The body that a call runs is typed at the call's type, whether it is a function's latest code,
a closure's new code or the code that the closure was made with. -/
theorem ValTy.body {P : Prog} (h : P.Checks) {f v : Val} {a r : Ty} (hf : ValTy P f (.fn a r))
    (hv : ValTy P v a) : ∃ ρ body Γ, f.body? P v = some (ρ, body) ∧ EnvTy P ρ Γ ∧
      HasTy P Γ body r := by
  cases hf with
  | fnRef hk => exact ⟨_, _, _, by simp only [Val.body?, hk]; rfl, .cons hv .nil, h.fns _ _ hk⟩
  | clos hl hvs =>
    obtain ⟨ht, hc, ha, hr⟩ := renew_typed h hl
    rw [← hc] at hvs
    exact ⟨_, _, _, rfl, .cons (ha ▸ hv) hvs.env, by rw [← hr]; exact ht⟩

end Stilt.Edits.Live
