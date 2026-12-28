import Stilt.Staging.Erasure
import Stilt.Staging.OutOfLoop

/-!
# A folding is well typed

`Cong.typed`: rewriting code by steps that keep its types keeps the types of the whole, and
`TFold.typed`: so do the foldings of staged code, when the literals they write have the types of
the parts they stand for, as those of `Stilt.Staging.Lift` do. So code that a build folded has
the type and the row that its function had before (`folding_typed`).

The types are those at the declarations of the program that is folded. `Stilt.Staging.FoldedProgram`
types the folded program at its own, which have the folded bodies.
-/

namespace Stilt.Staging

section

variable {D : Decls} {s : RowScope} {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop}

/-- A rewriting that keeps types: the new code has a type that fits wherever the old one does. -/
def Keeps (D : Decls) (s : RowScope) (e e' : Expr) : Prop :=
  ∀ {Γ fx τ}, HasType D s Γ fx e τ → HasType D s Γ fx e' τ

theorem CongFields.names : ∀ {fs fs' : List (Name × Expr)} {σ : Known}, CongFields S B σ fs fs' →
    fs'.map Prod.fst = fs.map Prod.fst
  | [], _, _, .nil => rfl
  | _ :: _, _, _, .cons _ h => by simp [CongFields.names h]

theorem CongAll.length : ∀ {es es' : List Expr} {σ : Known}, CongAll S B σ es es' →
    es'.length = es.length
  | [], _, _, .nil => rfl
  | _ :: _, _, _, .cons _ h => by simp [CongAll.length h]

/-- Rewriting the arms of a `match` leaves its patterns, and which arms have guards, as they
were, so the arms cover what they covered (meta.annotated-code). -/
theorem CongArms.rows : ∀ {as as' : List Stilt.Arm} {σ : Known}, CongArms S B σ as as' →
    armRows as' = armRows as
  | [], _, _, .nil => rfl
  | _ :: _, _, _, .cons hg _ h => by
    have ih := CongArms.rows h
    cases hg <;> simp_all [armRows, List.filter_cons, Arm.counts] <;> split <;> simp_all

mutual

theorem Cong.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {e e' : Expr}, Cong S B σ e e' → Keeps D s e e'
  | _, _, _, .base h => hB _ _ _ h
  | _, _, _, .leaf _ => id
  | _, _, _, .form _ => id
  | _, _, _, .record hfs => fun h => by
    cases h with
    | record hr hl hw hp h => exact .record hr hl hw (by rw [CongFields.names hfs]; exact hp) (CongFields.typed hB hfs h)
  | _, _, _, .variant hes => fun h => by
    cases h with | variant ht hl hw hc h => exact .variant ht hl hw hc (CongAll.typed hB hes h)
  | _, _, _, .list hes => fun h => by
    cases h with
    | list hwf h => exact .list hwf (by rw [CongAll.length hes]; exact CongAll.typed hB hes h)
  | _, _, _, .op hes => fun h => by
    cases h with | op ho h hk hb hio => exact .op ho (CongAll.typed hB hes h) hk hb hio
  | _, _, _, .view hes => fun h => by
    cases h with | view ho h => exact .view ho (CongAll.typed hB hes h)
  | _, _, _, .field he => fun h => by
    cases h with
    | field h hr hl hf => exact .field (Cong.typed hB he h) hr hl hf
    | elem h hf => exact .elem (Cong.typed hB he h) hf
    | boundField hp h hf => exact .boundField hp (Cong.typed hB he h) hf
  | _, _, _, .index he hi => fun h => by
    cases h with | index h h' hfit => exact .index (Cong.typed hB he h) (Cong.typed hB hi h') hfit
  | _, _, _, .call hf has => fun h => by
    cases h with | call h h' hc => exact .call (Cong.typed hB hf h) (CongArgs.typed hB has h') hc
  | _, _, _, .letIn hi hb => fun h => by
    cases h with | letIn hwf h hfit h' => exact .letIn hwf (Cong.typed hB hi h) hfit (Cong.typed hB hb h')
  | _, _, _, .letKnown _ _ _ _ hb => fun h => by
    cases h with | letIn hwf h hfit h' => exact .letIn hwf h hfit (Cong.typed hB hb h')
  | _, _, _, .varIn hi hb => fun h => by
    cases h with | varIn hwf h hfit h' => exact .varIn hwf (Cong.typed hB hi h) hfit (Cong.typed hB hb h')
  | _, _, _, .assign hp he => fun h => by
    cases h with
    | assign h h' hfit =>
      cases h with | mk hl h => exact .assign (.mk hl (CongPath.typed hB hp h)) (Cong.typed hB he h') hfit
  | _, _, _, .seq ha hb => fun h => by
    cases h with | seq h hfit h' => exact .seq (Cong.typed hB ha h) hfit (Cong.typed hB hb h')
  | _, _, _, .ite hc ha hb => fun h => by
    cases h with
    | «if» hwf h hf h₁ hf₁ h₂ hf₂ =>
      exact .if hwf (Cong.typed hB hc h) hf (Cong.typed hB ha h₁) hf₁ (Cong.typed hB hb h₂) hf₂
  | _, _, _, .match he has => fun h => by
    cases h with
    | «match» hwf h hx h' =>
      exact .match hwf (Cong.typed hB he h) (by rw [CongArms.rows has]; exact hx) (CongArms.typed hB has h')
  | _, _, _, .for he hb => fun h => by
    cases h with | «for» hwf h h' hfit => exact .for hwf (Cong.typed hB he h) (Cong.typed hB hb h') hfit
  | _, _, _, .raise he => fun h => by
    cases h with | raise hE h hfit => exact .raise hE (Cong.typed hB he h) hfit
  | _, _, _, .try he => fun h => by cases h with | «try» h => exact .try (Cong.typed hB he h)
  | _, _, _, .tryCatch he hh => fun h => by
    cases h with
    | tryCatch hwE hw h hf h' hf' => exact .tryCatch hwE hw (Cong.typed hB he h) hf (Cong.typed hB hh h') hf'
  | _, _, _, .while hc hb => fun h => by
    cases h with | «while» h hf h' hf' => exact .while (Cong.typed hB hc h) hf (Cong.typed hB hb h') hf'
  | _, _, _, .loop hb => fun h => by
    cases h with
    | loopBreaks h hf => exact .loopBreaks (Cong.typed hB hb h) hf
    | loopForever h hf => exact .loopForever (Cong.typed hB hb h) hf
  | _, _, _, .return he => fun h => by
    cases h with | «return» h hf => exact .return (Cong.typed hB he h) hf
  | _, _, _, .perform he => fun h => by
    cases h with
    | perform hne hop hA hB' hr hm h hf => exact .perform hne hop hA hB' hr hm (Cong.typed hB he h) hf
    | resume hr hB' hR h hf => exact .resume hr hB' hR (Cong.typed hB he h) hf
  | _, _, _, .withH hh hb => fun h => by
    cases h with
    | withH hne he h hr hf h' ho => exact .withH hne he (Cong.typed hB hh h) hr hf (Cong.typed hB hb h') ho
    | withControl hne he h hr hf h' hfit hg ho =>
      exact .withControl hne he (Cong.typed hB hh h) hr hf (Cong.typed hB hb h') hfit hg ho
  | _, _, _, .held _ hb => fun h => by
    cases h with | held hnd hwf h h' hv => exact .held hnd hwf h (Cong.typed hB hb h') hv

theorem CongAll.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {es es' : List Expr},
    CongAll S B σ es es' →
    ∀ {Γ fx τs}, ExprsFit D s Γ fx es τs → ExprsFit D s Γ fx es' τs
  | _, _, _, .nil => id
  | _, _, _, .cons he hes => fun h => by
    cases h with | cons h hf h' => exact .cons (Cong.typed hB he h) hf (CongAll.typed hB hes h')

theorem CongFields.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' →
    ∀ {Γ fx τs}, FieldsFit D s Γ fx fs τs → FieldsFit D s Γ fx fs' τs
  | _, _, _, .nil => fun _ => .nil
  | _, _, _, .cons he hes => fun h => by
    cases h with | cons hl h hf h' => exact .cons hl (Cong.typed hB he h) hf (CongFields.typed hB hes h')

theorem CongArgs.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {as as' : List Arg}, CongArgs S B σ as as' →
    ∀ {Γ fx ps}, ArgsFit D s Γ fx as ps → ArgsFit D s Γ fx as' ps
  | _, _, _, .nil => id
  | _, _, _, .value _ he has => fun h => by
    cases h with | value hm h hf h' => exact .value hm (Cong.typed hB he h) hf (CongArgs.typed hB has h')
  | _, _, _, .inout hp has => fun h => by
    cases h with
    | inout h h' =>
      cases h with | mk hl h => exact .inout (.mk hl (CongPath.typed hB hp h)) (CongArgs.typed hB has h')

theorem CongPath.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {p p' : List Projection}, CongPath S B σ p p' →
    ∀ {Γ fx τ τ'}, PathFits D s Γ fx τ p τ' → PathFits D s Γ fx τ p' τ'
  | _, _, _, .nil => id
  | _, _, _, .field hp => fun h => by
    cases h with
    | field hr hl hf h => exact .field hr hl hf (CongPath.typed hB hp h)
    | elem hf h => exact .elem hf (CongPath.typed hB hp h)
    | boundField hq hf h => exact .boundField hq hf (CongPath.typed hB hp h)
  | _, _, _, .index hi hp => fun h => by
    cases h with | index h hf h' => exact .index (Cong.typed hB hi h) hf (CongPath.typed hB hp h')

theorem CongArms.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {as as' : List Stilt.Arm}, CongArms S B σ as as' →
    ∀ {Γ fx τ τ'}, ArmsFit D s Γ fx as τ τ' → ArmsFit D s Γ fx as' τ τ'
  | _, _, _, .nil => fun _ => .nil
  | _, _, _, .cons hg hb has => fun h => by
    cases h with
    | cons hp hbs hnd h h' hf h'' =>
      exact .cons hp hbs hnd (CongGuard.typed hB hg h) (Cong.typed hB hb h') hf (CongArms.typed hB has h'')

theorem CongGuard.typed (hB : ∀ σ e e', B σ e e' → Keeps D s e e') : ∀ {σ : Known} {g g' : Option Expr}, CongGuard S B σ g g' →
    ∀ {Γ fx}, GuardFits D s Γ fx g → GuardFits D s Γ fx g'
  | _, _, _, .none => id
  | _, _, _, .some hg => fun h => by cases h with | some h hf => exact .some (Cong.typed hB hg h) hf

end

end

/-! ## The foldings of a build keep types -/

section

variable {D : Decls} {s : RowScope}

/-- An expression that fits a type wherever it is, as a literal does. -/
def FitsAnywhere (D : Decls) (s : RowScope) (e : Expr) (τ : Ty) : Prop :=
  ∀ Γ fx, ∃ σ, HasType D s Γ fx e σ ∧ Fits σ τ

/-- An expression that names no variable, as a literal does: no parameter escapes from it
(effects.no-escape). -/
def _root_.Stilt.Expr.Nameless (D : Decls) (e : Expr) : Prop := ∀ N, e.noEscape D N false = true

/-- Literals for the parts that a pattern binds, each with the type of its part. -/
inductive PartsFit (D : Decls) (s : RowScope) : List (Ty × Expr) → List Ty → Prop
  | nil : PartsFit D s [] []
  | cons {τ : Ty} {e : Expr} {es : List (Ty × Expr)} {τs : List Ty} :
      τ.WellFormed s → FitsAnywhere D s e τ → PartsFit D s es τs → PartsFit D s ((τ, e) :: es) (τ :: τs)

/-- A type of what runs, read by a `let` that names its value. -/
theorem typed_letIt {Γ : Ctx} {fx : Effects} {x : Name} {τ σ : Ty} {a : Expr} (hwf : τ.WellFormed s)
    (h : HasType D s Γ fx a σ) (hf : Fits σ τ) : HasType D s Γ fx (.letIn x τ a (.var x)) τ :=
  .letIn hwf h hf (.var (show (Γ.bind x ⟨τ, false⟩).lookup x = some ⟨τ, false⟩ by
    simp [Ctx.bind, Ctx.lookup]))

theorem typed_unroll {Γ : Ctx} {fx : Effects} {x : Name} {τ σ : Ty} {b : Expr} (hwf : τ.WellFormed s)
    (h : HasType D s (Γ.bind x ⟨τ, false⟩) fx b σ) (hf : Fits σ .unit) : ∀ {es : List Expr},
    (∀ e ∈ es, FitsAnywhere D s e τ) → HasType D s Γ fx (unroll x τ b es) .unit
  | [], _ => .unit
  | e :: _, hes =>
    let ⟨_, he, hfe⟩ := hes e (by simp) Γ fx
    .seq (.letIn hwf he hfe h) hf (typed_unroll hwf h hf fun e he => hes e (List.mem_cons_of_mem _ he))

theorem typed_lets {fx : Effects} {b : Expr} {ρ : Ty} : ∀ {xs : List Name} {es : List (Ty × Expr)}
    {σs : List Ty} {Γ : Ctx}, PartsFit D s es σs →
    HasType D s (Γ.bindAll xs σs) fx b ρ → HasType D s Γ fx (lets xs es b) ρ
  | [], _, _, _, _, h => by simpa [lets, Ctx.bindAll] using h
  | _ :: _, _, _, _, .nil, h => by simpa [lets, Ctx.bindAll] using h
  | x :: xs, _, _, Γ, .cons (τ := τ) hwf he hes, h =>
    let ⟨_, he, hfe⟩ := he Γ fx
    .letIn hwf he hfe (typed_lets (Γ := Γ.bind x ⟨τ, false⟩) hes h)

/-- The arm that a value takes is typed as its `match` types it. -/
theorem typed_takes {Γ : Ctx} {fx : Effects} {v : Value} {arms : List Stilt.Arm} {xs : List Name}
    {us : List Value} {b : Expr} {σ τ : Ty} (ht : Takes v arms xs us b)
    (h : ArmsFit D s Γ fx arms σ τ) : ∃ q σs ρ, PatFits D q σ σs ∧ q.matchOn v = some us ∧
      HasType D s (Γ.bindAll xs σs) fx b ρ ∧ Fits ρ τ := by
  induction ht with
  | here hq _ => cases h with | cons hp _ _ _ hb hf _ => exact ⟨_, _, _, hp, hq, hb, hf⟩
  | next _ _ ih => cases h with | cons _ _ _ _ _ _ h => exact ih h

/-- A folding whose literals have the types of what they stand for: a loop's elements that of
its variable, and the parts of a matched value those that the pattern gives its names, a literal
for each. No literal names a variable (`Lifts.nameless`). -/
inductive TFold (D : Decls) (s : RowScope) (D' : Decls) (wb : WriteBack) (C : Nat) (σ : Known) :
    Expr → Expr → Prop
  | «if» {c a b e' : Expr} {τ : Ty} : Fold D D' wb C σ (.if c τ a b) e' →
      TFold D s D' wb C σ (.if c τ a b) e'
  | «for» {x : Name} {τ : Ty} {e b : Expr} {es : List Expr} :
      Fold D D' wb C σ (.for x τ e b) (unroll x τ b es) → b.exits false true = true →
      (∀ e ∈ es, FitsAnywhere D s e τ) → (∀ e ∈ es, e.Nameless D) →
      TFold D s D' wb C σ (.for x τ e b) (unroll x τ b es)
  | «match» {e b : Expr} {τ : Ty} {v : Value} {arms : List Stilt.Arm} {xs : List Name}
      {us : List Value} {es : List (Ty × Expr)} {y : Name} :
      Fold D D' wb C σ (.match e τ arms) (.letIn y τ (lets xs es b) (.var y)) →
      Takes v arms xs us b →
      (∀ Γ fx σ, HasType D s Γ fx e σ → ∀ q σs, PatFits D q σ σs → q.matchOn v = some us →
        PartsFit D s es σs) → xs.length = es.length → (∀ p ∈ es, p.2.Nameless D) →
      TFold D s D' wb C σ (.match e τ arms) (.letIn y τ (lets xs es b) (.var y))

theorem TFold.fold {D' : Decls} {wb : WriteBack} {C : Nat} {σ : Known} {e e' : Expr}
    (h : TFold D s D' wb C σ e e') : Fold D D' wb C σ e e' := by
  cases h <;> assumption

/-- **A folding of staged code keeps its type and its row** (meta.annotated-code): the branch,
the turns and the arm that stay are typed as they were. -/
theorem TFold.typed {D' : Decls} {wb : WriteBack} {C : Nat} {σ : Known} {e e' : Expr}
    (h : TFold D s D' wb C σ e e') : Keeps D s e e' := by
  intro Γ fx τ ht
  cases h with
  | «if» h =>
    cases h with
    | ifTrue _ _ => cases ht with | «if» hwf _ _ h hf _ _ => exact typed_letIt hwf h hf
    | ifFalse _ _ => cases ht with | «if» hwf _ _ _ _ h hf => exact typed_letIt hwf h hf
  | «for» _ hb hes _ =>
    cases ht with
    | «for» hwf _ h hf => exact typed_unroll hwf (HasType.ofLoop h hb) hf hes
  | «match» _ hta hes _ _ =>
    cases ht with
    | «match» hwf he _ harms =>
      obtain ⟨q, σs, ρ, hp, hq, hb, hf⟩ := typed_takes hta harms
      exact typed_letIt hwf (typed_lets (hes _ _ _ he q σs hp hq) hb) hf

/-- `f` folds each body of `p`, and the literals it writes have the types they stand for. -/
structure TFolding (s : FnDecl → RowScope) (wb : WriteBack) (C : Nat) (f : Expr → Expr)
    (p : Program) : Prop where
  fns : ∀ d ∈ p.decls.fns, Cong (KnownInit p.decls wb C)
    (TFold p.decls (s d) (p.mapBodies f).decls wb C) [] d.body (f d.body)
  main : Cong (KnownInit p.decls wb C) (TFold p.decls .closed (p.mapBodies f).decls wb C) []
    p.main (f p.main)

/-- **A program stays well typed once its staged code is folded** (meta.erasure and
meta.annotated-code): each function's folded body has the function's result type in its row, and
`main`'s has its own, at the program's declarations. -/
theorem folding_typed {scopeOf : FnDecl → RowScope} {wb : WriteBack} {C : Nat} {f : Expr → Expr}
    {p : Program} (h : TFolding scopeOf wb C f p) (hp : p.TypedIn scopeOf) :
    (∀ d ∈ p.decls.fns, FnDecl.WellTyped p.decls (scopeOf d) { d with body := f d.body }) ∧
      ∃ σ, HasType p.decls .closed [] (Effects.body p.row .unit) (f p.main) σ ∧ Fits σ .unit :=
  ⟨fun d hd => let ⟨σ, hb, hf⟩ := hp.fns d hd
      ⟨σ, Cong.typed (fun _ _ _ h => h.typed) (h.fns d hd) hb, hf⟩,
    let ⟨σ, hb, hf⟩ := hp.main
    ⟨σ, Cong.typed (fun _ _ _ h => h.typed) h.main hb, hf⟩⟩

/-- A typed folding is a folding, so its program runs as `p` does. -/
theorem TFolding.folding {scopeOf : FnDecl → RowScope} {wb : WriteBack} {C : Nat} {f : Expr → Expr}
    {p : Program} (h : TFolding scopeOf wb C f p) : Folding wb C f p :=
  ⟨fun d hd => (h.fns d hd).imp fun _ _ _ h => h.fold, h.main.imp fun _ _ _ h => h.fold⟩

end

end Stilt.Staging
