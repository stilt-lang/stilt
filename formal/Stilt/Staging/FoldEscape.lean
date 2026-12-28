import Stilt.Staging.Lift
import Stilt.Staging.Shell

/-!
# Folding lets nothing escape

A non-escaping parameter may only be called, or given to a parameter that is non-escaping too
(effects.no-escape). A folding of staged code writes a branch, the turns of a loop or an arm where the
form stood, with literals that name no variable. So no parameter escapes from the folded body when none
escapes from the body: `folded_noEscape`.
-/

namespace Stilt.Staging

section

variable {D D' : Decls}

theorem Shell.passing (h : Shell D D') (f : Expr) : D'.passing f = D.passing f := by
  cases f <;> try rfl
  rename_i f _ _
  have := congrArg (Option.map (·.params)) (h.fns f)
  simp only [Option.map_map, Function.comp_def] at this
  simp only [Decls.passing]
  cases hd : D.fn? f <;> cases hd' : D'.fn? f <;> simp_all

/-! ## The rule reads no body -/

mutual

theorem noEscape_shell (h : Shell D D') : ∀ (e : Expr) (N : List Name) (a : Bool), e.noEscape D' N a = e.noEscape D N a
  | .var _, _, _ | .move _, _, _ | .int _, _, _ | .bool _, _, _ | .unit, _, _ | .break, _, _ | .continue, _, _
  | .fnRef .., _, _ | .method .., _, _ => by simp only [Expr.noEscape]
  | .record _ _ fs, N, _ => by simp only [Expr.noEscape, fieldsNoEscape_shell h fs N]
  | .variant _ _ _ es, N, _ | .list _ es, N, _ | .op _ es, N, _ | .view es, N, _ => by
    simp only [Expr.noEscape, exprsNoEscape_shell h es N]
  | .field e _, N, _ | .raise e, N, _ | .perform _ e, N, _ | .try e, N, _ | .form _ e, N, _ | .loop e, N, _
  | .return e, N, _ => by simp only [Expr.noEscape, noEscape_shell h e N false]
  | .index a b, N, _ | .seq a b, N, _ | .withH _ _ a b, N, _ | .while a b, N, _ => by
    simp only [Expr.noEscape, noEscape_shell h a N false, noEscape_shell h b N false]
  | .closure ps _ _ b, N, _ => by simp only [Expr.noEscape, noEscape_shell h b _ false]
  | .call f as _, N, _ => by simp only [Expr.noEscape, noEscape_shell h f N true, h.passing, argsNoEscape_shell h as]
  | .letIn _ _ a b, N, _ | .varIn _ _ a b, N, _ | .for _ _ a b, N, _ | .tryCatch a _ _ b _, N, _ => by
    simp only [Expr.noEscape, noEscape_shell h a N false, noEscape_shell h b _ false]
  | .held _ hs b, N, _ => by simp only [Expr.noEscape, exprsNoEscape_shell h hs N, noEscape_shell h b _ false]
  | .assign ⟨_, p⟩ e, N, _ => by simp only [Expr.noEscape, pathNoEscape_shell h p N, noEscape_shell h e N false]
  | .if c _ a b, N, _ => by
    simp only [Expr.noEscape, noEscape_shell h c N false, noEscape_shell h a N false, noEscape_shell h b N false]
  | .match e _ as, N, _ => by simp only [Expr.noEscape, noEscape_shell h e N false, armsNoEscape_shell h as N]

theorem exprsNoEscape_shell (h : Shell D D') : ∀ (es : List Expr) (N : List Name),
    exprsNoEscape D' N es = exprsNoEscape D N es
  | [], _ => rfl
  | e :: es, N => by simp only [exprsNoEscape, noEscape_shell h e N false, exprsNoEscape_shell h es N]

theorem fieldsNoEscape_shell (h : Shell D D') : ∀ (fs : List (Name × Expr)) (N : List Name),
    fieldsNoEscape D' N fs = fieldsNoEscape D N fs
  | [], _ => rfl
  | (_, e) :: fs, N => by simp only [fieldsNoEscape, noEscape_shell h e N false, fieldsNoEscape_shell h fs N]

theorem argsNoEscape_shell (h : Shell D D') : ∀ (as : List Arg) (N : List Name) (ps : List Bool),
    argsNoEscape D' N ps as = argsNoEscape D N ps as
  | [], _, _ => by simp only [argsNoEscape]
  | .value e :: as, N, ps => by simp only [argsNoEscape, noEscape_shell h e N _, argsNoEscape_shell h as N]
  | .inout ⟨_, p⟩ :: as, N, ps => by simp only [argsNoEscape, pathNoEscape_shell h p N, argsNoEscape_shell h as N]

theorem pathNoEscape_shell (h : Shell D D') : ∀ (p : List Projection) (N : List Name),
    pathNoEscape D' N p = pathNoEscape D N p
  | [], _ => rfl
  | .field _ :: p, N => by simp only [pathNoEscape, pathNoEscape_shell h p N]
  | .index i :: p, N => by simp only [pathNoEscape, noEscape_shell h i N false, pathNoEscape_shell h p N]

theorem armsNoEscape_shell (h : Shell D D') : ∀ (as : List Stilt.Arm) (N : List Name),
    armsNoEscape D' N as = armsNoEscape D N as
  | [], _ => rfl
  | ⟨_, bs, g, b⟩ :: as, N => by
    simp only [armsNoEscape, guardNoEscape_shell h g _, noEscape_shell h b _ false, armsNoEscape_shell h as N]

theorem guardNoEscape_shell (h : Shell D D') : ∀ (g : Option Expr) (N : List Name),
    guardNoEscape D' N g = guardNoEscape D N g
  | none, _ => rfl
  | some g, N => by simp only [guardNoEscape, noEscape_shell h g N false]

end

end

/-! ## A rewriting that lets nothing escape -/

/-- A rewriting of code from which nothing escapes to such code. Neither names a function as a callee. -/
structure Tight (D : Decls) (e e' : Expr) : Prop where
  noEscape : ∀ N a, e.noEscape D N a = true → e'.noEscape D N a = true
  callee : D.passing e = [] ∧ D.passing e' = []

section

variable {D : Decls} {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop}

theorem Cong.passing (hB : ∀ σ e e', B σ e e' → Tight D e e') {σ : Known} {e e' : Expr} (h : Cong S B σ e e') :
    D.passing e' = D.passing e := by
  cases h with
  | base h => rw [(hB _ _ _ h).callee.1, (hB _ _ _ h).callee.2]
  | _ => rfl

mutual

theorem Cong.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {e e' : Expr}, Cong S B σ e e' →
    ∀ (N : List Name) (a : Bool), e.noEscape D N a = true → e'.noEscape D N a = true
  | _, _, _, .base h, N, a, hn => (hB _ _ _ h).noEscape N a hn
  | _, _, _, .leaf _, _, _, hn => hn
  | _, _, _, .form _, _, _, hn => hn
  | _, _, _, .record h, N, _, hn => by simp only [Expr.noEscape] at hn ⊢; exact CongFields.noEscape hB h N hn
  | _, _, _, .variant h, N, _, hn | _, _, _, .list h, N, _, hn | _, _, _, .op h, N, _, hn
  | _, _, _, .view h, N, _, hn => by simp only [Expr.noEscape] at hn ⊢; exact CongAll.noEscape hB h N hn
  | _, _, _, .field h, N, _, hn | _, _, _, .raise h, N, _, hn | _, _, _, .try h, N, _, hn
  | _, _, _, .loop h, N, _, hn | _, _, _, .return h, N, _, hn | _, _, _, .perform h, N, _, hn => by
    simp only [Expr.noEscape] at hn ⊢; exact Cong.noEscape hB h N false hn
  | _, _, _, .index h₁ h₂, N, _, hn | _, _, _, .seq h₁ h₂, N, _, hn | _, _, _, .while h₁ h₂, N, _, hn
  | _, _, _, .withH h₁ h₂, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h₁ N false hn.1, Cong.noEscape hB h₂ N false hn.2⟩
  | _, _, _, .call hf has, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB hf N true hn.1, Cong.passing hB hf ▸ CongArgs.noEscape hB has N _ hn.2⟩
  | _, _, _, .letIn h₁ h₂, N, _, hn | _, _, _, .varIn h₁ h₂, N, _, hn | _, _, _, .for h₁ h₂, N, _, hn
  | _, _, _, .tryCatch h₁ h₂, N, _, hn | _, _, _, .letKnown _ h₁ _ _ h₂, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h₁ N false hn.1, Cong.noEscape hB h₂ _ false hn.2⟩
  | _, _, _, .assign hp he, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨hn.1.1, CongPath.noEscape hB hp N hn.1.2⟩, Cong.noEscape hB he N false hn.2⟩
  | _, _, _, .ite hc ha hb, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨Cong.noEscape hB hc N false hn.1.1, Cong.noEscape hB ha N false hn.1.2⟩, Cong.noEscape hB hb N false hn.2⟩
  | _, _, _, .match he has, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB he N false hn.1, CongArms.noEscape hB has N hn.2⟩
  | _, _, _, .held _ hb, N, _, hn => by
    simp only [Expr.noEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨hn.1, Cong.noEscape hB hb _ false hn.2⟩

theorem CongAll.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {es es' : List Expr},
    CongAll S B σ es es' → ∀ N, exprsNoEscape D N es = true → exprsNoEscape D N es' = true
  | _, _, _, .nil, _, hn => hn
  | _, _, _, .cons h hs, N, hn => by
    simp only [exprsNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h N false hn.1, CongAll.noEscape hB hs N hn.2⟩

theorem CongFields.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {fs fs' : List (Name × Expr)},
    CongFields S B σ fs fs' → ∀ N, fieldsNoEscape D N fs = true → fieldsNoEscape D N fs' = true
  | _, _, _, .nil, _, hn => hn
  | _, _, _, .cons h hs, N, hn => by
    simp only [fieldsNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h N false hn.1, CongFields.noEscape hB hs N hn.2⟩

theorem CongArgs.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {as as' : List Arg},
    CongArgs S B σ as as' → ∀ N ps, argsNoEscape D N ps as = true → argsNoEscape D N ps as' = true
  | _, _, _, .nil, _, _, hn => hn
  | _, _, _, .value _ h hs, N, ps, hn => by
    simp only [argsNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h N _ hn.1, CongArgs.noEscape hB hs N _ hn.2⟩
  | _, _, _, .inout h hs, N, ps, hn => by
    simp only [argsNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨hn.1.1, CongPath.noEscape hB h N hn.1.2⟩, CongArgs.noEscape hB hs N _ hn.2⟩

theorem CongPath.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {p p' : List Projection},
    CongPath S B σ p p' → ∀ N, pathNoEscape D N p = true → pathNoEscape D N p' = true
  | _, _, _, .nil, _, hn => hn
  | _, _, _, .field h, N, hn => by simp only [pathNoEscape] at hn ⊢; exact CongPath.noEscape hB h N hn
  | _, _, _, .index h hs, N, hn => by
    simp only [pathNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨Cong.noEscape hB h N false hn.1, CongPath.noEscape hB hs N hn.2⟩

theorem CongArms.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {as as' : List Stilt.Arm},
    CongArms S B σ as as' → ∀ N, armsNoEscape D N as = true → armsNoEscape D N as' = true
  | _, _, _, .nil, _, hn => hn
  | _, _, _, .cons hg hb hs, N, hn => by
    simp only [armsNoEscape, Bool.and_eq_true] at hn ⊢
    exact ⟨⟨CongGuard.noEscape hB hg _ hn.1.1, Cong.noEscape hB hb _ false hn.1.2⟩, CongArms.noEscape hB hs N hn.2⟩

theorem CongGuard.noEscape (hB : ∀ σ e e', B σ e e' → Tight D e e') : ∀ {σ : Known} {g g' : Option Expr},
    CongGuard S B σ g g' → ∀ N, guardNoEscape D N g = true → guardNoEscape D N g' = true
  | _, _, _, .none, _, hn => hn
  | _, _, _, .some h, N, hn => by simp only [guardNoEscape] at hn ⊢; exact Cong.noEscape hB h N false hn

end

/-! ## What a folding writes -/

theorem removeAll_cons (N : List Name) (x : Name) (xs : List Name) :
    (N.removeAll [x]).removeAll xs = N.removeAll (x :: xs) := by
  simp only [List.removeAll, List.filter_filter]
  congr 1
  funext y
  simp [Bool.and_comm, Bool.not_or]

theorem passing_unroll {x : Name} {τ : Ty} {b : Expr} : ∀ es : List Expr, D.passing (unroll x τ b es) = []
  | [] => rfl
  | _ :: _ => rfl

theorem noEscape_letIt {N : List Name} {a : Bool} {x : Name} {τ : Ty} {e : Expr} (h : e.noEscape D N false = true) :
    (Expr.letIn x τ e (.var x)).noEscape D N a = true := by
  simp [Expr.noEscape, h, List.removeAll]

theorem noEscape_unroll {N : List Name} {x : Name} {τ : Ty} {b : Expr} (hb : b.noEscape D (N.removeAll [x]) false = true) :
    ∀ {es : List Expr} {a : Bool}, (∀ e ∈ es, e.Nameless D) → (unroll x τ b es).noEscape D N a = true
  | [], _, _ => rfl
  | e :: es, _, hes => by
    simp only [unroll, Expr.noEscape, Bool.and_eq_true]
    exact ⟨⟨hes e (by simp) N, hb⟩, noEscape_unroll hb fun e he => hes e (List.mem_cons_of_mem _ he)⟩

theorem noEscape_lets {b : Expr} : ∀ {xs : List Name} {es : List (Ty × Expr)} {N : List Name}, xs.length = es.length →
    (∀ p ∈ es, p.2.Nameless D) → b.noEscape D (N.removeAll xs) false = true → (lets xs es b).noEscape D N false = true
  | [], es, N, hl, _, hb => by
    cases es with
    | nil => simpa [lets, List.removeAll, List.filter_eq_self.2] using hb
    | cons => simp at hl
  | x :: xs, [], _, hl, _, _ => by simp at hl
  | x :: xs, (τ, e) :: es, N, hl, hes, hb => by
    simp only [lets, Expr.noEscape, Bool.and_eq_true]
    exact ⟨hes (τ, e) (by simp) N, noEscape_lets (by simpa using hl) (fun p hp => hes p (List.mem_cons_of_mem _ hp))
      (by rw [removeAll_cons]; exact hb)⟩

theorem noEscape_takes {v : Value} {arms : List Stilt.Arm} {xs : List Name} {us : List Value} {b : Expr}
    (ht : Takes v arms xs us b) {N : List Name} (h : armsNoEscape D N arms = true) :
    b.noEscape D (N.removeAll xs) false = true := by
  induction ht with
  | here _ _ => simp only [armsNoEscape, Bool.and_eq_true] at h; exact h.1.2
  | next _ _ ih => simp only [armsNoEscape, Bool.and_eq_true] at h; exact ih h.2

mutual

/-- **A literal names no variable**, so it is one that a folding may write. -/
theorem Lifts.nameless : ∀ {v : Value} {τ : Ty} {e : Expr}, Lifts v τ e → e.Nameless D
  | _, _, _, .int _, _ => rfl
  | _, _, _, .bool, _ => rfl
  | _, _, _, .unit, _ => rfl
  | _, _, _, .str, _ => rfl
  | _, _, _, .list h, N => by simp only [Expr.noEscape]; exact LiftsAll.nameless h N
  | _, _, _, .tuple _ h, N => by simp only [Expr.noEscape]; exact LiftsAll.nameless h N

theorem LiftsAll.nameless : ∀ {vs : List Value} {τs : List Ty} {es : List Expr}, LiftsAll vs τs es →
    ∀ N, exprsNoEscape D N es = true
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h hs, N => by
    simp only [exprsNoEscape, Bool.and_eq_true]
    exact ⟨Lifts.nameless h N, LiftsAll.nameless hs N⟩

end

/-- **A folding of staged code lets nothing escape** (effects.no-escape). -/
theorem TFold.tight {D' : Decls} {s : RowScope} {wb : WriteBack} {C : Nat} {σ : Known} {e e' : Expr}
    (h : TFold D s D' wb C σ e e') : Tight D e e' := by
  cases h with
  | «if» h =>
    cases h with
    | ifTrue _ _ => exact ⟨fun N a hn => by
        simp only [Expr.noEscape, Bool.and_eq_true] at hn; exact noEscape_letIt hn.1.2, rfl, rfl⟩
    | ifFalse _ _ => exact ⟨fun N a hn => by
        simp only [Expr.noEscape, Bool.and_eq_true] at hn; exact noEscape_letIt hn.2, rfl, rfl⟩
  | «for» _ _ _ hes =>
    refine ⟨fun N a hn => ?_, rfl, ?_⟩
    · simp only [Expr.noEscape, Bool.and_eq_true] at hn; exact noEscape_unroll hn.2 hes
    · exact passing_unroll _
  | «match» _ ht _ hl hes =>
    refine ⟨fun N a hn => ?_, rfl, rfl⟩
    simp only [Expr.noEscape, Bool.and_eq_true] at hn
    exact noEscape_letIt (noEscape_lets hl hes (noEscape_takes ht hn.2))

end

end Stilt.Staging
