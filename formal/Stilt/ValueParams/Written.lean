import Stilt.ValueParams.Kinds
import Stilt.ValueParams.Gather

/-!
# The types a body writes

The types that a body writes, or that inference gives it, with the arguments of each use of a
function in it (`Expr.written`), and what becomes of them in an instance, whose type parameters,
value parameters and row variables are replaced: an instance writes the instances of what the body
writes, and each is again a type, with arguments that its parameters take (generics.value-arguments
and generics.value-argument-names).
-/

namespace Stilt

/-- What a body writes: a type, a use of a function with its arguments, or a trait's method at a
type. -/
inductive Written where
  | type (τ : Ty)
  /-- A function named at the arguments of its type and value parameters, and at the rows of its
  row variables, which inference finds (types.no-type-arguments and
  generics.value-parameter-inference). -/
  | uses (fn : Name) (args : List Ty) (rows : List Row)
  | method (trait name : Name) (τ : Ty)
  /-- The type of the cell that `Shared.new` makes, whose rows no instance of a row variable
  changes (`Expr.substRows`). -/
  | cell (τ : Ty)

/-- What a body writes, at each of its expressions, closure literals' bodies among them. The type
of a call's result, which is its function's, is left out. -/
def Expr.written (e : Expr) : List Written :=
  e.gather (fun _ _ _ => ()) (fun _ e => match e with
    | .record R τs _ => [.type (.record R τs)]
    | .variant T τs _ _ => [.type (.variant T τs)]
    | .op (.world (.sharedNew u)) _ => [.cell u]
    | .fnRef f τs ρs => [.uses f τs ρs]
    | .method t m τ => [.method t m τ]
    | .closure ps r ρ _ => [.type (.fn (ps.map Param.sig) r ρ)]
    | .list τ _ | .letIn _ τ _ _ | .varIn _ τ _ _ | .for _ τ _ _ | .if _ τ _ _ | .match _ τ _ =>
      [.type τ]
    | .tryCatch _ E _ _ τ => [.type E, .type τ]
    | .held ns _ _ => ns.map fun n => .type n.2
    | _ => []) ()

/-- What a body writes, with its type and value parameters replaced. -/
def Written.substTys (s : TySubst) : Written → Written
  | .type τ => .type (τ.substTys s)
  | .uses f τs ρs => .uses f (substTyList s τs) ρs
  | .method t m τ => .method t m (τ.substTys s)
  | .cell τ => .cell (τ.substTys s)

/-- What a body writes, with its row variables replaced. -/
def Written.substRows (s : RowSubst) : Written → Written
  | .type τ => .type (τ.substRows s)
  | .uses f τs ρs => .uses f (substTysRows s τs) (ρs.map (Row.substRows s))
  | .method t m τ => .method t m (τ.substRows s)
  | .cell τ => .cell τ

/-- Whether what a body writes is a type, or gives a function of the program arguments that its
parameters take, where the parameters `ps` are in scope. -/
def Written.kinded (D : Decls) (ps : List TypeParam) : Written → Bool
  | .type τ | .method _ _ τ | .cell τ => τ.kinded D ps
  | .uses f τs ρs =>
    match D.fn? f with
    | some d => argsKinded D ps d.typeParams τs && ρs.all (Row.kinded D)
    | none => false

/-! ## Instances of what a body writes -/

/-- An instance writes the instances of what its body writes. -/
theorem Expr.written_substTys (s : TySubst) (e : Expr) :
    (e.substTys s).written = e.written.map (Written.substTys s) :=
  Expr.gather_substTys _ _ (Written.substTys s) s (fun e => by
    cases e <;> try rfl
    case op o es => cases o <;> try rfl
                    rename_i k; cases k <;> rfl
    case closure ps r ρ b => simp only [Expr.substTys, Written.substTys, Ty.substTys, map_sig_substTys, List.map]
    case assign p v => obtain ⟨_, _⟩ := p; rfl
    case held ns hs b => simp [Expr.substTys, Written.substTys, Function.comp_def]) e

private theorem map_sig_substRows (s : RowSubst) : ∀ ps : List Param,
    (ps.map (Param.substRows s)).map Param.sig = substParamRows s (ps.map Param.sig)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, map_sig_substRows s ps]
    rfl

/-- A body with its row variables replaced writes what it writes with them replaced. -/
theorem Expr.written_substRows (s : RowSubst) (e : Expr) :
    (e.substRows s).written = e.written.map (Written.substRows s) :=
  Expr.gather_substRows _ _ (Written.substRows s) s (fun e => by
    cases e <;> try rfl
    case op o es => cases o <;> try rfl
                    rename_i k; cases k <;> rfl
    case closure ps r ρ b => simp only [Expr.substRows, Written.substRows, Ty.substRows, map_sig_substRows, List.map]
    case assign p v => obtain ⟨_, _⟩ := p; rfl
    case held ns hs b => simp [Expr.substRows, Written.substRows, Function.comp_def]) e

/-! ## The kinds of an instance -/

section

variable {D : Decls}

/-- The rows that instantiate row variables, each of whose error types is a type. -/
def RowSubst.Kinded (D : Decls) (s : RowSubst) : Prop := ∀ v ρ, s.lookup v = some ρ → Row.kinded D ρ

theorem Ty.valueOf_substRows (s : RowSubst) {ps : List TypeParam} {a υ : Ty}
    (h : a.valueOf ps υ = true) : (a.substRows s).valueOf ps υ = true := by
  cases a <;> first | exact h | simp [Ty.valueOf] at h

/-- The first error type that the rows of a row's variables bring is that of one of them. -/
private theorem raise_of_findSome {s : RowSubst} {E : Ty} : ∀ {vs : List Name},
    vs.findSome? (fun v => (s.lookup v).bind (·.raise)) = some E →
      ∃ v ρ, s.lookup v = some ρ ∧ ρ.raise = some E := by
  intro vs h
  obtain ⟨v, -, hv⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨ρ, hl, hr⟩ := Option.bind_eq_some_iff.1 hv
  exact ⟨v, ρ, hl, hr⟩

mutual

/-- A type stays one when rows whose error types are types take the place of its row variables,
which leave every constructor's arguments as many and each of its kind. -/
theorem Ty.kinded_substRows {s : RowSubst} (hs : s.Kinded D) (ps : List TypeParam) :
    ∀ τ : Ty, τ.kinded D ps = true → (τ.substRows s).kinded D ps = true
  | .int _, h | .float _, h | .bool, h | .str, h | .unit, h | .never, h | .param _, h
  | .value _, h => h
  | .list τ, h | .set τ, h | .view τ, h | .shared τ, h => by
    simp only [Ty.kinded, Ty.substRows] at h ⊢
    exact Ty.kinded_substRows hs ps τ h
  | .tuple τs, h => by
    simp only [Ty.kinded, Ty.substRows] at h ⊢
    exact tysKinded_substRows hs ps τs h
  | .map κ τ, h => by
    simp only [Ty.kinded, Ty.substRows, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substRows hs ps κ h.1, Ty.kinded_substRows hs ps τ h.2⟩
  | .record R args, h => by
    simp only [Ty.kinded, Ty.substRows] at h ⊢
    cases hR : D.record? R with
    | none => simp [hR] at h
    | some r => rw [hR] at h; exact argsKinded_substRows hs ps r.params args h
  | .variant T args, h => by
    simp only [Ty.kinded, Ty.substRows] at h ⊢
    cases hT : D.variant? T with
    | none => simp [hT] at h
    | some t => rw [hT] at h; exact argsKinded_substRows hs ps t.params args h
  | .fn qs r ρ, h => by
    simp only [Ty.kinded, Ty.substRows, Bool.and_eq_true] at h ⊢
    exact ⟨⟨paramTysKinded_substRows hs ps qs h.1.1, Ty.kinded_substRows hs ps r h.1.2⟩,
      Row.kinded_substRows hs ρ h.2⟩

theorem tysKinded_substRows {s : RowSubst} (hs : s.Kinded D) (ps : List TypeParam) :
    ∀ τs : List Ty, tysKinded D ps τs = true → tysKinded D ps (substTysRows s τs) = true
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [tysKinded, substTysRows, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substRows hs ps τ h.1, tysKinded_substRows hs ps τs h.2⟩

theorem argsKinded_substRows {s : RowSubst} (hs : s.Kinded D) (ps : List TypeParam) :
    ∀ (qs : List TypeParam) (as : List Ty), argsKinded D ps qs as = true →
      argsKinded D ps qs (substTysRows s as) = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [argsKinded] at h
  | _ :: _, [], h => by simp [argsKinded] at h
  | q :: qs, a :: as, h => by
    simp only [substTysRows, argsKinded, Bool.and_eq_true] at h ⊢
    refine ⟨?_, argsKinded_substRows hs ps qs as h.2⟩
    cases hv : q.value with
    | none => simp only [hv] at h ⊢; exact Ty.kinded_substRows hs ps a h.1
    | some υ => simp only [hv] at h ⊢; exact Ty.valueOf_substRows s h.1

theorem paramTysKinded_substRows {s : RowSubst} (hs : s.Kinded D) (ps : List TypeParam) :
    ∀ qs : List (Mode × Ty), paramTysKinded D ps qs = true →
      paramTysKinded D ps (substParamRows s qs) = true
  | [], _ => rfl
  | (_, τ) :: qs, h => by
    simp only [paramTysKinded, substParamRows, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.kinded_substRows hs ps τ h.1, paramTysKinded_substRows hs ps qs h.2⟩

theorem Row.kinded_substRows {s : RowSubst} (hs : s.Kinded D) :
    ∀ ρ : Row, Row.kinded D ρ = true → Row.kinded D (ρ.substRows s) = true
  | ⟨_, some E, _, _, _⟩, h => by
    simp only [Row.kinded] at h
    simpa [Row.kinded, Row.substRows] using Ty.kinded_substRows hs [] E h
  | ⟨io, none, vs, es, rs⟩, _ => by
    simp only [Row.substRows]
    cases hf : vs.findSome? (fun v => (s.lookup v).bind (·.raise)) with
    | none => simp [Row.kinded]
    | some E =>
      obtain ⟨v, ρ, hl, hr⟩ := raise_of_findSome hf
      have := hs v ρ hl
      obtain ⟨_, _, _, _, _⟩ := ρ
      simp only at hr
      subst hr
      simpa [Row.kinded] using this

end

/-- What a body writes, with its parameters replaced by arguments that they take, is a type, or
gives a function arguments that its parameters take. -/
theorem Written.kinded_substTys {ps ps' : List TypeParam} {s : TySubst} (hs : s.Kinded D ps ps') :
    ∀ w : Written, w.kinded D ps = true → (w.substTys s).kinded D ps' = true
  | .type τ, h | .method _ _ τ, h | .cell τ, h => Ty.kinded_substTys hs τ h
  | .uses f τs ρs, h => by
    simp only [Written.kinded, Written.substTys] at h ⊢
    cases hf : D.fn? f with
    | none => simp [hf] at h
    | some d =>
      simp only [hf, Bool.and_eq_true] at h ⊢
      exact ⟨argsKinded_substTys hs _ _ h.1, h.2⟩

theorem Written.kinded_substRows {ps : List TypeParam} {s : RowSubst} (hs : s.Kinded D) :
    ∀ w : Written, w.kinded D ps = true → (w.substRows s).kinded D ps = true
  | .type τ, h | .method _ _ τ, h => Ty.kinded_substRows hs ps τ h
  | .cell _, h => h
  | .uses f τs ρs, h => by
    simp only [Written.kinded, Written.substRows] at h ⊢
    cases hf : D.fn? f with
    | none => simp [hf] at h
    | some d =>
      simp only [hf, Bool.and_eq_true, List.all_map] at h ⊢
      refine ⟨argsKinded_substRows hs ps _ _ h.1, List.all_eq_true.2 fun ρ hρ => ?_⟩
      exact Row.kinded_substRows hs ρ (List.all_eq_true.1 h.2 ρ hρ)

/-- Rows whose error types are types, one for each row variable, instantiate them. -/
theorem RowSubst.kinded_zip {vs : List Name} {ρs : List Row} (h : ρs.all (Row.kinded D) = true) :
    RowSubst.Kinded D (vs.zip ρs) := fun _ ρ hl =>
  List.all_eq_true.1 h ρ (List.of_mem_zip (mem_of_lookup hl)).2

end

end Stilt
