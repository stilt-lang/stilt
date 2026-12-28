import Stilt.Staging.Known

/-!
# Rewriting code in place

`Cong S B σ e e'` says that `e'` is `e` with some of its parts rewritten by `B`, anywhere but
inside a closure literal and a form (`Expr.form`), each rewriting given what is known where it
stands. `S` says which initializers have a known value, which the rest of their block may then
use. `Stilt.Staging.Folding` gives the rewritings of a release build (meta.erasure), and the
lemmas here hold of any: code is its own rewriting, a rewriting read backwards is one of the
reversed `B`, and instantiating both sides keeps it.

A closure's body is left alone because a closure is a value that holds its body, so rewriting
one would change values that the program can't tell apart but the model does.
-/

namespace Stilt.Staging

/-- Code without a part that `Cong` rewrites. -/
def isLeaf : Expr → Bool
  | .var _ | .move _ | .int _ | .bool _ | .unit | .fnRef _ _ _ | .method _ _ _ | .closure _ _ _ _
  | .break | .continue => true
  | _ => false

section

variable (S : Known → Expr → Value → Prop) (B : Known → Expr → Expr → Prop)

mutual

/-- `e'` is `e` with parts rewritten by `B`. -/
inductive Cong : Known → Expr → Expr → Prop
  | base {σ e e'} : B σ e e' → Cong σ e e'
  | leaf {σ e} : isLeaf e = true → Cong σ e e
  | form {σ k m} : Cong σ m m → Cong σ (.form k m) (.form k m)
  | record {σ R args fs fs'} : CongFields σ fs fs' → Cong σ (.record R args fs) (.record R args fs')
  | variant {σ T args C es es'} : CongAll σ es es' → Cong σ (.variant T args C es) (.variant T args C es')
  | list {σ τ es es'} : CongAll σ es es' → Cong σ (.list τ es) (.list τ es')
  | op {σ o es es'} : CongAll σ es es' → Cong σ (.op o es) (.op o es')
  | view {σ es es'} : CongAll σ es es' → Cong σ (.view es) (.view es')
  | field {σ e e' f} : Cong σ e e' → Cong σ (.field e f) (.field e' f)
  | index {σ e e' i i'} : Cong σ e e' → Cong σ i i' → Cong σ (.index e i) (.index e' i')
  | call {σ f f' as as' τ} : Cong σ f f' → CongArgs σ as as' → Cong σ (.call f as τ) (.call f' as' τ)
  | letIn {σ x τ i i' b b'} : Cong σ i i' → Cong (σ.hide [x]) b b' →
      Cong σ (.letIn x τ i b) (.letIn x τ i' b')
  /-- A `let` of a value that is known: the rest of its block knows it, when nothing there writes
  the variable, which is immutable. -/
  | letKnown {σ x τ i v b b'} : S σ i v → Cong σ i i → x ∉ b.writes → x ∉ b'.writes →
      Cong ((x, v) :: σ.hide [x]) b b' → Cong σ (.letIn x τ i b) (.letIn x τ i b')
  | varIn {σ x τ i i' b b'} : Cong σ i i' → Cong (σ.hide [x]) b b' →
      Cong σ (.varIn x τ i b) (.varIn x τ i' b')
  | assign {σ x p p' e e'} : CongPath σ p p' → Cong σ e e' →
      Cong σ (.assign ⟨x, p⟩ e) (.assign ⟨x, p'⟩ e')
  | seq {σ a a' b b'} : Cong σ a a' → Cong σ b b' → Cong σ (.seq a b) (.seq a' b')
  | ite {σ c c' τ a a' b b'} : Cong σ c c' → Cong σ a a' → Cong σ b b' →
      Cong σ (.if c τ a b) (.if c' τ a' b')
  | «match» {σ e e' τ arms arms'} : Cong σ e e' → CongArms σ arms arms' →
      Cong σ (.match e τ arms) (.match e' τ arms')
  | «for» {σ x τ e e' b b'} : Cong σ e e' → Cong (σ.hide [x]) b b' →
      Cong σ (.for x τ e b) (.for x τ e' b')
  | raise {σ e e'} : Cong σ e e' → Cong σ (.raise e) (.raise e')
  | «try» {σ e e'} : Cong σ e e' → Cong σ (.try e) (.try e')
  | tryCatch {σ e e' E x h h' τ} : Cong σ e e' → Cong (σ.hide [x]) h h' →
      Cong σ (.tryCatch e E x h τ) (.tryCatch e' E x h' τ)
  | «while» {σ c c' b b'} : Cong σ c c' → Cong σ b b' → Cong σ (.while c b) (.while c' b')
  | loop {σ b b'} : Cong σ b b' → Cong σ (.loop b) (.loop b')
  | «return» {σ e e'} : Cong σ e e' → Cong σ (.return e) (.return e')
  | perform {σ op e e'} : Cong σ e e' → Cong σ (.perform op e) (.perform op e')
  | withH {σ E c h h' b b'} : Cong σ h h' → Cong σ b b' → Cong σ (.withH E c h b) (.withH E c h' b')
  | held {σ ns hs b b'} : CongAll σ hs hs → Cong (σ.hide (ns.map Prod.fst)) b b' →
      Cong σ (.held ns hs b) (.held ns hs b')

inductive CongAll : Known → List Expr → List Expr → Prop
  | nil {σ} : CongAll σ [] []
  | cons {σ e e' es es'} : Cong σ e e' → CongAll σ es es' → CongAll σ (e :: es) (e' :: es')

inductive CongFields : Known → List (Name × Expr) → List (Name × Expr) → Prop
  | nil {σ} : CongFields σ [] []
  | cons {σ f e e' fs fs'} : Cong σ e e' → CongFields σ fs fs' →
      CongFields σ ((f, e) :: fs) ((f, e') :: fs')

inductive CongArgs : Known → List Arg → List Arg → Prop
  | nil {σ} : CongArgs σ [] []
  /-- A last use of a variable stays one, and nothing becomes one. -/
  | value {σ e e' as as'} : (∀ v, Passed.ofArg e v = Passed.ofArg e' v) → Cong σ e e' →
      CongArgs σ as as' → CongArgs σ (.value e :: as) (.value e' :: as')
  | inout {σ x p p' as as'} : CongPath σ p p' → CongArgs σ as as' →
      CongArgs σ (.inout ⟨x, p⟩ :: as) (.inout ⟨x, p'⟩ :: as')

inductive CongPath : Known → List Projection → List Projection → Prop
  | nil {σ} : CongPath σ [] []
  | field {σ f p p'} : CongPath σ p p' → CongPath σ (.field f :: p) (.field f :: p')
  | index {σ i i' p p'} : Cong σ i i' → CongPath σ p p' →
      CongPath σ (.index i :: p) (.index i' :: p')

inductive CongArms : Known → List Stilt.Arm → List Stilt.Arm → Prop
  | nil {σ} : CongArms σ [] []
  | cons {σ q bs g g' b b' as as'} : CongGuard (σ.hide bs) g g' → Cong (σ.hide bs) b b' →
      CongArms σ as as' → CongArms σ (⟨q, bs, g, b⟩ :: as) (⟨q, bs, g', b'⟩ :: as')

inductive CongGuard : Known → Option Expr → Option Expr → Prop
  | none {σ} : CongGuard σ none none
  | some {σ g g'} : Cong σ g g' → CongGuard σ (some g) (some g')

end

end

variable {S : Known → Expr → Value → Prop} {B : Known → Expr → Expr → Prop}

/-! ## Code is its own rewriting -/

mutual

theorem Cong.refl : ∀ (e : Expr) (σ : Known), Cong S B σ e e
  | .var _, _ | .move _, _ | .int _, _ | .bool _, _ | .unit, _ | .fnRef .., _ | .method .., _
  | .closure .., _ | .break, _ | .continue, _ => .leaf rfl
  | .form _ m, σ => .form (Cong.refl m σ)
  | .record _ _ fs, σ => .record (CongFields.refl fs σ)
  | .variant _ _ _ es, σ => .variant (CongAll.refl es σ)
  | .list _ es, σ => .list (CongAll.refl es σ)
  | .op _ es, σ => .op (CongAll.refl es σ)
  | .view es, σ => .view (CongAll.refl es σ)
  | .field e _, σ => .field (Cong.refl e σ)
  | .index e i, σ => .index (Cong.refl e σ) (Cong.refl i σ)
  | .call f as _, σ => .call (Cong.refl f σ) (CongArgs.refl as σ)
  | .letIn _ _ i b, σ => .letIn (Cong.refl i σ) (Cong.refl b _)
  | .varIn _ _ i b, σ => .varIn (Cong.refl i σ) (Cong.refl b _)
  | .assign ⟨_, p⟩ e, σ => .assign (CongPath.refl p σ) (Cong.refl e σ)
  | .seq a b, σ => .seq (Cong.refl a σ) (Cong.refl b σ)
  | .if c _ a b, σ => .ite (Cong.refl c σ) (Cong.refl a σ) (Cong.refl b σ)
  | .match e _ arms, σ => .match (Cong.refl e σ) (CongArms.refl arms σ)
  | .for _ _ e b, σ => .for (Cong.refl e σ) (Cong.refl b _)
  | .raise e, σ => .raise (Cong.refl e σ)
  | .try e, σ => .try (Cong.refl e σ)
  | .tryCatch e _ _ h _, σ => .tryCatch (Cong.refl e σ) (Cong.refl h _)
  | .while c b, σ => .while (Cong.refl c σ) (Cong.refl b σ)
  | .loop b, σ => .loop (Cong.refl b σ)
  | .return e, σ => .return (Cong.refl e σ)
  | .perform _ e, σ => .perform (Cong.refl e σ)
  | .withH _ _ h b, σ => .withH (Cong.refl h σ) (Cong.refl b σ)
  | .held _ hs b, σ => .held (CongAll.refl hs σ) (Cong.refl b _)

theorem CongAll.refl : ∀ (es : List Expr) (σ : Known), CongAll S B σ es es
  | [], _ => .nil
  | e :: es, σ => .cons (Cong.refl e σ) (CongAll.refl es σ)

theorem CongFields.refl : ∀ (fs : List (Name × Expr)) (σ : Known), CongFields S B σ fs fs
  | [], _ => .nil
  | (_, e) :: fs, σ => .cons (Cong.refl e σ) (CongFields.refl fs σ)

theorem CongArgs.refl : ∀ (as : List Arg) (σ : Known), CongArgs S B σ as as
  | [], _ => .nil
  | .value e :: as, σ => .value (fun _ => rfl) (Cong.refl e σ) (CongArgs.refl as σ)
  | .inout ⟨_, p⟩ :: as, σ => .inout (CongPath.refl p σ) (CongArgs.refl as σ)

theorem CongPath.refl : ∀ (p : List Projection) (σ : Known), CongPath S B σ p p
  | [], _ => .nil
  | .field _ :: p, σ => .field (CongPath.refl p σ)
  | .index i :: p, σ => .index (Cong.refl i σ) (CongPath.refl p σ)

theorem CongArms.refl : ∀ (as : List Stilt.Arm) (σ : Known), CongArms S B σ as as
  | [], _ => .nil
  | ⟨_, _, g, b⟩ :: as, σ => .cons (CongGuard.refl g _) (Cong.refl b _) (CongArms.refl as σ)

theorem CongGuard.refl : ∀ (g : Option Expr) (σ : Known), CongGuard S B σ g g
  | none, _ => .none
  | some g, σ => .some (Cong.refl g σ)

end

/-! ## A rewriting backwards -/

mutual

/-- A rewriting read backwards. -/
theorem Cong.symm : ∀ {σ : Known} {e e' : Expr}, Cong S B σ e e' →
    Cong S (fun σ e e' => B σ e' e) σ e' e
  | _, _, _, .base h => .base h
  | _, _, _, .leaf h => .leaf h
  | _, _, _, .form h => .form h.symm
  | _, _, _, .record h => .record h.symm
  | _, _, _, .variant h => .variant h.symm
  | _, _, _, .list h => .list h.symm
  | _, _, _, .op h => .op h.symm
  | _, _, _, .view h => .view h.symm
  | _, _, _, .field h => .field h.symm
  | _, _, _, .index h h' => .index h.symm h'.symm
  | _, _, _, .call h h' => .call h.symm h'.symm
  | _, _, _, .letIn h h' => .letIn h.symm h'.symm
  | _, _, _, .letKnown hs hi hw hw' h => .letKnown hs hi.symm hw' hw h.symm
  | _, _, _, .varIn h h' => .varIn h.symm h'.symm
  | _, _, _, .assign h h' => .assign h.symm h'.symm
  | _, _, _, .seq h h' => .seq h.symm h'.symm
  | _, _, _, .ite h h' h'' => .ite h.symm h'.symm h''.symm
  | _, _, _, .match h h' => .match h.symm h'.symm
  | _, _, _, .for h h' => .for h.symm h'.symm
  | _, _, _, .raise h => .raise h.symm
  | _, _, _, .try h => .try h.symm
  | _, _, _, .tryCatch h h' => .tryCatch h.symm h'.symm
  | _, _, _, .while h h' => .while h.symm h'.symm
  | _, _, _, .loop h => .loop h.symm
  | _, _, _, .return h => .return h.symm
  | _, _, _, .perform h => .perform h.symm
  | _, _, _, .withH h h' => .withH h.symm h'.symm
  | _, _, _, .held h h' => .held h.symm h'.symm

theorem CongAll.symm : ∀ {σ : Known} {es es' : List Expr}, CongAll S B σ es es' →
    CongAll S (fun σ e e' => B σ e' e) σ es' es
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons h.symm h'.symm

theorem CongFields.symm : ∀ {σ : Known} {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' →
    CongFields S (fun σ e e' => B σ e' e) σ fs' fs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons h.symm h'.symm

theorem CongArgs.symm : ∀ {σ : Known} {as as' : List Arg}, CongArgs S B σ as as' →
    CongArgs S (fun σ e e' => B σ e' e) σ as' as
  | _, _, _, .nil => .nil
  | _, _, _, .value hv h h' => .value (fun v => (hv v).symm) h.symm h'.symm
  | _, _, _, .inout h h' => .inout h.symm h'.symm

theorem CongPath.symm : ∀ {σ : Known} {p p' : List Projection}, CongPath S B σ p p' →
    CongPath S (fun σ e e' => B σ e' e) σ p' p
  | _, _, _, .nil => .nil
  | _, _, _, .field h => .field h.symm
  | _, _, _, .index h h' => .index h.symm h'.symm

theorem CongArms.symm : ∀ {σ : Known} {as as' : List Stilt.Arm}, CongArms S B σ as as' →
    CongArms S (fun σ e e' => B σ e' e) σ as' as
  | _, _, _, .nil => .nil
  | _, _, _, .cons hg h h' => .cons hg.symm h.symm h'.symm

theorem CongGuard.symm : ∀ {σ : Known} {g g' : Option Expr}, CongGuard S B σ g g' →
    CongGuard S (fun σ e e' => B σ e' e) σ g' g
  | _, _, _, .none => .none
  | _, _, _, .some h => .some h.symm

end

/-! ## Rewriting by more steps -/

variable {B' : Known → Expr → Expr → Prop}

mutual

/-- A rewriting by steps that are all steps of `B'` is one by `B'`. -/
theorem Cong.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {e e' : Expr}, Cong S B σ e e' → Cong S B' σ e e'
  | _, _, _, .base h => .base (hB _ _ _ h)
  | _, _, _, .leaf h => .leaf h
  | _, _, _, .form h => .form (h.imp hB)
  | _, _, _, .record h => .record (h.imp hB)
  | _, _, _, .variant h => .variant (h.imp hB)
  | _, _, _, .list h => .list (h.imp hB)
  | _, _, _, .op h => .op (h.imp hB)
  | _, _, _, .view h => .view (h.imp hB)
  | _, _, _, .field h => .field (h.imp hB)
  | _, _, _, .index h h' => .index (h.imp hB) (h'.imp hB)
  | _, _, _, .call h h' => .call (h.imp hB) (h'.imp hB)
  | _, _, _, .letIn h h' => .letIn (h.imp hB) (h'.imp hB)
  | _, _, _, .letKnown hs hi hw hw' h => .letKnown hs (hi.imp hB) hw hw' (h.imp hB)
  | _, _, _, .varIn h h' => .varIn (h.imp hB) (h'.imp hB)
  | _, _, _, .assign h h' => .assign (h.imp hB) (h'.imp hB)
  | _, _, _, .seq h h' => .seq (h.imp hB) (h'.imp hB)
  | _, _, _, .ite h h' h'' => .ite (h.imp hB) (h'.imp hB) (h''.imp hB)
  | _, _, _, .match h h' => .match (h.imp hB) (h'.imp hB)
  | _, _, _, .for h h' => .for (h.imp hB) (h'.imp hB)
  | _, _, _, .raise h => .raise (h.imp hB)
  | _, _, _, .try h => .try (h.imp hB)
  | _, _, _, .tryCatch h h' => .tryCatch (h.imp hB) (h'.imp hB)
  | _, _, _, .while h h' => .while (h.imp hB) (h'.imp hB)
  | _, _, _, .loop h => .loop (h.imp hB)
  | _, _, _, .return h => .return (h.imp hB)
  | _, _, _, .perform h => .perform (h.imp hB)
  | _, _, _, .withH h h' => .withH (h.imp hB) (h'.imp hB)
  | _, _, _, .held h h' => .held (h.imp hB) (h'.imp hB)

theorem CongAll.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {es es' : List Expr}, CongAll S B σ es es' → CongAll S B' σ es es'
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.imp hB) (h'.imp hB)

theorem CongFields.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {fs fs' : List (Name × Expr)}, CongFields S B σ fs fs' → CongFields S B' σ fs fs'
  | _, _, _, .nil => .nil
  | _, _, _, .cons h h' => .cons (h.imp hB) (h'.imp hB)

theorem CongArgs.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {as as' : List Arg}, CongArgs S B σ as as' → CongArgs S B' σ as as'
  | _, _, _, .nil => .nil
  | _, _, _, .value hv h h' => .value hv (h.imp hB) (h'.imp hB)
  | _, _, _, .inout h h' => .inout (h.imp hB) (h'.imp hB)

theorem CongPath.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {p p' : List Projection}, CongPath S B σ p p' → CongPath S B' σ p p'
  | _, _, _, .nil => .nil
  | _, _, _, .field h => .field (h.imp hB)
  | _, _, _, .index h h' => .index (h.imp hB) (h'.imp hB)

theorem CongArms.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {as as' : List Stilt.Arm}, CongArms S B σ as as' → CongArms S B' σ as as'
  | _, _, _, .nil => .nil
  | _, _, _, .cons hg h h' => .cons (hg.imp hB) (h.imp hB) (h'.imp hB)

theorem CongGuard.imp (hB : ∀ σ e e', B σ e e' → B' σ e e') :
    ∀ {σ : Known} {g g' : Option Expr}, CongGuard S B σ g g' → CongGuard S B' σ g g'
  | _, _, _, .none => .none
  | _, _, _, .some h => .some (h.imp hB)

end

end Stilt.Staging
