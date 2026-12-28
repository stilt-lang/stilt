import Stilt.Staging.FoldEscape
import Stilt.Staging.ShellTyped

/-!
# A folded program is a program of its own

`folding_typed` types the folded bodies at the declarations of the program that they came from. Here the
folded program is typed at its own, whose functions have the folded bodies: `folded_wellTyped`. So a
build may fold it again, as the turns that one folding writes out ask it to, and each program on the way
is well typed (`TFolds.wellTyped`), hence sound.
-/

namespace Stilt

section

variable {D D' : Decls} {env : Name → Except Fault Value}

theorem Decls.recordOf_congr (h : D'.records = D.records) (R : Name) : D'.recordOf R = D.recordOf R := by
  funext fs
  unfold Decls.recordOf Decls.record?
  rw [h]

mutual

theorem Expr.constRun_congr (h : D'.records = D.records) : ∀ e : Expr, e.constRun D' env = e.constRun D env
  | .op o es => by simp only [Expr.constRun, exprsConstRun_congr h es]
  | .list _ es => by simp only [Expr.constRun, exprsConstRun_congr h es]
  | .variant _ _ _ es => by simp only [Expr.constRun, exprsConstRun_congr h es]
  | .record _ _ fs => by simp only [Expr.constRun, fieldsConstRun_congr h fs, Decls.recordOf_congr h]
  | .int _ | .bool _ | .unit | .var _ => by simp only [Expr.constRun]
  | .move _ | .field .. | .index .. | .fnRef .. | .method .. | .closure .. | .call .. | .letIn .. | .varIn ..
  | .held .. | .assign .. | .seq .. | .if .. | .match .. | .for .. | .raise _ | .try _ | .tryCatch .. | .while ..
  | .loop _ | .break | .continue | .return _ | .perform .. | .withH .. | .view _ | .form .. => by
    simp only [Expr.constRun]

theorem exprsConstRun_congr (h : D'.records = D.records) : ∀ es : List Expr, exprsConstRun D' env es = exprsConstRun D env es
  | [] => by simp only [exprsConstRun]
  | e :: es => by simp only [exprsConstRun, Expr.constRun_congr h e, exprsConstRun_congr h es]

theorem fieldsConstRun_congr (h : D'.records = D.records) : ∀ fs : List (Name × Expr),
    fieldsConstRun D' env fs = fieldsConstRun D env fs
  | [] => by simp only [fieldsConstRun]
  | (_, e) :: fs => by simp only [fieldsConstRun, Expr.constRun_congr h e, fieldsConstRun_congr h fs]

end

mutual

theorem Expr.withoutValue?_congr (h : D'.records = D.records) : ∀ (e : Expr) (operand : Bool),
    e.withoutValue? D' env operand = e.withoutValue? D env operand
  | .op o es, b => by
    simp only [Expr.withoutValue?, exprsWithoutValue?_congr h es, Expr.constRun_congr h]
  | .list _ es, b => by simp only [Expr.withoutValue?, exprsWithoutValue?_congr h es]
  | .variant _ _ _ es, b => by simp only [Expr.withoutValue?, exprsWithoutValue?_congr h es]
  | .record _ _ fs, b => by simp only [Expr.withoutValue?, fieldsWithoutValue?_congr h fs]
  | .int _, _ | .bool _, _ | .unit, _ | .var _, _ => by simp only [Expr.withoutValue?]
  | .move _, _ | .field .., _ | .index .., _ | .fnRef .., _ | .method .., _ | .closure .., _ | .call .., _
  | .letIn .., _ | .varIn .., _ | .held .., _ | .assign .., _ | .seq .., _ | .if .., _ | .match .., _ | .for .., _
  | .raise _, _ | .try _, _ | .tryCatch .., _ | .while .., _ | .loop _, _ | .break, _ | .continue, _ | .return _, _
  | .perform .., _ | .withH .., _ | .view _, _ | .form .., _ => by simp only [Expr.withoutValue?]

theorem exprsWithoutValue?_congr (h : D'.records = D.records) : ∀ (es : List Expr) (operand : Bool),
    exprsWithoutValue? D' env operand es = exprsWithoutValue? D env operand es
  | [], _ => by simp only [exprsWithoutValue?]
  | e :: es, _ => by simp only [exprsWithoutValue?, Expr.withoutValue?_congr h e, exprsWithoutValue?_congr h es]

theorem fieldsWithoutValue?_congr (h : D'.records = D.records) : ∀ (fs : List (Name × Expr)) (operand : Bool),
    fieldsWithoutValue? D' env operand fs = fieldsWithoutValue? D env operand fs
  | [], _ => by simp only [fieldsWithoutValue?]
  | (_, e) :: fs, _ => by simp only [fieldsWithoutValue?, Expr.withoutValue?_congr h e, fieldsWithoutValue?_congr h fs]

end

theorem constRunIn_congr (h : D'.records = D.records) : ∀ cs : List ConstDecl, constRunIn D' cs = constRunIn D cs
  | [] => by funext; simp only [constRunIn]
  | c :: cs => by
    funext
    simp only [constRunIn, constRunIn_congr h cs, Expr.withoutValue?_congr h, Expr.constRun_congr h]

theorem constsWithoutValue_congr (h : D'.records = D.records) : ∀ cs : List ConstDecl,
    constsWithoutValue D' cs = constsWithoutValue D cs
  | [] => by simp only [constsWithoutValue]
  | c :: cs => by
    simp only [constsWithoutValue, constRunIn_congr h cs, Expr.withoutValue?_congr h, constsWithoutValue_congr h cs]

end

/-- The declarations with the body of each function rewritten. -/
abbrev Decls.mapBodies (f : Expr → Expr) (D : Decls) : Decls := D.mapFns fun d => { d with body := f d.body }

section

variable {D : Decls} {f : Expr → Expr}

theorem Decls.fns_mapBodies : (D.mapBodies f).fns = D.fns.map fun d => { d with body := f d.body } :=
  Decls.fns_mapFns (fun _ _ _ => rfl) D

theorem Decls.all_mapBodies {P : FnDecl → Prop} (h : ∀ d ∈ D.fns, P { d with body := f d.body }) :
    ∀ d ∈ (D.mapBodies f).fns, P d := by
  rw [Decls.fns_mapBodies]
  intro d hd
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  exact h d' hd'

theorem Staging.Shell.mapBodies : Staging.Shell D (D.mapBodies f) where
  records := rfl
  variants := rfl
  traits := rfl
  effects := rfl
  consts := rfl
  impls T h := by
    rw [Decls.traitImpl?_mapFns, Option.map_map]
    rfl
  fns g := by
    simp only [Decls.fn?, Decls.fns_mapBodies, List.find?_map, Function.comp_def, Option.map_map]

/-- **Declarations stay well formed when bodies are rewritten**: no condition on them reads a body. -/
theorem Decls.WellFormed.mapBodies (h : D.WellFormed) (hs : Staging.KeepsStd D (D.mapBodies f)) :
    (D.mapBodies f).WellFormed where
  recordNames := h.recordNames
  fieldNames := h.fieldNames
  fieldsClosed := h.fieldsClosed
  fieldRows := h.fieldRows
  variantNames := h.variantNames
  ctorNames := h.ctorNames
  payloadsClosed := h.payloadsClosed
  payloadRows := h.payloadRows
  paramsDeclared := ⟨h.paramsDeclared.fields, h.paramsDeclared.payloads⟩
  fnNames := by rw [Decls.fns_mapBodies, List.map_map]; exact h.fnNames
  paramNames := Decls.all_mapBodies h.paramNames
  rowParams := Decls.all_mapBodies h.rowParams
  typeParams := Decls.all_mapBodies h.typeParams
  signatures := Decls.all_mapBodies h.signatures
  implicitRows := Decls.all_mapBodies fun d hd =>
    let ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.implicitRows d hd
    ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  receivers := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.receivers
    refine ⟨fun i hi => ?_, fun d hd => ?_, fun i hi d hd => ?_, fun i hi d hd => ?_⟩
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi; exact h₁ i' hi'
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd; exact h₂ d' hd'
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd; exact h₃ i' hi' d' hd'
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd; exact h₄ i' hi' d' hd'
  traits := h.traits
  traitImpls i hi := by
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    obtain ⟨t, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.traitImpls i' hi'
    refine ⟨t, h₁, h₂, h₃, h₄, h₅, fun m σ hm => ?_⟩
    obtain ⟨d, hd, hds⟩ := h₆ m σ hm
    exact ⟨_, List.mem_map_of_mem hd, hds⟩
  typeNames := h.typeNames
  effectOps := h.effectOps
  coherent := by
    have := h.coherent
    simpa only [Decls.mapFns, List.map_map, Function.comp_def] using this
  implMembers i hi d hd := by
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact h.implMembers i' hi' d' hd'
  effectsDeclared :=
    let ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.effectsDeclared
    ⟨h₁, h₂, Decls.all_mapBodies h₃, h₄, h₅⟩
  constNames := h.constNames
  constTypes := h.constTypes
  consts pre c post hc :=
    let ⟨h₁, h₂, σ, h₃, h₄⟩ := h.consts pre c post hc
    ⟨h₁, h₂, σ, h₃.shell Staging.Shell.mapBodies hs, h₄⟩
  constValues := by
    have hv : constsWithoutValue D D.consts.reverse = [] := h.constValues
    exact (constsWithoutValue_congr (D := D) (D' := D.mapBodies f) rfl D.consts.reverse).trans hv
  nameClashes i hi d hd := by
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    refine ⟨fun ti hti hh => ?_, fun t ⟨τ, ps, hτ, ht⟩ => ?_⟩
    · obtain ⟨ti', hti', rfl⟩ := List.mem_map.1 hti
      exact (h.nameClashes i' hi' d' hd').1 ti' hti' hh
    · exact (h.nameClashes i' hi' d' hd').2 t ⟨τ, ps, hτ, Staging.Shell.mapBodies.symm.implements ht⟩
  boundArgs := Decls.all_mapBodies h.boundArgs
  memberTypes := Decls.all_mapBodies h.memberTypes
  implFields i hi := by
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    exact h.implFields i' hi'

end

namespace Staging

variable {wb : WriteBack} {C : Nat} {f : Expr → Expr} {p : Program}

/-- **A folded program is well typed at its own declarations** (meta.erasure): its functions, whose
bodies are the folded ones, and `main` keep their types and rows, and no parameter escapes. The
functions of `std` that the forms of iterators name stay as they are, since they hold no annotation. -/
theorem folded_wellTyped (h : TFolding FnDecl.scope wb C f p) (hs : KeepsStd p.decls (p.mapBodies f).decls)
    (hp : p.WellTyped) : (p.mapBodies f).WellTyped := by
  have ⟨hfns, σ, hmain, hfit⟩ := folding_typed h hp.typedIn
  have hD : Shell p.decls (p.mapBodies f).decls := Shell.mapBodies
  refine Program.TypedIn.wellTyped ⟨hp.decls.mapBodies hs, Decls.all_mapBodies fun d hd => ?_, hp.closed,
    hp.unhandled, σ, hmain.shell hD hs, hfit⟩ (Decls.all_mapBodies fun d hd => ?_)
  · obtain ⟨τ, hb, hf⟩ := hfns d hd
    exact ⟨τ, hb.shell hD hs, hf⟩
  · exact (noEscape_shell hD _ _ _).trans
      (Cong.noEscape (fun _ _ _ h => h.tight) (h.fns d hd) _ false (hp.noEscape d hd))

/-- The foldings of a build, each of a program that the one before it gives, with literals of the types
of what they stand for. -/
inductive TFolds (wb : WriteBack) : Program → Program → Prop
  | refl {p : Program} : TFolds wb p p
  | step {C : Nat} {f : Expr → Expr} {p q : Program} : TFolding FnDecl.scope wb C f p →
      KeepsStd p.decls (p.mapBodies f).decls → TFolds wb (p.mapBodies f) q → TFolds wb p q

theorem TFolds.folds {p q : Program} (h : TFolds wb p q) : Folds wb p q := by
  induction h with
  | refl => exact .refl
  | step h _ _ ih => exact .step h.folding ih

/-- **Each program that a build folds its way to is well typed** (meta.erasure and
meta.annotated-code). -/
theorem TFolds.wellTyped {p q : Program} (h : TFolds wb p q) (hp : p.WellTyped) : q.WellTyped := by
  induction h with
  | refl => exact hp
  | step h hs _ ih => exact ih (folded_wellTyped h hs hp)

/-- **What a build generates is sound as the program that it is**: a run of it ends with what its own
types say. It does what the program that was written does (`Folds.shows`). -/
theorem TFolds.sound {p q : Program} (h : TFolds .leftToRight p q) (hp : p.WellTyped) (n : Nat) (input : String) :
    (q.runCopy n input).Sound q.decls q.row :=
  typeSoundness q n input (h.wellTyped hp)

end Staging

end Stilt
