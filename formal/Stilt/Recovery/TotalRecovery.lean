import Stilt.Recovery.Planted
import Stilt.Recovery.Report

/-!
# Contained mistakes stay one

How much of the goal `total-recovery` of the design holds in the model, and where it stops being
true: a program with mistakes in different bodies gets one diagnostic for each mistake.

* `contained_mistakes_stay_one`: it holds for mistakes that are **contained**
  (`Stilt.Recovery.Mistakes`), at most one in each body, whatever the number of bodies, in a program
  that had no diagnostic. A mistake is contained when its body would report one diagnostic for it
  alone, where it stands, so the theorem says that such a mistake stays one in the rest of the body
  and of the program.
* `signature_errors_once`: an error in a declaration, in its signature or because a syntax error
  breaks it, gives its own diagnostics and none in any body that uses it.
* `suite_contained`, in `Stilt.Recovery.Mutations`: the mistakes that the mutation suite plants, of
  the kinds that this language has, are contained in front of any body that doesn't use their names.
* `annotation_isnt_contained` and `renamed_isnt_contained`, there too: a wrong type written on a
  binding gives a second diagnostic where the binding is used, and a misspelled declaration gives
  one in every body that uses the name it was to have. Each is one mistake, and more than one
  diagnostic: what a program writes as a type or a name is trusted. `hidden`, in
  `Stilt.Recovery.Facts`, has two mistakes that give one.
-/

namespace Stilt.Recovery

/-! ## Programs -/

/-- Where a syntax error breaks a declaration. -/
inductive Break where
  | nowhere
  /-- After the token that opens the body, so that the signature before it is whole. -/
  | inBody
  /-- Before that, so that every use of the name has the error type. -/
  | inSignature
  deriving DecidableEq

/-- A declaration of a function, with the diagnostics found in its signature, or the syntax
error that breaks it. -/
structure Decl where
  name : Name
  fn : FnSrc
  errors : List Diag := []
  broken : Break := .nowhere

/-- The signature of a function. -/
def FnSrc.sig (d : FnSrc) : Sig := ⟨d.params.map Prod.snd, d.result, d.raises⟩

/-- What the name of a function finds: the signature of the first declaration of the name, or
what `rest` finds. -/
def fnOf (rest : Name → Found Sig) : List Decl → Name → Found Sig
  | [], f => rest f
  | d :: ds, f =>
    if d.name = f then if d.broken = .inSignature then .broken else .found d.fn.sig
    else fnOf rest ds f

/-- The declarations that bodies are checked under: those of `base`, and the program's
functions, each by its signature alone. -/
def declared (base : Env) (ds : List Decl) : Env := { base with fn := fnOf base.fn ds }

/-- What a declaration reports: its own errors, and what its body reports, unless a syntax error
breaks it, when nothing else in it is reported (errors.part-reports). -/
def Decl.reported (E : Env) (d : Decl) : List Diag :=
  d.errors ++ if d.broken = .nowhere then report (d.fn.found E) else []

/-- The diagnostics that a program reports. -/
def reported (base : Env) (ds : List Decl) : List Diag :=
  ds.flatMap (Decl.reported (declared base ds))

/-- Whether nothing is found in any body of the program. -/
def CleanBodies (E : Env) (ds : List Decl) : Prop := ∀ d ∈ ds, d.broken = .nowhere → d.fn.found E = []

theorem cleanBodies_of_reported {base : Env} {ds : List Decl} (h : reported base ds = []) :
    CleanBodies (declared base ds) ds := by
  intro d hd hb
  have : Decl.reported (declared base ds) d = [] := List.flatMap_eq_nil_iff.1 h d hd
  simp only [Decl.reported, hb, ite_true, List.append_eq_nil_iff] at this
  exact Classical.byContradiction fun hne => report_ne_nil hne this.2

/-! ## Mistakes in bodies -/

/-- `PlantEach E ds' ds gs`: the program `ds'` is `ds` with one contained mistake in some of its
bodies, and `gs` are the errors of its declarations and the mistakes' diagnostics, in order. -/
inductive PlantEach (E : Env) : List Decl → List Decl → List Diag → Prop
  | nil : PlantEach E [] [] []
  | same {ds' ds : List Decl} {gs : List Diag} (d : Decl) :
      PlantEach E ds' ds gs → PlantEach E (d :: ds') (d :: ds) (d.errors ++ gs)
  | mistake {ds' ds : List Decl} {gs found : List Diag} {d : Decl} {m : Src} {g : Diag} :
      d.broken = .nowhere → Plant E d.fn.params (some d.fn.result) false m d.fn.body found →
      report found = [g] → PlantEach E ds' ds gs →
      PlantEach E ({ d with fn := { d.fn with body := m } } :: ds') (d :: ds) (d.errors ++ g :: gs)

/-- In a function whose body holds one mistake that blurs, and had no diagnostic, the mistake's
diagnostics are found. -/
theorem FnSrc.found_planted {E : Env} {d : FnSrc} {m : Src} {gs : List Diag}
    (hc : d.found E = []) (h : Plant E d.params (some d.result) false m d.body gs) :
    ({ d with body := m } : FnSrc).found E = gs := by
  have h := h.swap.against .mismatch (some d.result) d.pos (q := d.pos)
  simp only [FnSrc.found, List.append_eq_nil_iff] at hc ⊢
  have hr := rowDiags_blurs (w' := d.raises) (w := d.raises) (by
    cases d.raises <;> simp [ETy.Blurs.refl]) h.sites
  rw [hc.2] at hr
  rw [h.diags hc.1, List.sublist_nil.1 hr]; simp

/-- Mistakes in bodies change nothing of what the bodies are checked under. -/
theorem PlantEach.declared_eq {E base : Env} {ds' ds : List Decl} {gs : List Diag}
    (h : PlantEach E ds' ds gs) : declared base ds' = declared base ds := by
  have : fnOf base.fn ds' = fnOf base.fn ds := by
    funext f
    induction h with
    | nil => rfl
    | same d _ ih | mistake _ _ _ _ ih => simp only [fnOf, ih, FnSrc.sig]
  simp only [declared, this]

/-- **Contained mistakes stay one.** In a program whose bodies have no diagnostic, contained
mistakes, at most one in each body, give exactly one diagnostic each, beside the errors of the
declarations themselves. No mistake hides another, and none causes a second diagnostic
(errors.root-causes). The checker is that of the model's small language.

Missing from errors.root-causes: which mistakes that a person makes are contained. A wrong written
type, a misspelled declaration and a `}` left out in a block aren't, and assignments aren't
modeled. -/
theorem contained_mistakes_stay_one {base : Env} {ds' ds : List Decl} {gs : List Diag}
    (hc : CleanBodies (declared base ds) ds) (h : PlantEach (declared base ds) ds' ds gs) :
    reported base ds' = gs := by
  unfold reported
  rw [h.declared_eq]
  generalize declared base ds = E at h hc
  induction h with
  | nil => rfl
  | same d _ ih =>
    rw [List.flatMap_cons, ih fun e he => hc e (List.mem_cons_of_mem _ he)]
    congr 1
    unfold Decl.reported
    split
    · rename_i hb
      rw [hc d List.mem_cons_self hb]; exact List.append_nil _
    · exact List.append_nil _
  | mistake hb hp hr _ ih =>
    rw [List.flatMap_cons, ih fun e he => hc e (List.mem_cons_of_mem _ he)]
    simp only [Decl.reported, hb, ite_true,
      FnSrc.found_planted (hc _ List.mem_cons_self hb) hp, hr, List.append_assoc,
      List.cons_append, List.nil_append]

/-- **An error in one body changes no diagnostic of another**: whatever a body is replaced by,
its mistakes contained or not, the other declarations report what they did. -/
theorem other_bodies {base : Env} (pre post : List Decl) (d : Decl) (body : Src) :
    let d' : Decl := { d with fn := { d.fn with body := body } }
    ∀ e, e ∈ pre ∨ e ∈ post →
      e.reported (declared base (pre ++ d' :: post)) =
        e.reported (declared base (pre ++ d :: post)) := by
  intro d' e he
  clear he
  have : declared base (pre ++ d' :: post) = declared base (pre ++ d :: post) := by
    have : fnOf base.fn (pre ++ d' :: post) = fnOf base.fn (pre ++ d :: post) := by
      funext f
      induction pre with
      | nil => rfl
      | cons c pre ih => simp only [List.cons_append, fnOf, ih]
    simp only [declared, this]
  rw [this]

/-! ## Mistakes in declarations -/

/-- `BlurEach ds' ds gs`: some declarations of `ds'` have errors that those of `ds` haven't: a
part of a signature is the error type, or a syntax error breaks the declaration. `gs` are the
diagnostics of those errors. -/
inductive BlurEach : List Decl → List Decl → List Diag → Prop
  | nil : BlurEach [] [] []
  /-- A part of the signature has an error. -/
  | blurred {ds' ds : List Decl} {gs : List Diag} {d' d : Decl} :
      d'.name = d.name → d'.broken = .nowhere → d.broken = .nowhere → d'.fn.Blurs d.fn →
      BlurEach ds' ds gs → BlurEach (d' :: ds') (d :: ds) (d'.errors ++ gs)
  /-- A syntax error breaks the declaration in its body, after its signature, which stands. -/
  | inBody {ds' ds : List Decl} {gs : List Diag} {d' d : Decl} :
      d'.name = d.name → d'.broken = .inBody → d.broken ≠ .inSignature →
      Sig.Blurs d'.fn.sig d.fn.sig →
      BlurEach ds' ds gs → BlurEach (d' :: ds') (d :: ds) (d'.errors ++ gs)
  /-- A syntax error breaks the declaration before its body. -/
  | inSignature {ds' ds : List Decl} {gs : List Diag} {d' d : Decl} :
      d'.name = d.name → d'.broken = .inSignature →
      BlurEach ds' ds gs → BlurEach (d' :: ds') (d :: ds) (d'.errors ++ gs)

theorem NamedBlur.types {as bs : List (Name × ETy)} (h : NamedBlur as bs) :
    AllBlur (as.map Prod.snd) (bs.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem BlurEach.declared_blurs {base : Env} {ds' ds : List Decl} {gs : List Diag}
    (h : BlurEach ds' ds gs) : (declared base ds').Blurs (declared base ds) := by
  refine { Env.Blurs.refl base with fn := fun f => ?_ }
  show Found.Blurs Sig.Blurs (fnOf base.fn ds' f) (fnOf base.fn ds f)
  induction h with
  | nil => exact .refl Sig.Blurs.refl _
  | @blurred _ _ _ d' d hn hb' hb hf _ ih =>
    simp only [fnOf, hn, hb', hb, reduceCtorEq, ite_false]
    split
    · exact .found ⟨hf.params.types, hf.result, hf.raises⟩
    · exact ih
  | @inBody _ _ _ d' d hn hb' hb hs _ ih =>
    simp only [fnOf, hn, hb', hb, reduceCtorEq, ite_false]
    split
    · exact .found hs
    · exact ih
  | @inSignature _ _ _ d' d hn hb' _ ih =>
    simp only [fnOf, hn, hb', ite_true]
    split
    · exact .broken _
    · exact ih

/-- **A declaration with an error gives no second diagnostic anywhere**
(errors.declarations-with-errors, errors.error-type, errors.broken-parts): with errors in the
signatures of some declarations, or syntax errors that break them, a program that had no
diagnostic has those errors' own and no other, in no body that uses them nor in their own.

Missing from errors.broken-parts: constants, types, traits, impls and tests that break. The
functions stand for them. -/
theorem signature_errors_once {base : Env} {ds' ds : List Decl} {gs : List Diag}
    (hc : CleanBodies (declared base ds) ds) (h : BlurEach ds' ds gs) :
    reported base ds' = gs ∧ CleanBodies (declared base ds') ds' := by
  have hE := h.declared_blurs (base := base)
  unfold reported
  generalize declared base ds' = E' at hE
  generalize declared base ds = E at hE hc
  induction h with
  | nil => exact ⟨rfl, fun _ hd => absurd hd List.not_mem_nil⟩
  | @blurred _ _ _ d' d _ hb' hb hf _ ih =>
    have ih := ih fun e he => hc e (List.mem_cons_of_mem _ he)
    have hd : d'.fn.found E' = [] :=
      List.sublist_nil.1 (hc d List.mem_cons_self hb ▸ FnSrc.found_mono hE hf)
    refine ⟨by rw [List.flatMap_cons, ih.1]; simp [Decl.reported, hb', hd], fun e he hbe => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact hd
    · exact ih.2 e he hbe
  | @inBody _ _ _ d' d _ hb' _ _ _ ih | @inSignature _ _ _ d' d _ hb' _ ih =>
    have ih := ih fun e he => hc e (List.mem_cons_of_mem _ he)
    refine ⟨by rw [List.flatMap_cons, ih.1]; simp [Decl.reported, hb'], fun e he hbe => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · simp [hb'] at hbe
    · exact ih.2 e he hbe

/-- Mistakes in declarations and contained mistakes in the bodies of others, together: each
gives its own diagnostics. -/
theorem contained_mistakes_beside_signatures {base : Env} {ds'' ds' ds : List Decl} {gs' gs : List Diag}
    (hc : reported base ds = []) (h : BlurEach ds' ds gs')
    (h' : PlantEach (declared base ds') ds'' ds' gs) : reported base ds'' = gs :=
  contained_mistakes_stay_one (signature_errors_once (cleanBodies_of_reported hc) h).2 h'

end Stilt.Recovery
