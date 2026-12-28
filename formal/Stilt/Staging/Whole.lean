import Stilt.Staging.FillTyped
import Stilt.Staging.MetaTyped
import Stilt.Soundness.Theorem

/-!
# A program after expansion is a program

The code of a quote is an expression of the main calculus, so what a macro gives is one too, and
a program whose code macros wrote is a `Stilt.Program`: nothing of the macros is left in it.
`expanded_sound`: when its declarations are well-typed and `main` is a template, typed on its own,
with fragments typed where they stand, the program is well-typed and sound, by `typeSoundness`.

What is assumed, not proved:

* the parser reads the tokens of an expansion as the expression that `fill` builds, each fragment
  as one parenthesized form (macros.splices);
* elaboration gives the surface code of a template the expression of the calculus that is typed
  here: inference, method resolution and the forms that the calculus has no expression for;
* a macro's run on its parts is the run of `Stilt.Staging.Meta`: the values of `std.meta` other
  than code and literals, its cursors and its files are outside that calculus.
-/

namespace Stilt.Staging

variable {ρ : Fragments}

/-- `p` with `main` the expansion of `t`. -/
def _root_.Stilt.Program.expanded (p : Program) (ρ : Fragments) (t : Expr) : Program :=
  { p with main := fill ρ t }

/-- **A program that macros wrote runs as every program does** (macros.expansion): it ends with
`()`, raises the error of its row, panics, or runs for ever. -/
theorem expanded_sound {p : Program} (hp : p.WellTyped) {Γh : Ctx} {t : Expr} {τ : Ty}
    (ht : HasType p.decls .closed Γh (Effects.body p.row .unit) t τ) (hτ : Fits τ .unit)
    (hh : hygienic ρ t = true) (holes : ∀ z, (ρ.lookup z).isSome = (Γh.lookup z).isSome)
    (frags : ∀ z e b, ρ.lookup z = some e → Γh.lookup z = some b →
      ∀ fx, HasType p.decls .closed [] fx e b.type) :
    (p.expanded ρ t).WellTyped ∧
      ∀ fuel input, ((p.expanded ρ t).runCopy fuel input).Sound p.decls p.row := by
  have h : (p.expanded ρ t).WellTyped :=
    { decls := hp.decls, fns := hp.fns, closed := hp.closed, unhandled := hp.unhandled
      main := ⟨τ, expansion_typed ht hh holes fun z e b hz hb => ⟨frags z e b hz hb, frags z e b hz hb⟩, hτ⟩
      noEscape := hp.noEscape }
  exact ⟨h, fun fuel input => typeSoundness _ fuel input h⟩

end Stilt.Staging
