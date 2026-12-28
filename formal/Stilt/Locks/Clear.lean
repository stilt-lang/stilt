import Stilt.Locks.Calls

/-!
# Code without a site keeps to its world

`eval_clear`: code that holds no site of a fact, run with any fuel in copy-in, copy-out whatever
its order of write-back, from a clear state, keeps to its world: every state it reaches is one that
the world it started in keeps to (`Site.Kept`), and the rests of its performances, resumed in any
world, keep to that one (facts.inference). It is the promise of `locks` (`Stilt.Locks.Theorem`) and
of the capabilities (`Stilt.Capabilities.Theorem`), each with its own relation.

The proof goes by induction on the fuel, case by case on the expression: code without a site runs
no step that is one, every value it makes is clear, and a call of a clear value runs a body without
a site.
-/

namespace Stilt

open Eval.Clear in
/-- Evaluating code without a site of a fact, with any fuel, keeps to its world. -/
theorem eval_clear {S : Site} (K : S.Kept) {D : Decls} {L : List Name} (hD : D.SitesClosed S L) (w : WriteBack) :
    ∀ n, ClearRun K D L (eval D (Copy.memoryWith w) n)
  | 0, _, _ => outOfFuel
  | n + 1, e, he => by
    have ih := eval_clear K hD w n
    cases e <;> (try simp only [Expr.clear, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he)
    case var x => exact read w x
    case move x => exact read w x
    case int k => exact pure .int
    case bool b => exact pure .bool
    case unit => exact pure .unit
    case record R _ fs => exact bind (fields ih fs he) (fun _ hw => declare D R hw)
    case variant T _ C es => exact bind (list ih es he) (fun _ hvs => pure (.variant hvs))
    case list τ es => exact bind (list ih es he) (fun _ hvs => pure (.list hvs))
    case op o es => exact bind (list ih es he.2) (fun _ hvs => run w he.1 hvs)
    case view es =>
      exact bind (list ih es he) (fun _ hvs => ofExcept fun _ h =>
        Op.apply_hereditary Value.Clear.hereditary hvs h)
    case field e f => exact bind (ih e he) (fun _ hv => ofExcept fun _ h => hv.get h)
    case index e i =>
      exact bind (ih e he.1) (fun _ hv => bind (bind (ih i he.2) (fun _ _ => asInt))
        (fun _ _ => ofExcept fun _ h => hv.get h))
    case fnRef f types rows => exact pure (.function he)
    case method t m τ =>
      exact method τ he
    case closure ps result ρ body =>
      exact bind (capture w _) (fun _ hc => pure (.closure he hc))
    case call callee as _ =>
      exact bind (ih callee he.1) (fun _ hf => bind (args ih as he.2)
        (fun _ hp => callAs w hD ih false hf hp))
    case letIn x τ init body =>
      exact bind (ih init he.1) (fun _ hv => withInit w hv (ih body he.2))
    case varIn x τ init body =>
      exact bind (ih init he.1) (fun _ hv => withInit w hv (ih body he.2))
    case assign p value =>
      obtain ⟨x, ps⟩ := p
      simp only [Expr.clear, Bool.and_eq_true] at he
      exact assign ih w x he.1 he.2
    case seq a b => exact bind (ih a he.1) (fun _ _ => ih b he.2)
    case «if» c τ a b =>
      exact bind (bind (ih c he.1.1) (fun _ _ => asBool)) (fun g _ => ite g (ih a he.1.2) (ih b he.2))
    case «match» e τ arms => exact bind (ih e he.1) (fun _ hv => select ih w he.2 hv)
    case «for» x τ e body => exact loop ih w x he.1 he.2
    case raise e => exact bind (ih e he) (fun _ hv => throw hv)
    case «try» e => exact ih e he
    case form _ e => exact ih e he.2
    case tryCatch e E x h τ => exact handle (ih e he.1) fun _ hv => withVar w hv (ih h he.2)
    case «while» c body =>
      have hl := ih (.while c body) (by simp [Expr.clear, he.1, he.2])
      exact bind (bind (ih c he.1) (fun _ _ => asBool)) (fun g _ => ite g
        (bind (turn (ih body he.2)) (fun g' _ => ite g' hl (pure .unit))) (pure .unit))
    case «loop» body =>
      have hl := ih (.loop body) (by simp [Expr.clear, he])
      exact bind (turn (ih body he)) (fun g _ => ite g hl (pure .unit))
    case «break» => exact jump trivial
    case «continue» => exact jump trivial
    case «return» e => exact bind (ih e he) (fun _ hv => jump hv)
    case perform op e => exact bind (ih e he) (fun _ hv => perform w hv)
    case withH E c h b =>
      exact bind (ih h he.1) (fun _ hh s hs => Outcome.Clear.letGo w _ <|
        Outcome.Clear.handleWith w hh (fun _ v s' hc hv hs' =>
          callAs w hD ih c hc (passed := [.value v]) (fun q hq => by
            simp only [List.mem_singleton] at hq; subst hq; exact hv) s' hs')
          (ih b he.2 s hs))
    case held ns hs b =>
      exact bind (list ih hs he.2.1) (fun vs _ => held w he.1 (ih b he.2.2) _ vs)

end Stilt
