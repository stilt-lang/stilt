import Stilt.Locks.Runs

/-!
# Calls without a site

A call of a clear function value, with clear arguments, keeps to the world that its body keeps
to: entering it binds clear values, its body holds no site of the fact, a closure's by the
value and a declared function's because the function is outside the set that has the fact,
and leaving it writes clear values back. A method names a function of an impl, which
`Expr.clear` asked to be outside the set (facts.inference).
-/

namespace Stilt

variable {S : Site} {K : S.Kept} {D : Decls} {L : List Name}

namespace Eval.Clear

variable (w : WriteBack)

/-- A call of a function value whose body keeps to its world. -/
theorem invoke {captured : List (Name × Value)} (hc : ∀ xv ∈ captured, xv.2.Clear S D L)
    {params : List Param} {passed : List Passed} (hp : ∀ q ∈ passed, q.Clear S D L)
    {body : Eval Copy.State Value} (hb : Eval.Clear K D L (Value.Clear S D L) body) :
    Eval.Clear K D L (Value.Clear S D L)
      (Eval.invoke (Copy.memoryWith w) captured params passed body) := by
  intro s hs
  unfold Eval.invoke
  cases hbind : bindArgs params passed with
  | none => trivial
  | some bound =>
    have hsnd := (InPlace.bindArgs_spec hbind).2
    have hbound : ∀ ya ∈ bound, ya.2.Clear S D L := fun ya hya =>
      hp _ (hsnd ▸ List.mem_map_of_mem hya)
    dsimp only
    cases he : (Copy.memoryWith w).enter s captured bound with
    | error f => exact Outcome.Clear.fault hs (K.refl s.2)
    | ok callee =>
      obtain ⟨fr, hfr, rfl⟩ := Frames.withWorld_enter_ok _ he
      exact Outcome.Clear.leaveCall w hs.1
        (hb (fr, s.2)
          ⟨Frame.Clear.enter hs.1 bound (fun _ hm => hc _ hm) hbound (by exact hfr), hs.2⟩)

/-- A call of a declared function whose body holds no site, whether or not the function is of the
set. -/
theorem callFn {run : Expr → Eval Copy.State Value} (h : ClearRun K D L run) {name : Name}
    {d : FnDecl} (hd : D.fn? name = some d) (hb : d.body.clear S D L = true) (types : List Ty)
    (rows : List Row) {passed : List Passed} (hp : ∀ q ∈ passed, q.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L)
      (Eval.call D (Copy.memoryWith w) run (.function name types rows) passed) := by
  unfold Eval.call
  dsimp only
  rw [hd]
  refine invoke w (captured := []) (by simp) hp (h _ ?_)
  rw [Expr.clear_substRows, Expr.clear_substTys, hb]

/-- A call of a clear function value, in declarations whose functions outside `L` hold no
site. -/
theorem callAs (hD : D.SitesClosed S L) {run : Expr → Eval Copy.State Value}
    (h : ClearRun K D L run) (control : Bool) {f : Value} (hf : f.Clear S D L)
    {passed : List Passed} (hp : ∀ q ∈ passed, q.Clear S D L) :
    Eval.Clear K D L (Value.Clear S D L)
      (Eval.callAs D (Copy.memoryWith w) run control f passed) := by
  unfold Eval.callAs
  by_cases hg : (!control && f.takesControl D) = true
  · rw [ite_eq_left hg]; exact stuck
  · rw [ite_eq_right hg]
    cases f with
    | closure captured params result ρ body =>
      cases hf with
      | closure hb hc => exact invoke w hc hp (h body hb)
    | function name types rows =>
      cases hf with
      | function hn =>
        cases hd : D.fn? name with
        | none => unfold Eval.call; dsimp only; rw [hd]; exact stuck
        | some d =>
          have hname : d.name = name := by simpa using List.find?_some hd
          exact callFn w h hd (hD d (List.mem_of_find?_eq_some hd) (hname ▸ hn)) types rows hp
    | _ => exact stuck

/-- `Trait.m` at a type: the function of the impl it finds, which has no
site of the fact. -/
theorem method {t m : Name} (τ : Ty) (hm : D.methodIn L t m = false) :
    Eval.Clear K D L (Value.Clear S D L) (Eval.method D t m τ : Eval Copy.State Value) := by
  unfold Eval.method
  split
  · rename_i hd hh
    split
    · rename_i i hi
      refine pure (.function fun hmem => ?_)
      have hmem' := List.mem_of_find?_eq_some hi
      have hp := List.find?_some hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have := List.any_eq_false.1 hm i hmem'
      simp [hp.1, hp.2, hmem] at this
    · exact stuck
  · exact stuck

end Eval.Clear

end Stilt
