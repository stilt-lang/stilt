import Stilt.Edits.Again

/-!
# Each condition on an edit is needed

For each thing that `Keeps` asks of an edit, a program without errors, an edit that leaves it
without errors and changes that thing alone, and a run that gets stuck once the edit is patched into
it. So `stilt run` starts these programs again, and patching them would run code on values that it
isn't for. `other_captures_get_stuck` shows the same of the condition of
run.closures-across-edits. `edits_seen` runs a program through two edits.
-/

namespace Stilt.Edits.Live

/-! ## A checker, for the examples -/

/-- The type of an expression, if it has one. -/
def infer (P : Prog) : Ctx → Expr → Option Ty
  | _, .int _ => some .int
  | _, .bool _ => some .bool
  | _, .unit => some .unit
  | Γ, .var x => Γ.lookup x
  | Γ, .letIn x e b => (infer P Γ e).bind fun σ => infer P ((x, σ) :: Γ) b
  | Γ, .assign x e => if (infer P Γ e).isSome ∧ infer P Γ e = Γ.lookup x then some .unit else none
  | Γ, .seq a b => if (infer P Γ a).isSome then infer P Γ b else none
  | Γ, .ite c a b =>
    if infer P Γ c = some .bool ∧ infer P Γ a = infer P Γ b then infer P Γ b else none
  | Γ, .while c b => if infer P Γ c = some .bool ∧ (infer P Γ b).isSome then some .unit else none
  | Γ, .add a b => if infer P Γ a = some .int ∧ infer P Γ b = some .int then some .int else none
  | Γ, .lt a b => if infer P Γ a = some .int ∧ infer P Γ b = some .int then some .bool else none
  | Γ, .pair a b => (infer P Γ a).bind fun σ => (infer P Γ b).map fun τ => .pair σ τ
  | Γ, .fst e => match infer P Γ e with
    | some (.pair σ _) => some σ
    | _ => none
  | Γ, .snd e => match infer P Γ e with
    | some (.pair _ τ) => some τ
    | _ => none
  | Γ, .wrap R e =>
    if (infer P Γ e).isSome ∧ infer P Γ e = P.type? R then some (.named R) else none
  | Γ, .field R e => if infer P Γ e = some (.named R) then P.type? R else none
  | _, .const c => (P.const? c).map Const.type
  | _, .fnRef k => (P.fn? k).map fun f => .fn f.arg f.res
  | Γ, .call k e => (P.fn? k).bind fun f => if infer P Γ e = some f.arg then some f.res else none
  | Γ, .closure _ caps x a r body =>
    if (∀ c ∈ caps, Γ.lookup c.1 = some c.2) ∧ infer P ((x, a) :: caps) body = some r then
      some (.fn a r)
    else none
  | Γ, .app f e => match infer P Γ f with
    | some (.fn a r) => if infer P Γ e = some a then some r else none
    | _ => none
  | Γ, .print e => if infer P Γ e = some .int then some .unit else none

theorem infer_sound {P : Prog} {Γ : Ctx} {e : Expr} {τ : Ty} (h : infer P Γ e = some τ) :
    HasTy P Γ e τ := by
  induction e generalizing Γ τ with
  | int => cases h; exact .int
  | bool => cases h; exact .bool
  | unit => cases h; exact .unit
  | var => exact .var h
  | letIn x e b iha ihb =>
    obtain ⟨σ, hσ, hb⟩ := Option.bind_eq_some_iff.1 h
    exact .letIn (iha hσ) (ihb hb)
  | assign x e ih =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hs, hx⟩, rfl⟩ := h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hs
    exact .assign (hx ▸ hσ) (ih hσ)
  | seq a b iha ihb =>
    simp only [infer, Option.ite_none_right_eq_some] at h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h.1
    exact .seq (iha hσ) (ihb h.2)
  | ite c a b ihc iha ihb =>
    simp only [infer, Option.ite_none_right_eq_some] at h
    exact .ite (ihc h.1.1) (iha (h.1.2.trans h.2)) (ihb h.2)
  | «while» c b ihc ihb =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hc, hs⟩, rfl⟩ := h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hs
    exact .while (ihc hc) (ihb hσ)
  | add a b iha ihb =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨ha, hb⟩, rfl⟩ := h
    exact .add (iha ha) (ihb hb)
  | lt a b iha ihb =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨ha, hb⟩, rfl⟩ := h
    exact .lt (iha ha) (ihb hb)
  | pair a b iha ihb =>
    obtain ⟨σ, hσ, hb⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨τ', hτ', rfl⟩ := Option.map_eq_some_iff.1 hb
    exact .pair (iha hσ) (ihb hτ')
  | fst e ih =>
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .fst (ih he)
    · cases h
  | snd e ih =>
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .snd (ih he)
    · cases h
  | wrap R e ih =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hs, hR⟩, rfl⟩ := h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hs
    exact .wrap (hR ▸ hσ) (ih hσ)
  | field R e ih =>
    simp only [infer, Option.ite_none_right_eq_some] at h
    exact .field h.2 (ih h.1)
  | const c =>
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .const hd
  | fnRef k =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .fnRef hf
  | call k e ih =>
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨he, rfl⟩ := h
    exact .call hf (ih he)
  | closure p caps x a r body ih =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hc, hb⟩, rfl⟩ := h
    exact .closure hc (ih hb)
  | app f e ihf ihe =>
    simp only [infer] at h
    split at h
    · rename_i hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨he, rfl⟩ := h
      exact .app (ihf hf) (ihe he)
    · cases h
  | print e ih =>
    simp only [infer, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨he, rfl⟩ := h
    exact .print (ih he)

/-- The checker finds no error in the program. -/
def Prog.Accepts (P : Prog) : Prop :=
  (∀ p ∈ P.fns, P.fn? p.1 = some p.2 ∧ infer P [(p.2.param, p.2.arg)] p.2.body = some p.2.res) ∧
    ∀ p ∈ P.consts, P.const? p.1 = some p.2 ∧ infer P [] p.2.value = some p.2.type

instance (P : Prog) : Decidable P.Accepts := by unfold Prog.Accepts; infer_instance

theorem mem_of_lookup_some {κ β : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × β)} {k : κ} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem Prog.Accepts.checks {P : Prog} (h : P.Accepts) : P.Checks where
  fns k f hf := infer_sound (h.1 (k, f) (mem_of_lookup_some hf)).2
  consts c d hd := infer_sound (h.2 (c, d) (mem_of_lookup_some hd)).2
  reached k f hf := (h.1 (k, f) hf).1

/-! ## Edits that a running program can't take -/

def Res.isStuck : Res → Bool
  | .stuck => true
  | _ => false

def Res.output : Res → List Int
  | .done _ _ s | .stopped s => s.out
  | _ => []

/-- An edit from `P` to `P'`, both without errors, that a run of `P` can't take: patched at the
moment `t`, it makes the run stuck. So the edit starts the program again. -/
def CannotTake (P P' : Prog) (t : Nat) : Prop :=
  P.Accepts ∧ P'.Accepts ∧ P'.HasMain ∧ ¬Keeps P P' ∧
    (Live.run ⟨patch (fun _ => P) t P', none⟩ 60 {}).isStuck = true

instance (P P' : Prog) (t : Nat) : Decidable (CannotTake P P' t) := by
  unfold CannotTake; infer_instance

/-- `var i = 0  while i < 3 { print(e)  i = i + 1 }`, with `e` naming `i`. -/
def loopOf (e : Expr) : Expr :=
  .letIn "i" (.int 0) (.while (.lt (.var "i") (.int 3))
    (.seq (.print e) (.assign "i" (.add (.var "i") (.int 1)))))

def mainOf (e : Expr) : Callee × Fn := (mainKey, ⟨"_", .unit, .unit, loopOf e⟩)

/-- `fn f(x: i64) -> i64 { x }`, called in a loop, takes a pair after the edit. -/
theorem parameters_are_needed :
    CannotTake
      { fns := [mainOf (.call (.fn "f") (.var "i")), (.fn "f", ⟨"x", .int, .int, .var "x"⟩)] }
      { fns := [mainOf (.call (.fn "f") (.pair (.var "i") (.var "i"))),
          (.fn "f", ⟨"x", .pair .int .int, .int, .fst (.var "x")⟩)] }
      20 := by decide

/-- A member that gives a pair after the edit, which the loop that began before prints as a
number. -/
theorem results_are_needed :
    CannotTake
      { fns := [mainOf (.call (.member "R" "f") (.var "i")),
          (.member "R" "f", ⟨"x", .int, .int, .var "x"⟩)] }
      { fns := [mainOf (.fst (.call (.member "R" "f") (.var "i"))),
          (.member "R" "f", ⟨"x", .int, .pair .int .int, .pair (.var "x") (.var "x")⟩)] }
      20 := by decide

/-- The edit removes the impl of a trait, and with it the member that the loop calls. -/
theorem members_are_needed :
    CannotTake
      { fns := [mainOf (.call (.impl "T" "i64" "f") (.var "i")),
          (.impl "T" "i64" "f", ⟨"x", .int, .int, .var "x"⟩)] }
      { fns := [mainOf (.var "i")] }
      20 := by decide

/-- A record made before the edit holds a number, and the new code reads a pair in it. -/
theorem types_are_needed :
    let held (e : Expr) : Expr := .letIn "r" (.wrap "R" e) (loopOf (.call (.fn "f") (.var "r")))
    CannotTake
      { types := [("R", .int)]
        fns := [(mainKey, ⟨"_", .unit, .unit, held (.int 1)⟩),
          (.fn "f", ⟨"r", .named "R", .int, .field "R" (.var "r")⟩)] }
      { types := [("R", .pair .int .int)]
        fns := [(mainKey, ⟨"_", .unit, .unit, held (.pair (.int 1) (.int 2))⟩),
          (.fn "f", ⟨"r", .named "R", .int, .fst (.field "R" (.var "r"))⟩)] }
      20 := by decide

/-- The run has read a constant, whose value it keeps, and the new code reads a pair in it. -/
theorem constants_are_needed :
    CannotTake
      { fns := [mainOf (.call (.fn "f") .unit), (.fn "f", ⟨"_", .unit, .int, .const "C"⟩)]
        consts := [("C", ⟨.int, .int 1⟩)] }
      { fns := [mainOf (.call (.fn "f") .unit), (.fn "f", ⟨"_", .unit, .int, .fst (.const "C")⟩)]
        consts := [("C", ⟨.pair .int .int, .pair (.int 1) (.int 2)⟩)] }
      20 := by decide

/-! ## Closures -/

/-- `fn make(n: i64) -> fn(i64) -> i64 { let p = (n, n)  |x| body }`, whose closure captures
`caps`. -/
def maker (caps : List (Name × Ty)) (body : Expr) : Callee × Fn :=
  (.fn "make", ⟨"n", .int, .fn .int .int, .letIn "p" (.pair (.var "n") (.var "n"))
    (.closure (.fn "make", 0) caps "x" .int .int body)⟩)

/-- A program that keeps `make(5)` and prints what it gives beside what `make(7)` gives. -/
def closures (caps : List (Name × Ty)) (body : Expr) : Prog where
  fns := [(mainKey, ⟨"_", .unit, .unit, .letIn "held" (.call (.fn "make") (.int 5))
    (loopOf (.add (.app (.var "held") (.int 0)) (.app (.call (.fn "make") (.int 700)) (.int 0))))⟩),
    maker caps body]

/-- The closure is `|x| n`. -/
def capturesN : Prog := closures [("n", .int)] (.var "n")
/-- The closure is `|x| n + 1000`, which captures what the old one does. -/
def sameCaptures : Prog := closures [("n", .int)] (.add (.var "n") (.int 1000))
/-- The closure is `|x| p.0 + 1000`, which captures a pair instead. -/
def otherCaptures : Prog := closures [("p", .pair .int .int)] (.add (.fst (.var "p")) (.int 1000))

/-- **A closure takes its new code while it captures what it did, and keeps its code otherwise**
(run.closures-across-edits). The program prints `5 + 700` before the edit. The edit is patched each
time: after the first the held closure and the one made after it both run the new code, and after
the second only the one made after it does. -/
theorem closures_take_what_fits :
    capturesN.Accepts ∧ sameCaptures.Accepts ∧ otherCaptures.Accepts ∧
      Keeps capturesN sameCaptures ∧ Keeps capturesN otherCaptures ∧
      (Live.run ⟨patch (fun _ => capturesN) 40 sameCaptures, none⟩ 80 {}).output =
        [705, 2705, 2705] ∧
      (Live.run ⟨patch (fun _ => capturesN) 40 otherCaptures, none⟩ 80 {}).output =
        [705, 1705, 1705] := by decide

/-- A closure whose new code captures something else can't run it: on the values that it captured,
that code is stuck (run.closures-across-edits). -/
theorem other_captures_get_stuck :
    let l : Lambda := ⟨(.fn "make", 0), [("n", .int)], "x", .int, .int, .var "n"⟩
    let l' : Lambda := ⟨(.fn "make", 0), [("p", .pair .int .int)], "x", .int, .int,
      .add (.fst (.var "p")) (.int 1000)⟩
    capturesN.closureAt l.place = some l ∧ otherCaptures.closureAt l.place = some l' ∧
      renew otherCaptures l = l ∧
      (eval ⟨fun _ => otherCaptures, none⟩ 20 (l'.env (.int 0) [.int 5]) {} l'.body).isStuck := by
  decide

/-! ## A run through several edits -/

/-- `fn f(x: i64) -> i64 { body }`, called in a loop. -/
def calling (body : Expr) : Prog where
  fns := [mainOf (.call (.fn "f") (.var "i")), (.fn "f", ⟨"x", .int, .int, body⟩)]

/-- The loop is under way when an edit of `f` is patched, so its later calls run the new code and
its variable goes on from where it was (run.patches). An edit with errors changes nothing. The last
edit changes the signature of `f`, so the program starts again, after what it wrote
(run.starting-again). -/
theorem edits_seen :
    let first := calling (.var "x")
    let second := calling (.add (.var "x") (.int 10))
    let third : Prog := { fns := [mainOf (.call (.fn "f") (.pair (.var "i") (.int 100))),
      (.fn "f", ⟨"x", .pair .int .int, .int, .add (.fst (.var "x")) (.snd (.var "x"))⟩)] }
    first.Accepts ∧ second.Accepts ∧ third.Accepts ∧
      (session 80 [] (fun _ => first) first {}).output = [0, 1, 2] ∧
      (session 80 [⟨20, some second⟩, ⟨25, none⟩] (fun _ => first) first {}).output =
        [0, 11, 12] ∧
      (session 80 [⟨20, some second⟩, ⟨30, some third⟩] (fun _ => first) first {}).output =
        [0, 11, 100, 101, 102] := by decide

end Stilt.Edits.Live
