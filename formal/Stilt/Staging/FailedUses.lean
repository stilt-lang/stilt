import Stilt.Recovery.Blurring

/-!
# What follows from a failed use

A use whose macro raises stands as a failed use, and no other diagnostic follows from it
(macros.failed-uses). The checker of `Stilt.Recovery.Marking` gives a type to every expression of a
program with mistakes. In it a failed use is a name that stands for a declaration with an error: of
the error type as an expression, and the error type itself where a type stands. The code that the
use could have been is that same name, standing for a value or for a type of some kind.

* `failed_use`: whatever the uses would have been, the program with failed uses has no diagnostic
  that it wouldn't have with them.
* `failed_pattern`: neither has the arm of a failed pattern, when a name that names nothing there
  has the error type, **if the pattern would have bound no name that names something outside it**.
* `failed_pattern_follows`: without that condition the rule isn't enough. In the arm of
  `some!(x) => x.len()`, where an `x: i64` stands outside, `x` is the outer one, and the error that
  `i64` has no `len` follows from the failed use.
* `parts_pattern`: the rule that keeps the promise. Each name that the parts of the failed pattern
  write has the error type in the scope that it opens. A pattern binds no other name of the user's
  (macros.quote-hygiene), so nothing follows from it, and a name that names nothing is reported when
  the parts don't write it.
-/

namespace Stilt.Recovery

variable {E E' : Env}

/-! ## Scopes by what they say of each name -/

/-- What a name used as a variable stands for. -/
def look (E : Env) (Γ : Scope) (x : Name) : Found ETy :=
  match Γ.lookup x with
  | some t => .found t
  | none => E.const x

/-- The declarations with the variables of a scope among the constants. -/
def Env.under (E : Env) (Γ : Scope) : Env := { E with const := look E Γ }

theorem look_append (Δ Γ : Scope) (x : Name) : look (E.under Γ) Δ x = look E (Δ ++ Γ) x := by
  unfold look
  rw [List.lookup_append]
  cases Δ.lookup x <;> rfl

theorem resolve_under (Γ : Scope) : ∀ T : TyExpr, (E.under Γ).resolve T = E.resolve T
  | .known _ => rfl
  | .name _ _ => rfl
  | .list T => by simp only [Env.resolve, resolve_under Γ T]

theorem binding_under (Γ : Scope) (p : Nat) (x : Name) (t : ETy) :
    (E.under Γ).binding p x t = E.binding p x t := rfl

theorem showable_under (Γ : Scope) : ∀ t : ETy, (E.under Γ).showable t = E.showable t
  | .list t => by simp only [Env.showable, showable_under Γ t]
  | .err | .int _ | .bool | .str | .unit | .never | .record _ | .variant _ => rfl

mutual

/-- A checker reads a scope through its names alone. -/
theorem check_under (Γ : Scope) : ∀ (e : Src) (Δ : Scope) (w : Option ETy) (k : Bool),
    check (E.under Γ) Δ w k e = check E (Δ ++ Γ) w k e
  | .int .., _, _, _ | .bool .., _, _, _ | .str .., _, _, _ | .unit _, _, _, _ | .nil _, _, _, _ => by
    simp only [check]
  | .var p x, Δ, w, k => by
    have h := look_append (E := E) Δ Γ x
    unfold look at h
    simp only [check]
    cases h₁ : Δ.lookup x with
    | some t => simp only [List.lookup_append, h₁, Option.or]
    | none =>
      rw [h₁] at h
      simp only [List.lookup_append, h₁, Option.or] at h ⊢
      cases h₂ : Γ.lookup x with
      | some t => rw [h₂] at h; simp only [h]
      | none => rw [h₂] at h; simp only [h]
  | .field p e f, Δ, w, k => by
    simp only [check, check_under Γ e]
    rfl
  | .add p a b, Δ, w, k => by simp only [check, check_under Γ a, check_under Γ b]
  | .interp p e, Δ, w, k => by simp only [check, check_under Γ e, showable_under]
  | .call p f args, Δ, w, k => by
    simp only [check, checkArgs_under Γ args]
    rfl
  | .method p e m args, Δ, w, k => by
    simp only [check, check_under Γ e, checkArgs_under Γ args]
    rfl
  | .letIn p x ann e body, Δ, w, k => by
    have hr : ann.map (E.under Γ).resolve = ann.map E.resolve := by
      cases ann <;> simp only [Option.map, resolve_under]
    simp only [check, hr, check_under Γ e, check_under Γ body, binding_under, List.cons_append]
  | .seq p a b, Δ, w, k => by simp only [check, check_under Γ a, check_under Γ b]
  | .ite p c a b, Δ, w, k => by simp only [check, check_under Γ c, check_under Γ a, check_under Γ b]
  | .raise p e, Δ, w, k => by simp only [check, check_under Γ e]
  | .tryE p e, Δ, w, k => by simp only [check, check_under Γ e]
  | .catchE p e x h, Δ, w, k => by
    simp only [check, check_under Γ e, check_under Γ h, binding_under, List.cons_append]
  | .matchE p e arms, Δ, w, k => by
    simp only [check, check_under Γ e, checkArms_under Γ arms]
    rfl

theorem checkArgs_under (Γ : Scope) : ∀ (as : Args) (Δ : Scope) (k : Bool) (ts : List ETy),
    checkArgs (E.under Γ) Δ k ts as = checkArgs E (Δ ++ Γ) k ts as
  | .nil, _, _, _ => by simp only [checkArgs]
  | .cons e rest, Δ, k, ts => by simp only [checkArgs, check_under Γ e, checkArgs_under Γ rest]

theorem checkArms_under (Γ : Scope) : ∀ (as : Arms) (Δ : Scope) (w : Option ETy) (k : Bool)
    (cs : Found (List (Name × List ETy))) (seen : List Name),
      checkArms (E.under Γ) Δ w k cs seen as = checkArms E (Δ ++ Γ) w k cs seen as
  | .nil, _, _, _, _, _ => by simp only [checkArms]
  | .cons q C xs body rest, Δ, w, k, cs, seen => by
    simp only [checkArms, check_under Γ body, checkArms_under Γ rest, List.append_assoc]

end

/-- Blurring, over scopes that say of each name the same or less: whatever order they list names
in, and whether a name is a variable or a constant. -/
theorem check_mono_scopes (hE : E'.Blurs E) {Γ' Γ : Scope}
    (h : ∀ x, Found.Blurs ETy.Blurs (look E' Γ' x) (look E Γ x)) {w' w : Option ETy} (hw : WantBlurs w' w)
    (k : Bool) (e : Src) : (check E' Γ' w' k e).Blurs (check E Γ w k e) := by
  have := check_mono (E' := E'.under Γ') (E := E.under Γ) { hE with const := h } k e
    (NamedBlur.refl []) hw
  rwa [check_under, check_under, List.nil_append, List.nil_append] at this

/-! ## A failed use -/

/-- The declarations with the uses of `failed` standing as failed uses. -/
def Env.failing (E : Env) (failed : Name → Bool) : Env :=
  { E with
    const := fun x => if failed x then .broken else E.const x
    type := fun T => if failed T then .broken else E.type T }

theorem failing_blurs (E : Env) (failed : Name → Bool) : (E.failing failed).Blurs E := by
  have h := Env.Blurs.refl E
  refine { h with const := fun x => ?_, type := fun T => ?_ }
  · unfold Env.failing
    dsimp only
    split
    · exact .broken _
    · exact h.const x
  · unfold Env.failing
    dsimp only
    split
    · exact .broken _
    · exact h.type T

/-- **No diagnostic follows from a failed use** (macros.failed-uses): of the uses that `failed`
names, in expressions and in types, let each have been a value or a type of any kind. The code with
failed uses in their places has no diagnostic that it wouldn't have then, wherever they stand.

Missing from macros.failed-uses: a use whose expansion would have raised, or had errors of its own;
and that a use fails when its macro raises, is stopped or is in a module with an error, which
`Stilt.Staging.Meta` and `Stilt.Staging.MetaUse` have. -/
theorem failed_use (failed : Name → Bool) (Γ : Scope) (w : Option ETy) (k : Bool) (e : Src) :
    (check (E.failing failed) Γ w k e).diags.Sublist (check E Γ w k e).diags :=
  (check_mono (failing_blurs E failed) k e (.refl Γ) (.refl w)).diags

/-- A failed use has the error type and no diagnostic but its macro's (macros.failed-uses). -/
theorem failed_type {failed : Name → Bool} {Γ : Scope} {x : Name} (hx : failed x = true) (hΓ : Γ.lookup x = none)
    (p : Nat) (w : Option ETy) (k : Bool) :
    (check (E.failing failed) Γ w k (.var p x)).type = .err ∧ (check (E.failing failed) Γ w k (.var p x)).diags = [] := by
  simp [check, hΓ, Env.failing, hx, Res.at]

/-- A literal whose expected type is the error type isn't range-checked (macros.failed-uses). -/
theorem failed_range (Γ : Scope) (k : Bool) (p : Nat) (n : Int) :
    (check E Γ (some .err) k (.int p n)).diags = [] := by simp [check, Res.at]

/-! ## A failed pattern -/

/-- The declarations where a name that names nothing has the error type, in the scope that a failed
pattern opens. -/
def Env.lenient (E : Env) : Env :=
  { E with
    const := fun x => match E.const x with
      | .missing => .broken
      | f => f
    fn := fun x => match E.fn x with
      | .missing => .broken
      | f => f }

/-- **No diagnostic follows from a failed pattern that shadows nothing** (macros.failed-uses): let
the pattern have bound the names of `bs`, each of any type, and none that names something outside
it. The arm of the failed pattern binds nothing, and has no diagnostic that it wouldn't have then. -/
theorem failed_pattern {Γ bs : Scope} (h : ∀ x t, bs.lookup x = some t → Γ.lookup x = none ∧ E.const x = .missing)
    (w : Option ETy) (k : Bool) (e : Src) :
    (check E.lenient Γ w k e).diags.Sublist (check E (bs ++ Γ) w k e).diags := by
  have hE : E.lenient.Blurs E := by
    have h := Env.Blurs.refl E
    refine { h with fn := fun x => ?_, const := fun x => ?_ }
    · have hx := h.fn x
      unfold Env.lenient
      dsimp only
      cases hc : E.fn x with
      | missing => exact .broken _
      | broken => exact .broken _
      | found t => rw [hc] at hx; exact hx
    · have hx := h.const x
      unfold Env.lenient
      dsimp only
      cases hc : E.const x with
      | missing => exact .broken _
      | broken => exact .broken _
      | found t => rw [hc] at hx; exact hx
  refine (check_mono_scopes hE (fun x => ?_) (.refl w) k e).diags
  unfold look
  rw [List.lookup_append]
  cases hb : bs.lookup x with
  | some t =>
    obtain ⟨h₁, h₂⟩ := h x t hb
    simp only [h₁, Env.lenient, h₂]
    exact .broken _
  | none =>
    simp only [Option.none_or]
    cases Γ.lookup x with
    | some t => exact .found (.refl t)
    | none => exact hE.const x

/-- The scope that a failed pattern opens, where each name that its parts write has the error type,
whatever it names outside. -/
def withParts (parts : List Name) (Γ : Scope) : Scope := Γ.filter fun b => !parts.contains b.1

theorem lookup_withParts (parts : List Name) (x : Name) : ∀ Γ : Scope,
    (withParts parts Γ).lookup x = if x ∈ parts then none else Γ.lookup x
  | [] => by simp [withParts]
  | (y, t) :: Γ => by
    have ih := lookup_withParts parts x Γ
    unfold withParts at ih ⊢
    rw [List.filter_cons]
    by_cases hy : y ∈ parts
    · rw [ite_eq_right (by simp [hy]), ih]
      split
      · rfl
      · rename_i hx
        rw [List.lookup_cons, show (x == y) = false from beq_false_of_ne fun h => hx (h ▸ hy)]
    · rw [ite_eq_left (by simp [hy]), List.lookup_cons, List.lookup_cons, ih]
      by_cases hxy : x = y
      · subst hxy; simp [hy]
      · rw [beq_false_of_ne hxy]

/-- **A rule under which nothing follows from a failed pattern**: each name that its parts write has
the error type in the scope that it opens. Whatever names of its parts the pattern would have bound,
and to values of any types, the arm has no diagnostic that it wouldn't have then. This is no rule of
the language: macros.failed-uses gives the error type to the names that name nothing, which isn't
enough (`failed_pattern_follows`). -/
theorem parts_pattern {Γ bs : Scope} {parts : List Name} (h : ∀ x t, bs.lookup x = some t → x ∈ parts)
    (w : Option ETy) (k : Bool) (e : Src) :
    (check (E.failing parts.contains) (withParts parts Γ) w k e).diags.Sublist (check E (bs ++ Γ) w k e).diags := by
  refine (check_mono_scopes (failing_blurs E _) (fun x => ?_) (.refl w) k e).diags
  unfold look
  rw [List.lookup_append, lookup_withParts]
  by_cases hx : x ∈ parts
  · rw [ite_eq_left hx]
    simp only [Env.failing, List.contains_iff_mem, hx, ite_true]
    exact .broken _
  · have hb : bs.lookup x = none := by
      cases hb : bs.lookup x with
      | none => rfl
      | some t => exact absurd (h x t hb) hx
    rw [ite_eq_right hx, hb]
    simp only [Option.none_or]
    cases Γ.lookup x with
    | some t => exact .found (.refl t)
    | none => exact (failing_blurs E _).const x

/-! ## Examples -/

/-- Declarations with `print`, a method `len` of `Text`, and no constant. -/
def someDecls : Env where
  fn _ := .missing
  const _ := .missing
  type _ := .missing
  fields _ := .missing
  variants _ := .missing
  method R m := if R = "Text" ∧ m = "len" then .found ⟨[], .int .i64, none⟩ else .missing
  shows _ := true
  clash _ := none

/-- `x.len()`, the body of the arm `some!(x) => x.len()`. -/
def lenOfX : Src := .method 7 (.var 5 "x") "len" .nil

/-- **The rule of the Reference isn't enough** (macros.failed-uses): the pattern `some!(x)` binds `x`
to a `Text`, whose length the arm reads with no error. Once the use fails, `x` is the `i64` that
stands outside, and E0314 follows. With the names of the parts given the error type, nothing does. -/
theorem failed_pattern_follows :
    (check someDecls [("x", .record "Text"), ("x", .int .i64)] none false lenOfX).diags = [] ∧
      (check someDecls.lenient [("x", .int .i64)] none false lenOfX).diags = [⟨7, .noMethod, ""⟩] ∧
        (check (someDecls.failing ["x"].contains) (withParts ["x"] [("x", .int .i64)]) none false lenOfX).diags = [] := by
  decide

/-- With no `x` outside, the arm of the failed pattern has no error. -/
example : (check someDecls.lenient [] none false lenOfX).diags = [] := by decide

end Stilt.Recovery
