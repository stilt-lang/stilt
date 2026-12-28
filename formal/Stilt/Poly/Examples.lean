import Stilt.Poly.Arguments
import Stilt.Poly.Placement

/-!
# Polymorphic function types on the Reference's examples
-/

namespace Stilt.Poly.Examples

/-! ## Arguments -/

/-- `fn<T: Show>(T) -> str`. -/
def shown : PolyFn := ⟨[{ name := "T", bounds := ["Show"] }], [(.let, .param "T")], .str, .pure⟩

/-- `fn<T>(T) -> T`. -/
def same : PolyFn := ⟨[{ name := "T", bounds := [] }], [(.let, .param "T")], .param "T", .pure⟩

/-- `fn sorted_text<T: Ord + Show>(x: T) -> str`. -/
def sortedText : FnDecl where
  name := "sorted_text"
  typeParams := [{ name := "T", bounds := ["Ord", "Show"] }]
  params := [⟨.let, "x", .param "T", none⟩]
  result := .str
  row := .pure
  rowParams := []
  body := .op .showValue [.var "x"]

def decls : Decls := ⟨[], [], [sortedText], [], [], [], [], []⟩

/-- The scope of `main`, and where its body runs. -/
def main : RowScope := ⟨[], fun _ _ => False, fun _ _ => False, []⟩
def fx : Effects := ⟨.pure, false, false, .unit, false, false⟩

theorem shown_wellFormed : shown.WellFormed decls main where
  distinct := by simp [PolyFn.names, shown]
  unshadowed := by simp [RowScope.typeNames, main]
  used := by simp [PolyFn.names, shown, PolyFn.type, Ty.params, paramTysParams]
  types := by simp [shown]
  bounds := by simp [shown, decls, Decls.trait?]
  boundsNamed := by simp [shown, TypeParam.named]
  type := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [shown, PolyFn.type, Ty.rows, paramRows, Row.rows, Row.pure, RowScope.withRigid, main, Ty.params,
        paramTysParams, Row.ParamFree, Ty.ViewsViewable, Ty.views, paramTysViews, Row.views]

/-- `|x| "{x}"`, whose parameter takes the rigid `T`. -/
def text : Expr := .closure [⟨.let, "x", .param "T", none⟩] .str .pure (.op .showValue [.var "x"])

/-- The rigid `T` implements `Show`, by its bound. -/
theorem show_param : decls.Implements (main.withRigid shown) .show (.param "T") :=
  ⟨fun τ => τ = .param "T", rfl, fun τ h => by
    subst h; exact ⟨{ name := "T", bounds := ["Show"] }, .head _, rfl, .head _⟩⟩

/-- It is accepted where `fn<T: Show>(T) -> str` is expected, as in `both(|x| "{x}", 1, "a")`
(polymorphism.arguments). -/
theorem text_accepted : shown.Accepts decls main [] fx text :=
  ⟨rfl, _, .closure (by simp) (by decide) shown_wellFormed.type
    (.op (o := .showValue) .showValue (.cons (.var rfl) (.refl _) .nil) (fun _ h => nomatch h)
      ⟨fun p hp => by
        obtain rfl := List.mem_singleton.1 hp
        exact show_param, fun _ h => nomatch h⟩ (fun h => nomatch h)) (.refl _), .refl _⟩

/-- `|x| x` there gives its rigid parameter, not a `str`, and `|x| 0` gives an `i64` where
`fn<T>(T) -> T` expects its `T`: each is E0311 (polymorphism.arguments). -/
theorem identity_refused {ρ : Row} {τ : Ty} (h : HasType decls (main.withRigid shown) [] fx
    (.closure [⟨.let, "x", .param "T", none⟩] .str ρ (.var "x")) τ) : False := by
  cases h with
  | closure _ _ _ hb hf => cases hb with | var hx => cases hx; cases hf

theorem zero_refused {ρ : Row} {τ : Ty} (h : HasType decls (main.withRigid same) [] fx
    (.closure [⟨.let, "x", .param "T", none⟩] (.param "T") ρ (.int 0)) τ) : False := by
  cases h with
  | closure _ _ _ hb hf => cases hb with | int => cases hf

/-- `|x| x` given for `fn<T: Show>(T) -> A` can't make `A` its rigid parameter, whatever type of the
caller `A` is (polymorphism.arguments). -/
example {A : Ty} (hA : A.params = []) : ¬ Fits (.param "T") A :=
  PolyFn.rigid_stays shown_wellFormed (.head _) fun U hU => by rw [hA] at hU; cases hU

/-- `fn numbered(n: i64) -> str` fixes the rigid type, so `both(numbered, 1, "a")` is E0311
(polymorphism.arguments). -/
example : ¬ Fits (.fn [(.let, .i64)] .str .pure) shown.type := fun h =>
  absurd (PolyFn.names_of_fits shown_wellFormed h (fun h => nomatch h) "T" (.head _)) (by decide)

/-- `sorted_text` needs `Ord`, which `fn<T: Show>` doesn't give its `T`: `both(sorted_text, 1, "a")`
is E0318 (polymorphism.arguments). -/
theorem sorted_refused {τ : Ty} (h : HasType decls (main.withRigid shown) [] fx
    (.fnRef "sorted_text" [.param "T"] []) τ) : False := by
  obtain ⟨p, hp, -, hB⟩ := PolyFn.bounds_given (d := sortedText) (T := "T") (B := "Ord") rfl h (.head _) (.head _)
  obtain rfl := List.mem_singleton.1 hp
  exact absurd hB (by decide)

/-- `f(n)` takes `T` to be `i64`, and `f(s)` takes it to be `str`: each is an instance
(polymorphism.instantiation). -/
example : shown.type.substTys (shown.at [] [.i64]) = .fn [(.let, .i64)] .str .pure := by rfl
example : shown.type.substTys (shown.at [] [.str]) = .fn [(.let, .str)] .str .pure := by rfl

/-- `fn<A: Show>(A) -> str` is the same type as `fn<T: Show>(T) -> str`, and `fn<A>(A) -> str`,
without the bound, isn't (polymorphism.instantiation). -/
example : shown.Same ⟨[{ name := "A", bounds := ["Show"] }], [(.let, .param "A")], .str, .pure⟩ :=
  ⟨rfl, rfl, rfl⟩
example : ¬ shown.Same ⟨[{ name := "A", bounds := [] }], [(.let, .param "A")], .str, .pure⟩ :=
  fun h => absurd h.bounds (by decide)

/-! ## Placement -/

def i64 : Written := .name "i64" []
def t : Written := .name "T" []
/-- `fn<T>(T) -> T`. -/
def id' : Written := .fn ["T"] [t] t

/-- The types of `type Style = { wrap: fn<T: Show>(T) -> str }`, of `| Custom(fn<T: Show>(T) -> str)`,
of a parameter, and of a parameter of a function type may be polymorphic (polymorphism.placement). -/
example : id'.misplaced .recordField = [] ∧ id'.misplaced .payloadField = [] ∧ id'.misplaced .parameter = [] ∧
    (Written.fn [] [id'] i64).misplaced .annotation = [] := by decide

/-- `items: List<fn<T>(T) -> T>`, `fn maker() -> fn<T>(T) -> T`, `let f: fn<T>(T) -> T = ident` and
`p: (fn<T>(T) -> T, i64)` are E0340 (polymorphism.placement). -/
example : (Written.name "List" [id']).misplaced .recordField = [.typeArgument] := by decide
example : id'.misplaced .result = [.result] := by decide
example : id'.misplaced .annotation = [.annotation] := by decide
example : (Written.tuple [id', i64]).misplaced .parameter = [.tupleElement] := by decide

/-- `fn<T, U>(T) -> T` is E0339 at `U`, and `fn<T: Show>() -> str` at `T`
(polymorphism.function-types). -/
example : (Written.fn ["T", "U"] [t] t).unused = ["U"] := by decide
example : (Written.fn ["T"] [] (.name "str" [])).unused = ["T"] := by decide
example : id'.unused = [] := by decide

/-- `fn outer<T>(g: fn<T>(T) -> T)` is E0208 at the inner `T`, and two function types side by side
may each declare a `T` (polymorphism.function-types). -/
example : id'.shadowed ["T"] = ["T"] := by decide
example : (Written.fn [] [id', id'] i64).shadowed [] = [] := by decide

end Stilt.Poly.Examples
