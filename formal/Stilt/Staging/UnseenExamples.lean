import Stilt.Staging.Unseen

/-!
# A type without a shape is found where it is first written

`json` reads the parts of its parameter, `each` gives it a list of its own, and `main` calls `each`.
`each` names no shape and reflects on its parameter all the same (meta.reflects). With `i64` the
program passes, and with a function type it fails in `main`, which is where that type is written: the
body of `each` passes in both (meta.unseen-instantiations).
-/

namespace Stilt.Staging.UnseenExamples

private def paramT : TypeParam := { name := "T", bounds := [] }

/-- `fn json<T>(x: T) { … T.shape() … }`, with what it does with the shape left out. -/
private def json : FnDecl :=
  ⟨"json", [paramT], [], [⟨.let, "x", .param "T", none⟩], .unit, Row.pure, .unit, {}⟩

/-- `fn each<T>(xs: List<T>) { json(xs) }`. -/
private def each : FnDecl :=
  ⟨"each", [paramT], [], [⟨.let, "xs", .list (.param "T"), none⟩], .unit, Row.pure,
    .call (.fnRef "json" [.list (.param "T")] []) [.value (.var "xs")] .unit, {}⟩

private def decls : Decls := ⟨[], [], [json, each], [], [], [], [], []⟩

/-- `fn main() { each([]) }`, at a type `τ`. -/
private def program (τ : Ty) : Program :=
  ⟨decls, .call (.fnRef "each" [τ] []) [.value (.list τ [])] .unit, Row.pure, {}, {}⟩

private def deep : Reflection := ⟨true, ["ToJson"]⟩

/-- Of the two, `json` alone names the shape of its parameter. -/
private def reads : Reads := fun f => if f = "json" then [("T", deep)] else []

private theorem json_reads : Reflects decls reads json "T" deep := .reads (by simp [reads, json])

private theorem not_guarded {ps : List TypeParam} {τ : Ty} (h : τ.head? = none)
    (hp : ∀ q ∈ ps, "ToJson" ∉ q.bounds) : ¬deep.Guarded decls ps τ := by
  rintro ⟨G, hG, hs⟩
  cases List.mem_singleton.1 hG
  cases hs with
  | param hq hB => exact hp _ hq hB
  | impl _ hh => rw [h] at hh; cases hh
  | prelude hp => cases hp

open Classical in
/-- A list holds its element: `each` gives `json` its own parameter. -/
private theorem each_reads : Reflects decls reads each "T" deep :=
  .gives (.uses (f := "json") (r := "T") (τs := [.list (.param "T")]) (ρs := []) (List.mem_singleton.2 rfl) rfl
      json_reads rfl)
    (.step (ps := [.param "T"]) (decide_eq_false (not_guarded rfl (by simp [each, paramT]))) rfl (by simp) .refl)

private theorem json_only {q : Name} {k : Reflection} (h : Reflects decls reads json q k) : q = "T" ∧ k = deep := by
  cases h with
  | reads h => simpa [reads, json] using h
  | gives h _ => cases h with
    | uses h | bound h | method h => cases h

/-- What `each` gives is its list, to `json`. -/
private theorem each_gives {σ : Ty} {k : Reflection} (h : Needs decls reads each.body.written σ k) :
    σ = .list (.param "T") ∧ k = deep := by
  cases h with
  | uses hu hf hr hl =>
    cases List.mem_singleton.1 hu
    cases hf
    obtain ⟨rfl, rfl⟩ := json_only hr
    cases hl
    exact ⟨rfl, rfl⟩
  | bound hu hf hq hB =>
    cases List.mem_singleton.1 hu
    cases hf
    cases List.mem_singleton.1 hq
    cases hB
  | method hu => cases List.mem_singleton.1 hu

private theorem of_list {k : Reflection} {σ : Ty} (h : Held decls [paramT] k (.list (.param "T")) σ) :
    σ = .list (.param "T") ∨ σ = .param "T" := by
  unfold Held at h
  split at h
  · cases h with
    | refl => exact .inl rfl
    | step _ hp hm h =>
      cases hp
      cases List.mem_singleton.1 hm
      cases h with
      | refl => exact .inr rfl
      | step _ hp => cases hp
  · exact .inl h

/-- What `main` gives is `τ`, through `each`. -/
private theorem main_gives {τ σ : Ty} {k : Reflection} (h : Needs decls reads (program τ).main.written σ k) : σ = τ := by
  cases h with
  | uses hu hf hr hl =>
    simp only [program, Expr.written, Expr.gather, gatherArgs, gatherExprs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Written.uses.injEq] at hu
    obtain ⟨rfl, rfl, rfl⟩ := hu
    cases hf
    cases hr with
    | reads h => simp [reads, each] at h
    | gives hn hh =>
      obtain ⟨rfl, rfl⟩ := each_gives hn
      rcases of_list hh with h | h <;> cases h
      cases hl
      rfl
  | bound hu hf hq hB =>
    simp only [program, Expr.written, Expr.gather, gatherArgs, gatherExprs, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Written.uses.injEq] at hu
    obtain ⟨rfl, rfl, rfl⟩ := hu
    cases hf
    cases List.mem_singleton.1 hq
    cases hB
  | method hu =>
    simp [program, Expr.written, Expr.gather, gatherArgs, gatherExprs] at hu

private theorem fns_seen (τ : Ty) : ∀ d ∈ (program τ).decls.fns, ∀ σ k,
    Needs decls reads d.body.written σ k → ∀ ρ, Held decls d.typeParams k σ ρ →
      ReadPasses decls d.typeParams k ρ ∨ ∃ q, ρ = .param q := by
  intro d hd σ k hn ρ hρ
  have hd : d = json ∨ d = each := by simpa [program, decls, Decls.fns] using hd
  rcases hd with rfl | rfl
  · cases hn with
    | uses h | bound h | method h => cases h
  · obtain ⟨rfl, rfl⟩ := each_gives hn
    rcases of_list hρ with rfl | rfl
    · exact .inl (.inr rfl)
    · exact .inr ⟨"T", rfl⟩

/-- With `i64`, every use passes. -/
example : ShapesSeen reads (program .i64) where
  main σ k hn ρ hρ := by
    cases main_gives hn
    refine .inr ?_
    unfold Held at hρ
    split at hρ
    · cases hρ with
      | refl => rfl
      | step _ hp hm => cases hp; cases hm
    · subst hρ; rfl
  fns := fns_seen .i64

/-- With `fn() -> ()`, `main` fails, though it names `each` alone, and the bodies of both pass. -/
example : ¬ShapesSeen reads (program (.fn [] .unit Row.pure)) := by
  intro h
  have := h.main (.fn [] .unit Row.pure) deep (.uses (f := "each") (r := "T") (τs := [.fn [] .unit Row.pure])
    (ρs := []) (by simp [program, Expr.written, Expr.gather]) rfl each_reads rfl) _ (held_refl _)
  rcases this with h | h
  · exact not_guarded rfl (by simp) h
  · cases h

end Stilt.Staging.UnseenExamples
