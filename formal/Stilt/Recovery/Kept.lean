import Stilt.Recovery.Bindings

/-!
# The values of a session keep their types

`kept_values_keep_their_type` is the reason for the rule of repl.bindings-across-edits on types
that hold no function, and `kept_functions_keep_their_type` for the others. `signatures_are_needed`
is the edit that shows why the rule asks for the signatures of the functions:

```text
> let g = f              fn f(x: i64) -> i64 { x + 1 }
> g(1)
2: i64
                         the file now has fn f(x: str) -> str { "<{x}>" }
```

No type and no trait changed. The value of `g` is the function `f`, whose calls run its latest code
(repl.program-edits), which would read an integer as a string. So the edit drops `g`.
-/

namespace Stilt.Recovery

/-- What an edit leaves as it is for a type that holds no function. -/
structure Plain (D D' : Decls) (τ : Ty) : Prop where
  unchanged : Unchanged D D' τ
  noFn : ¬HoldsFn D τ

variable {D D' : Decls}

/-- A type written in one that holds no function holds none, and depends on no more. -/
theorem Plain.within {σ τ : Ty} (h : Plain D D' τ) (hw : Within σ τ) : Plain D D' σ := by
  have dep : ∀ {n}, DependsOn D σ n → DependsOn D τ n := by
    intro n hn
    induction hn with
    | named h =>
      obtain ⟨args, h | h⟩ := h
      · exact .named ⟨args, .inl (h.trans hw)⟩
      · exact .named ⟨args, .inr (h.trans hw)⟩
    | through _ hσ hm ih => exact .through ih hσ hm
  refine ⟨fun n hn => h.unchanged n (dep hn), fun hf => h.noFn ?_⟩
  cases hf with
  | named h => obtain ⟨ps, r, ρ, h⟩ := h; exact .named ⟨ps, r, ρ, h.trans hw⟩
  | through hn hσ hf => exact .through (dep hn) hσ hf

/-- A field or a payload, at the type's arguments. -/
theorem Plain.written {n : Name} {args : List Ty} {τ σ : Ty} {s : TySubst} (h : Plain D D' τ)
    (hτ : τ = .record n args ∨ τ = .variant n args) (hs : ∀ x τ', (x, τ') ∈ s → τ' ∈ args)
    (hσ : Writes D n σ) : Plain D D' (σ.substTys s) := by
  have hn : DependsOn D τ n := by
    rcases hτ with rfl | rfl
    · exact .named ⟨args, .inl .self⟩
    · exact .named ⟨args, .inr .self⟩
  have arg : ∀ {x τ'}, (x, τ') ∈ s → Within τ' τ := by
    intro x τ' hx
    rcases hτ with rfl | rfl
    · exact .record (hs x τ' hx) .self
    · exact .variant (hs x τ' hx) .self
  have dep : ∀ {m}, DependsOn D (σ.substTys s) m → DependsOn D τ m := by
    intro m hm
    induction hm with
    | named h' =>
      rcases names_subst h' with h' | ⟨x, τ', hx, args', h'⟩
      · exact .through hn hσ h'
      · rcases h' with h' | h'
        · exact .named ⟨args', .inl (h'.trans (arg hx))⟩
        · exact .named ⟨args', .inr (h'.trans (arg hx))⟩
    | through _ hσ' hm ih => exact .through ih hσ' hm
  refine ⟨fun m hm => h.unchanged m (dep hm), fun hf => h.noFn ?_⟩
  cases hf with
  | named h' =>
    rcases namesFn_subst h' with h' | ⟨x, τ', hx, ps, r, ρ, h'⟩
    · exact .through hn hσ h'
    · exact .named ⟨ps, r, ρ, h'.trans (arg hx)⟩
  | through hm hσ' hf => exact .through (dep hm) hσ' hf

theorem mem_zip_right {α β : Type} : ∀ {as : List α} {bs : List β} {a : α} {b : β},
    (a, b) ∈ as.zip bs → b ∈ bs
  | _ :: _, _ :: _, _, _, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_right h)

theorem Plain.fields {R : Name} {args : List Ty} {r : RecordDecl} (h : Plain D D' (.record R args))
    (hr : D.record? R = some r) : ∀ f σ, (f, σ) ∈ r.fieldsAt args → Plain D D' σ := by
  intro f σ hσ
  obtain ⟨⟨f', σ'⟩, hm, he⟩ := List.mem_map.1 hσ
  cases he
  exact h.written (.inl rfl) (fun x τ' hx => mem_zip_right hx) (.field hr hm)

theorem Plain.payloads {T C : Name} {args : List Ty} {t : VariantDecl} {τs : List Ty}
    (h : Plain D D' (.variant T args)) (ht : D.variant? T = some t)
    (hC : (t.ctorsAt args).lookup C = some τs) : ∀ σ ∈ τs, Plain D D' σ := by
  intro σ hσ
  obtain ⟨⟨C', σs⟩, hm, he⟩ := List.mem_map.1 (mem_of_lookup hC)
  cases he
  obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hσ
  exact h.written (.inr rfl) (fun x τ' hx => mem_zip_right hx) (.payload ht hm hσ')

/-- A function value has a function type. -/
theorem fits_fn {ps : List (Mode × Ty)} {r : Ty} {ρ : Row} {τ : Ty} (h : Fits (.fn ps r ρ) τ) :
    NamesFn τ := by
  cases h with
  | refl => exact ⟨ps, r, ρ, .self⟩
  | fn _ => exact ⟨ps, r, _, .self⟩

mutual

/-- **A value whose type holds no function keeps it across an edit** that changes no declaration
that the type depends on (repl.bindings-across-edits), so the session may keep the binding. -/
theorem kept_values_keep_their_type : ∀ {v : Value} {τ : Ty}, ValueHasType D v τ →
    Plain D D' τ → ValueHasType D' v τ
  | _, _, .int h, _ => .int h
  | _, _, .float, _ => .float
  | _, _, .str, _ => .str
  | _, _, .bool, _ => .bool
  | _, _, .unit, _ => .unit
  | _, _, .record (R := R) (args := args) hr h, hp =>
    .record ((hp.unchanged R (.named ⟨args, .inl .self⟩)).1 _ hr)
      (kept_fields h fun f σ hm => hp.fields hr f σ hm)
  | _, _, .variant (T := T) (args := args) ht hC h, hp =>
    .variant ((hp.unchanged T (.named ⟨args, .inr .self⟩)).2 _ ht) hC
      (kept_all h (hp.payloads ht hC))
  | _, _, .list h, hp =>
    .list (kept_all h fun σ hσ => by
      rw [(List.mem_replicate.1 hσ).2]; exact hp.within (.list .self))
  | _, _, .tuple h, hp => .tuple (kept_all h fun _ hσ => hp.within (.tuple hσ .self))
  | _, _, .map hk hv hd, hp =>
    .map (kept_all hk fun σ hσ => by
        rw [(List.mem_replicate.1 hσ).2]; exact hp.within (.key .self))
      (kept_all hv fun σ hσ => by
        rw [(List.mem_replicate.1 hσ).2]; exact hp.within (.value .self))
      (kept_all hd fun σ hσ => by
        rw [(List.mem_replicate.1 hσ).2]; exact hp.within (.value .self))
  | _, _, .set h, hp =>
    .set (kept_all h fun σ hσ => by
      rw [(List.mem_replicate.1 hσ).2]; exact hp.within (.set .self))
  | _, _, .closure h, hp => absurd (.named (fits_fn h)) hp.noFn
  | _, _, .function _ _ _ _ h, hp => absurd (.named (fits_fn (by
      simpa only [FnDecl.type, Ty.substTys, Ty.substRows] using h))) hp.noFn

theorem kept_all : ∀ {vs : List Value} {τs : List Ty}, ValuesHaveTypes D vs τs →
    (∀ σ ∈ τs, Plain D D' σ) → ValuesHaveTypes D' vs τs
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hp => .cons (kept_values_keep_their_type h (hp _ List.mem_cons_self))
      (kept_all hs fun σ hσ => hp σ (List.mem_cons_of_mem _ hσ))

theorem kept_fields : ∀ {fs : List (Name × Value)} {τs : List (Name × Ty)},
    FieldValuesHaveTypes D fs τs → (∀ f σ, (f, σ) ∈ τs → Plain D D' σ) →
      FieldValuesHaveTypes D' fs τs
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hp => .cons (kept_values_keep_their_type h (hp _ _ List.mem_cons_self))
      (kept_fields hs fun f σ hσ => hp f σ (List.mem_cons_of_mem _ hσ))

end

/-! ## Functions -/

mutual

/-- **A value that holds functions keeps its type** while the edit leaves what code relies on
(repl.bindings-across-edits). A body may change, since a function value runs its latest code, while
a closure keeps the code that it was made with (repl.program-edits), which the value holds.

Missing from repl.bindings-across-edits: that the body of a closure, which `ValueHasType` doesn't
look into, has its type in the edited program too. -/
theorem kept_functions_keep_their_type (hD : SameDeclarations D D') :
    ∀ {v : Value} {τ : Ty}, ValueHasType D v τ → ValueHasType D' v τ
  | _, _, .int h => .int h
  | _, _, .float => .float
  | _, _, .str => .str
  | _, _, .bool => .bool
  | _, _, .unit => .unit
  | _, _, .record (R := R) hr h => .record ((hD.types R).1 _ hr) (sameFields hD h)
  | _, _, .variant (T := T) ht hC h => .variant ((hD.types T).2 _ ht) hC (sameAll hD h)
  | _, _, .list h => .list (sameAll hD h)
  | _, _, .tuple h => .tuple (sameAll hD h)
  | _, _, .map hk hv hd => .map (sameAll hD hk) (sameAll hD hv) (sameAll hD hd)
  | _, _, .set h => .set (sameAll hD h)
  | _, _, .closure h => .closure h
  | _, _, .function (f := f) (d := d) (types := types) h1 h2 h3 h4 h5 => by
    obtain ⟨d', h, ht, hp, hr⟩ := hD.signatures f d h1
    refine .function h (h2.trans (by rw [hp])) (h3.trans (by rw [hr])) (by rw [ht, hr]; exact h4) ?_
    have : d'.typeArgs types = d.typeArgs types := by simp only [FnDecl.typeArgs, hp]
    rw [ht, this, hr]
    exact h5

theorem sameAll (hD : SameDeclarations D D') : ∀ {vs : List Value}
    {τs : List Ty}, ValuesHaveTypes D vs τs → ValuesHaveTypes D' vs τs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (kept_functions_keep_their_type hD h) (sameAll hD hs)

theorem sameFields (hD : SameDeclarations D D') : ∀ {fs : List (Name × Value)}
    {τs : List (Name × Ty)}, FieldValuesHaveTypes D fs τs → FieldValuesHaveTypes D' fs τs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (kept_functions_keep_their_type hD h) (sameFields hD hs)

end

/-! ## Why the rule asks for the signatures -/

/-- `fn f(x: T) -> T { x }`. -/
def fnOfType (τ : Ty) : FnDecl where
  name := "f"
  typeParams := []
  rowParams := []
  params := [⟨.let, "x", τ, none⟩]
  result := τ
  row := { io := false, raise := none, vars := [], effects := [], resume := none }
  body := .var "x"

/-- A program with `f` alone. -/
def oneFn (τ : Ty) : Decls where
  records := []
  variants := []
  functions := [fnOfType τ]
  impls := []
  traits := []
  traitImpls := []
  effects := []

/-- **The signatures are needed** (repl.bindings-across-edits). `let g = f` binds the function `f`.
An edit changes the types of its parameter and of its result, and no declaration of a type or of a
trait. The value of `g` hasn't the type that `f` had any more, and the edit drops it. -/
theorem signatures_are_needed :
    let before := oneFn (.int .i64)
    let after := oneFn .str
    let τ := (fnOfType (.int .i64)).type
    ValueHasType before (.function "f" [] []) τ ∧ (∀ n, SameType before after n) ∧
      after.traits = before.traits ∧ ¬ValueHasType after (.function "f" [] []) τ ∧
        ¬Kept before after τ := by
  have typed : ValueHasType (oneFn (.int .i64)) (.function "f" [] []) (fnOfType (.int .i64)).type :=
    .function (d := fnOfType (.int .i64)) rfl rfl rfl (Ty.instantiableBy_nil _) (.refl _)
  have untyped : ¬ValueHasType (oneFn .str) (.function "f" [] []) (fnOfType (.int .i64)).type := by
    intro h
    cases h with
    | function hd _ _ _ h =>
      cases (Option.some.inj hd : fnOfType .str = _)
      cases h
  exact ⟨typed, fun n => ⟨fun _ h => h, fun _ h => h⟩, rfl, untyped, fun h =>
    untyped (kept_functions_keep_their_type (h.2 (.named ⟨_, _, _, .self⟩)) typed)⟩

end Stilt.Recovery
