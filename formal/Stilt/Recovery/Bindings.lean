import Stilt.Theorems

/-!
# What a session's bindings keep across an edit of the program

A binding holds a value of the type that its `let` gave it. After an edit, the declarations are
others, and repl.bindings-across-edits drops the bindings whose types changed.
`kept_values_keep_their_type` proves that the declarations that a type depends on are enough for a
type that holds no function: the value has its type in the edited program too. A value that holds a
function relies on more, on every type and on the signatures of the functions, and
`kept_functions_keep_their_type` proves that what the rule asks for is enough.
`signatures_are_needed` is an edit of one signature after which a value would no longer have its
type.
-/

namespace Stilt.Recovery

/-- `Within σ τ`: the type `σ` is written in `τ`. -/
inductive Within (σ : Ty) : Ty → Prop
  | self : Within σ σ
  | list {τ} : Within σ τ → Within σ (.list τ)
  | tuple {τs τ} : τ ∈ τs → Within σ τ → Within σ (.tuple τs)
  | record {R τs τ} : τ ∈ τs → Within σ τ → Within σ (.record R τs)
  | variant {T τs τ} : τ ∈ τs → Within σ τ → Within σ (.variant T τs)
  | key {κ τ} : Within σ κ → Within σ (.map κ τ)
  | value {κ τ} : Within σ τ → Within σ (.map κ τ)
  | set {τ} : Within σ τ → Within σ (.set τ)
  | view {τ} : Within σ τ → Within σ (.view τ)
  | shared {τ} : Within σ τ → Within σ (.shared τ)
  | param {ps r ρ m τ} : (m, τ) ∈ ps → Within σ τ → Within σ (.fn ps r ρ)
  | result {ps r ρ} : Within σ r → Within σ (.fn ps r ρ)

/-- A type names the declared type `n`. -/
def NamesType (τ : Ty) (n : Name) : Prop :=
  ∃ args, Within (.record n args) τ ∨ Within (.variant n args) τ

/-- A type has a function type in it. -/
def NamesFn (τ : Ty) : Prop := ∃ ps r ρ, Within (.fn ps r ρ) τ

/-- The types of the fields or payloads that the declaration of `n` writes. -/
inductive Writes (D : Decls) (n : Name) (σ : Ty) : Prop
  | field {r f} : D.record? n = some r → (f, σ) ∈ r.fields → Writes D n σ
  | payload {t C σs} : D.variant? n = some t → (C, σs) ∈ t.ctors → σ ∈ σs → Writes D n σ

/-- **The declarations that a type depends on** (repl.bindings-across-edits): those of the types
that it names, and of the types that their fields and payloads name in turn. -/
inductive DependsOn (D : Decls) (τ : Ty) : Name → Prop
  | named {n} : NamesType τ n → DependsOn D τ n
  | through {n σ m} : DependsOn D τ n → Writes D n σ → NamesType σ m → DependsOn D τ m

/-- A type holds a function type: it has one in it, or a field or a payload that it depends on
does. -/
inductive HoldsFn (D : Decls) (τ : Ty) : Prop
  | named : NamesFn τ → HoldsFn D τ
  | through {n σ} : DependsOn D τ n → Writes D n σ → NamesFn σ → HoldsFn D τ

/-- The declaration of the type `n` isn't removed or changed between `D` and `D'`. A type that only
`D'` declares is no change: nothing that `D` typed names it. -/
def SameType (D D' : Decls) (n : Name) : Prop :=
  (∀ r, D.record? n = some r → D'.record? n = some r) ∧
    ∀ t, D.variant? n = some t → D'.variant? n = some t

/-- No declaration that `τ` depends on is removed or changed between `D` and `D'`. -/
def Unchanged (D D' : Decls) (τ : Ty) : Prop := ∀ n, DependsOn D τ n → SameType D D' n

/-- Every function keeps its signature, those of the `impl` blocks and of the trait impls among
them. -/
def SameSignatures (D D' : Decls) : Prop :=
  ∀ f d, D.fn? f = some d → ∃ d', D'.fn? f = some d' ∧ d'.type = d.type ∧
    d'.typeParams = d.typeParams ∧ d'.rowParams = d.rowParams

/-- **What code relies on of the program that it was checked in** (repl.bindings-across-edits): the
declarations of the types, the traits and the effects, the signatures of the functions, the
headers of the trait impls and the types of the constants. An edit of a body leaves all of them,
and so does a new declaration. -/
structure SameDeclarations (D D' : Decls) : Prop where
  types : ∀ n, SameType D D' n
  signatures : SameSignatures D D'
  traits : ∀ n t, D.trait? n = some t → D'.trait? n = some t
  effects : ∀ n e, D.effect? n = some e → D'.effect? n = some e
  impls : ∀ t h i, D.traitImpl? t h = some i →
    ∃ i', D'.traitImpl? t h = some i' ∧ i'.args = i.args ∧ i'.typeParams = i.typeParams
  constants : ∀ n c, D.const? n = some c → ∃ c', D'.const? n = some c' ∧ c'.type = c.type

/-- **The bindings that an edit keeps** (repl.bindings-across-edits): one whose type holds no
function, while the declarations that the type depends on stay as they are, and any other while
everything that code relies on does.

`ValueHasType` doesn't look into the body of a closure. `Stilt.Edits.Keeps` proves of a smaller
language that it has its type in the edited program too (`Edits.Live.ValTy.mono`).

Missing from repl.bindings-across-edits: handlers, lazy values, tasks and iterators, which the
calculus has no types for; and what an edit of a body can change of the code of its callers: the
type parameters it reflects on, its in-place parameters and the traits of bound tests. -/
def Kept (D D' : Decls) (τ : Ty) : Prop :=
  Unchanged D D' τ ∧ (HoldsFn D τ → SameDeclarations D D')

/-! ## The parts of a type at arguments -/

theorem Within.trans {σ τ ρ : Ty} (h : Within σ τ) (h' : Within τ ρ) : Within σ ρ := by
  induction h' with
  | self => exact h
  | list _ ih => exact .list ih
  | tuple hm _ ih => exact .tuple hm ih
  | record hm _ ih => exact .record hm ih
  | variant hm _ ih => exact .variant hm ih
  | key _ ih => exact .key ih
  | value _ ih => exact .value ih
  | set _ ih => exact .set ih
  | view _ ih => exact .view ih
  | shared _ ih => exact .shared ih
  | param hm _ ih => exact .param hm ih
  | result _ ih => exact .result ih

theorem mem_substTyList {s : TySubst} : ∀ {τs : List Ty} {σ : Ty}, σ ∈ substTyList s τs →
    ∃ τ ∈ τs, σ = τ.substTys s
  | τ :: τs, σ, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨τ, List.mem_cons_self, rfl⟩
    · obtain ⟨ρ, hρ, h⟩ := mem_substTyList h
      exact ⟨ρ, List.mem_cons_of_mem _ hρ, h⟩

theorem mem_substParamTys {s : TySubst} : ∀ {ps : List (Mode × Ty)} {m : Mode} {σ : Ty},
    (m, σ) ∈ substParamTys s ps → ∃ τ, (m, τ) ∈ ps ∧ σ = τ.substTys s
  | (_, τ) :: ps, m, σ, h => by
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨τ, List.mem_cons_self, rfl⟩
    · obtain ⟨ρ, hρ, h⟩ := mem_substParamTys h
      exact ⟨ρ, List.mem_cons_of_mem _ hρ, h⟩

/-- What is written in a type at arguments is written in the type, in an argument, or is a
parameter. -/
theorem within_subst {s : TySubst} {σ τ : Ty} (h : Within σ (τ.substTys s)) :
    (∃ ρ, Within ρ τ ∧ (∀ x, ρ ≠ .param x) ∧ σ = ρ.substTys s) ∨
      (∃ x τ', (x, τ') ∈ s ∧ Within σ τ') ∨ ∃ x, σ = .param x := by
  generalize hu : τ.substTys s = u at h
  have atParam : ∀ {x v}, Ty.substTys s (.param x) = v → Within σ v →
      (∃ x τ', (x, τ') ∈ s ∧ Within σ τ') ∨ ∃ x, σ = .param x := by
    intro x v hv hw
    simp only [Ty.substTys] at hv
    cases hl : s.lookup x with
    | none =>
      rw [hl] at hv
      simp only [Option.getD_none] at hv
      subst hv
      cases hw
      exact .inr ⟨x, rfl⟩
    | some τ' =>
      rw [hl] at hv
      simp only [Option.getD_some] at hv
      subst hv
      exact .inl ⟨x, _, mem_of_lookup hl, hw⟩
  induction h generalizing τ with
  | self =>
    by_cases hp : ∃ x, τ = .param x
    · obtain ⟨x, rfl⟩ := hp
      exact .inr (atParam hu .self)
    · exact .inl ⟨τ, .self, fun x hx => hp ⟨x, hx⟩, hu.symm⟩
  | list hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.list hw))
    case list =>
      rcases ih (Ty.list.inj hu) with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .list h1, h2, h3⟩
      · exact .inr h
  | set hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.set hw))
    case set =>
      rcases ih (Ty.set.inj hu) with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .set h1, h2, h3⟩
      · exact .inr h
  | view hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.view hw))
    case view =>
      rcases ih (Ty.view.inj hu) with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .view h1, h2, h3⟩
      · exact .inr h
  | shared hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.shared hw))
    case shared =>
      rcases ih (Ty.shared.inj hu) with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .shared h1, h2, h3⟩
      · exact .inr h
  | key hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.key hw))
    case map =>
      rcases ih (Ty.map.inj hu).1 with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .key h1, h2, h3⟩
      · exact .inr h
  | value hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.value hw))
    case map =>
      rcases ih (Ty.map.inj hu).2 with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .value h1, h2, h3⟩
      · exact .inr h
  | result hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.result hw))
    case fn =>
      rcases ih (Ty.fn.inj hu).2.1 with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .result h1, h2, h3⟩
      · exact .inr h
  | tuple hm hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.tuple hm hw))
    case tuple =>
      rw [← Ty.tuple.inj hu] at hm
      obtain ⟨τ, hτ, h⟩ := mem_substTyList hm
      rcases ih h.symm with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .tuple hτ h1, h2, h3⟩
      · exact .inr h
  | record hm hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.record hm hw))
    case record =>
      rw [← (Ty.record.inj hu).2] at hm
      obtain ⟨τ, hτ, h⟩ := mem_substTyList hm
      rcases ih h.symm with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .record hτ h1, h2, h3⟩
      · exact .inr h
  | variant hm hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.variant hm hw))
    case variant =>
      rw [← (Ty.variant.inj hu).2] at hm
      obtain ⟨τ, hτ, h⟩ := mem_substTyList hm
      rcases ih h.symm with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .variant hτ h1, h2, h3⟩
      · exact .inr h
  | param hm hw ih =>
    cases τ <;> try (simp only [Ty.substTys, reduceCtorEq] at hu)
    case param => exact .inr (atParam hu (.param hm hw))
    case fn =>
      rw [← (Ty.fn.inj hu).1] at hm
      obtain ⟨τ, hτ, h⟩ := mem_substParamTys hm
      rcases ih h.symm with ⟨ρ, h1, h2, h3⟩ | h
      · exact .inl ⟨ρ, .param hτ h1, h2, h3⟩
      · exact .inr h

/-- A type at arguments names what the type names, or what an argument does. -/
theorem names_subst {s : TySubst} {τ : Ty} {n : Name} (h : NamesType (τ.substTys s) n) :
    NamesType τ n ∨ ∃ x τ', (x, τ') ∈ s ∧ NamesType τ' n := by
  obtain ⟨args, h | h⟩ := h
  · rcases within_subst h with ⟨ρ, h1, h2, h3⟩ | ⟨x, τ', h1, h2⟩ | ⟨x, h⟩
    · cases ρ <;> simp only [Ty.substTys, reduceCtorEq] at h3
      case param x => exact absurd rfl (h2 x)
      case record => cases h3; exact .inl ⟨_, .inl h1⟩
    · exact .inr ⟨x, τ', h1, args, .inl h2⟩
    · cases h
  · rcases within_subst h with ⟨ρ, h1, h2, h3⟩ | ⟨x, τ', h1, h2⟩ | ⟨x, h⟩
    · cases ρ <;> simp only [Ty.substTys, reduceCtorEq] at h3
      case param x => exact absurd rfl (h2 x)
      case variant => cases h3; exact .inl ⟨_, .inr h1⟩
    · exact .inr ⟨x, τ', h1, args, .inr h2⟩
    · cases h

theorem namesFn_subst {s : TySubst} {τ : Ty} (h : NamesFn (τ.substTys s)) :
    NamesFn τ ∨ ∃ x τ', (x, τ') ∈ s ∧ NamesFn τ' := by
  obtain ⟨ps, r, ρ', h⟩ := h
  rcases within_subst h with ⟨ρ, h1, h2, h3⟩ | ⟨x, τ', h1, h2⟩ | ⟨x, h⟩
  · cases ρ <;> simp only [Ty.substTys, reduceCtorEq] at h3
    case param x => exact absurd rfl (h2 x)
    case fn => exact .inl ⟨_, _, _, h1⟩
  · exact .inr ⟨x, τ', h1, ps, r, ρ', h2⟩
  · cases h

end Stilt.Recovery
