import Stilt.Generics

/-!
# A type as a symbol applied to types

Every type of the calculus is a symbol, as `List`, `Point` or `fn` with its modes and its row,
applied to the types that it is written with (`Ty.sym`, `Ty.inner`). `Ty.fold` computes a value
over a type from those, and the walks of `Stilt.Staging.TypeWalk` need two facts of it: a type is
its symbol and its arguments (`Ty.ext`), and folding an instance is folding the type with each of
its parameters given what its argument folds to (`fold_subst`).

A row is part of the symbol, as an instantiation of type parameters never meets one
(`Stilt.Generics`).
-/

namespace Stilt.Staging

local instance : DecidableEq Row := fun ρ σ =>
  if h : Row.beq ρ σ then isTrue (Row.eq_of_beq ρ h) else isFalse fun e => h (e ▸ Row.beq_refl ρ)

/-- What a type is but for the types it is written with, whose number is part of it. -/
inductive Sym where
  | int (k : IntTy)
  | float (k : FloatTy)
  | bool
  | str
  | unit
  | never
  | record (name : Name) (n : Nat)
  | variant (name : Name) (n : Nat)
  | list
  | tuple (n : Nat)
  | map
  | set
  | param (name : Name)
  | fn (modes : List Mode) (row : Row)
  | view
  | shared
  | value (v : ValueArg)
  deriving DecidableEq

/-- How many types a symbol is applied to. -/
def Sym.arity : Sym → Nat
  | .record _ n | .variant _ n | .tuple n => n
  | .list | .set | .view | .shared => 1
  | .map => 2
  | .fn ms _ => ms.length + 1
  | _ => 0

def _root_.Stilt.Ty.sym : Ty → Sym
  | .int k => .int k
  | .float k => .float k
  | .bool => .bool
  | .str => .str
  | .unit => .unit
  | .never => .never
  | .record R τs => .record R τs.length
  | .variant T τs => .variant T τs.length
  | .list _ => .list
  | .tuple τs => .tuple τs.length
  | .map _ _ => .map
  | .set _ => .set
  | .param x => .param x
  | .fn ps _ ρ => .fn (ps.map Prod.fst) ρ
  | .view _ => .view
  | .shared _ => .shared
  | .value v => .value v

/-- The types that a type is written with. -/
def _root_.Stilt.Ty.inner : Ty → List Ty
  | .record _ τs | .variant _ τs | .tuple τs => τs
  | .list τ | .set τ | .view τ | .shared τ => [τ]
  | .map κ τ => [κ, τ]
  | .fn ps r _ => ps.map Prod.snd ++ [r]
  | _ => []

theorem inner_length (τ : Ty) : τ.inner.length = τ.sym.arity := by
  cases τ <;> simp [Ty.inner, Ty.sym, Sym.arity]

theorem pairs_ext {α β : Type} : ∀ {ps qs : List (α × β)}, ps.map Prod.fst = qs.map Prod.fst →
    ps.map Prod.snd = qs.map Prod.snd → ps = qs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | (_, _) :: ps, (_, _) :: qs, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    rw [h.1, h'.1, pairs_ext h.2 h'.2]

/-- **A type is its symbol and its arguments.** -/
theorem _root_.Stilt.Ty.ext {τ σ : Ty} (h : τ.sym = σ.sym) (h' : τ.inner = σ.inner) : τ = σ := by
  cases τ <;> cases σ <;> simp_all [Ty.sym, Ty.inner]
  exact pairs_ext h.1 h'.1

theorem arg_smaller {τ σ : Ty} (h : σ ∈ τ.inner) : sizeOf σ < sizeOf τ := by
  cases τ <;> simp only [Ty.inner, List.not_mem_nil, List.mem_cons, or_false, List.mem_append,
    List.mem_map] at h
  case record | variant | tuple => have := List.sizeOf_lt_of_mem h; simp; omega
  case list | set | view | shared => subst h; simp
  case map => rcases h with rfl | rfl <;> simp <;> omega
  case fn =>
    rcases h with ⟨⟨m, τ⟩, hp, rfl⟩ | rfl
    · have := List.sizeOf_lt_of_mem hp
      simp only [Prod.mk.sizeOf_spec] at this
      simp; omega
    · simp; omega

/-- Induction on a type by its arguments. -/
theorem _root_.Stilt.Ty.byArgs {P : Ty → Prop} (h : ∀ τ, (∀ σ ∈ τ.inner, P σ) → P τ) (τ : Ty) : P τ :=
  h τ fun σ hσ => have := arg_smaller hσ; Ty.byArgs h σ
termination_by sizeOf τ

/-! ## Folding -/

section

variable {β : Type}

mutual

/-- The value of a type from those of its arguments, a parameter's being what `env` gives it. -/
def _root_.Stilt.Ty.fold (env : Name → Option β) (f : Sym → List β → β) : Ty → β
  | .param x => (env x).getD (f (.param x) [])
  | .int k => f (.int k) []
  | .float k => f (.float k) []
  | .bool => f .bool []
  | .str => f .str []
  | .unit => f .unit []
  | .never => f .never []
  | .record R τs => f (.record R τs.length) (foldAll env f τs)
  | .variant T τs => f (.variant T τs.length) (foldAll env f τs)
  | .list τ => f .list [τ.fold env f]
  | .tuple τs => f (.tuple τs.length) (foldAll env f τs)
  | .map κ τ => f .map [κ.fold env f, τ.fold env f]
  | .set τ => f .set [τ.fold env f]
  | .fn ps r ρ => f (.fn (ps.map Prod.fst) ρ) (foldParams env f ps ++ [r.fold env f])
  | .view τ => f .view [τ.fold env f]
  | .shared τ => f .shared [τ.fold env f]
  | .value v => f (.value v) []

def foldAll (env : Name → Option β) (f : Sym → List β → β) : List Ty → List β
  | [] => []
  | τ :: τs => τ.fold env f :: foldAll env f τs

def foldParams (env : Name → Option β) (f : Sym → List β → β) : List (Mode × Ty) → List β
  | [] => []
  | (_, τ) :: ps => τ.fold env f :: foldParams env f ps

end

variable {env : Name → Option β} {f : Sym → List β → β}

theorem foldAll_eq : ∀ τs : List Ty, foldAll env f τs = τs.map (Ty.fold env f)
  | [] => rfl
  | _ :: τs => by simp [foldAll, foldAll_eq τs]

theorem foldParams_eq : ∀ ps : List (Mode × Ty),
    foldParams env f ps = (ps.map Prod.snd).map (Ty.fold env f)
  | [] => rfl
  | (_, _) :: ps => by simp [foldParams, foldParams_eq ps]

/-- A type that isn't a parameter folds to what its arguments give its symbol. -/
theorem fold_eq (τ : Ty) (h : ∀ x, τ = .param x → env x = none) :
    τ.fold env f = f τ.sym (τ.inner.map (Ty.fold env f)) := by
  cases τ
  case param x => simp [Ty.fold, Ty.sym, Ty.inner, h x rfl]
  all_goals simp [Ty.fold, Ty.sym, Ty.inner, foldAll_eq, foldParams_eq]

/-- The same, with nothing given to parameters. -/
theorem fold_none (τ : Ty) : τ.fold (fun _ => none) f = f τ.sym (τ.inner.map (Ty.fold (fun _ => none) f)) :=
  fold_eq τ fun _ _ => rfl

theorem sym_subst (s : TySubst) {τ : Ty} (h : ∀ x, τ ≠ .param x) :
    (τ.substTys s).sym = τ.sym ∧ (τ.substTys s).inner = τ.inner.map (Ty.substTys s) := by
  cases τ
  case param x => exact absurd rfl (h x)
  all_goals simp [Ty.substTys, Ty.sym, Ty.inner, substTyList_eq_map, substParamTys_eq_map]

/-- **An instance folds as its type does, with each parameter given what its argument folds to.** -/
theorem fold_subst (s : TySubst) (τ : Ty) : (τ.substTys s).fold (fun _ => none) f =
    τ.fold (fun x => (s.lookup x).map (Ty.fold (fun _ => none) f)) f := by
  induction τ using Ty.byArgs with
  | h τ ih =>
    by_cases hp : ∃ x, τ = .param x
    · obtain ⟨x, rfl⟩ := hp
      simp only [Ty.substTys, Ty.fold]
      cases s.lookup x <;> rfl
    · have hn : ∀ x, τ ≠ .param x := fun x h => hp ⟨x, h⟩
      rw [fold_none, (sym_subst s hn).1, (sym_subst s hn).2, fold_eq τ fun x h => absurd h (hn x),
        List.map_map]
      exact congrArg _ (List.map_congr_left fun σ hσ => ih σ hσ)

end

/-- The symbols that a type is written with. -/
def _root_.Stilt.Ty.syms : Ty → List Sym := Ty.fold (fun _ => none) fun s rs => s :: rs.flatten

theorem syms_eq (τ : Ty) : τ.syms = τ.sym :: τ.inner.flatMap Ty.syms := by
  unfold Ty.syms
  rw [fold_none, List.flatMap_def]

theorem sym_mem (τ : Ty) : τ.sym ∈ τ.syms := by rw [syms_eq]; simp

theorem syms_arg {τ σ : Ty} (h : σ ∈ τ.inner) : ∀ s ∈ σ.syms, s ∈ τ.syms := fun s hs => by
  rw [syms_eq τ]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨σ, h, hs⟩)

/-- An instance has the symbols of its type and of its arguments. -/
theorem syms_subst {s : TySubst} {τ : Ty} : ∀ c ∈ (τ.substTys s).syms,
    c ∈ τ.syms ∨ ∃ x σ, s.lookup x = some σ ∧ c ∈ σ.syms := by
  induction τ using Ty.byArgs with
  | h τ ih =>
    intro c hc
    by_cases hp : ∃ x, τ = .param x
    · obtain ⟨x, rfl⟩ := hp
      simp only [Ty.substTys] at hc
      cases h : s.lookup x with
      | none => rw [h] at hc; exact .inl hc
      | some σ => rw [h] at hc; exact .inr ⟨x, σ, h, hc⟩
    · obtain ⟨hs, ha⟩ := sym_subst s fun x h => hp ⟨x, h⟩
      rw [syms_eq, hs, ha] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .inl (sym_mem τ)
      · obtain ⟨ρ, hρ, hc⟩ := List.mem_flatMap.1 hc
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hρ
        exact (ih σ hσ c hc).imp_left (syms_arg hσ c)

end Stilt.Staging
