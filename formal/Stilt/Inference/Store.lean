import Stilt.Inference.Shape

/-!
# What inference knows

Inference gives each type that a body leaves open an **unknown**, a type parameter that no
declaration writes. A store holds what it knows of them: those still open, each with the kind of
types it takes, and those decided, each with its type (types.inferred-per-body). This file gives
the two steps that change a store, deciding an unknown and narrowing its kind, and what each adds
to the instantiations that agree with it (`Store.sat_bind` and `Store.sat_narrow`).

An unknown that a number literal introduced takes number types alone (`Kind`,
numbers.integer-literals and numbers.float-literals).
-/

namespace Stilt.Inference

/-- What an unknown may stand for: any type, or a number type, for the type of an integer literal,
or a float type, for the type of a float literal (numbers.integer-literals and
numbers.float-literals). -/
inductive Kind where
  | any | int | float
  deriving DecidableEq, Repr

/-- Whether an unknown of a kind may be a type. -/
def Kind.takes : Kind → Ty → Bool
  | .any, _ => true
  | .int, .int _ | .int, .float _ | .float, .float _ => true
  | _, _ => false

/-- The kind of two unknowns made one: the narrower one's. -/
def Kind.meet : Kind → Kind → Kind
  | .any, k | k, .any => k
  | .float, _ | _, .float => .float
  | .int, .int => .int

theorem Kind.meet_takes (k l : Kind) (τ : Ty) :
    (k.meet l).takes τ = true ↔ k.takes τ = true ∧ l.takes τ = true := by
  cases k <;> cases l <;> cases τ <;> simp [Kind.meet, Kind.takes]

/-- What inference knows of the unknowns: those still open, each with its kind, and those
decided, each with its type. -/
structure Store where
  opened : List (Name × Kind)
  solved : TySubst

namespace Store

/-- An instantiation that agrees with everything the store knows. -/
structure Sat (S : Store) (ρ : TySubst) : Prop where
  kinds : ∀ p ∈ S.opened, p.2.takes ((Ty.param p.1).substTys ρ) = true
  types : ∀ p ∈ S.solved, (Ty.param p.1).substTys ρ = p.2.substTys ρ

/-- The decided unknowns. -/
def decided (S : Store) : List Name := S.solved.map Prod.fst

/-- The unknowns, open and decided. -/
def names (S : Store) : List Name := S.opened.map Prod.fst ++ S.decided

/-- An instantiation of the store's unknowns alone. -/
def Covers (S : Store) (ρ : TySubst) : Prop := ∀ x, x ∉ S.names → ρ.lookup x = none

/-- A type in which no decided unknown is left. -/
def Fresh (S : Store) (τ : Ty) : Prop := ∀ x ∈ τ.params, x ∉ S.decided

/-- Each unknown is open once or decided, and what is decided names no decided unknown. -/
structure Ok (S : Store) : Prop where
  nodup : (S.opened.map Prod.fst).Nodup
  apart : ∀ x ∈ S.opened.map Prod.fst, x ∉ S.decided
  once : S.decided.Nodup
  images : ∀ p ∈ S.solved, S.Fresh p.2

/-- Every name in a decided type has the property `P`. -/
def All (S : Store) (P : Name → Prop) : Prop := ∀ p ∈ S.solved, ∀ x ∈ p.2.params, P x

/-- Decides the open unknown `x` as `t`. -/
def bind (S : Store) (x : Name) (t : Ty) : Store :=
  ⟨S.opened.filter (·.1 != x), (x, t) :: S.solved.then [(x, t)]⟩

/-- Gives the open unknown `y` the kind `k`. -/
def narrow (S : Store) (y : Name) (k : Kind) : Store :=
  { S with opened := S.opened.map fun p => if p.1 = y then (y, k) else p }

end Store

theorem mem_of_lookup_kind {l : List (Name × Kind)} {x : Name} {k : Kind}
    (h : l.lookup x = some k) : (x, k) ∈ l := mem_of_lookup h

theorem lookup_none {β : Type} {l : List (Name × β)} {x : Name} (h : l.lookup x = none) :
    x ∉ l.map Prod.fst := by
  intro hx
  obtain ⟨⟨y, b⟩, hp, rfl⟩ := List.mem_map.1 hx
  have := List.lookup_eq_none_iff.1 h _ hp
  simp at this

theorem lookup_none_of {β : Type} {l : List (Name × β)} {x : Name} (h : x ∉ l.map Prod.fst) :
    l.lookup x = none :=
  List.lookup_eq_none_iff.2 fun p hp => by
    simp only [bne, Bool.not_eq_true']
    exact beq_false_of_ne fun e => h (List.mem_map.2 ⟨p, hp, e.symm⟩)

theorem nodup_kind {l : List (Name × Kind)} (h : (l.map Prod.fst).Nodup) {x : Name} {k l' : Kind}
    (h₁ : (x, k) ∈ l) (h₂ : (x, l') ∈ l) : k = l' := by
  induction l with
  | nil => cases h₁
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 h₁ with rfl | h₃
    · rcases List.mem_cons.1 h₂ with h₄ | h₄
      · exact (Prod.mk.inj h₄).2.symm
      · exact absurd (List.mem_map.2 ⟨_, h₄, rfl⟩) h.1
    · rcases List.mem_cons.1 h₂ with rfl | h₄
      · exact absurd (List.mem_map.2 ⟨_, h₃, rfl⟩) h.1
      · exact ih h.2 h₃ h₄

theorem param_single (x y : Name) (t : Ty) :
    (Ty.param y).substTys [(x, t)] = if y = x then t else .param y := by
  by_cases h : y = x
  · subst h; simp [Ty.substTys]
  · simp [Ty.substTys, List.lookup_cons, beq_false_of_ne h, h]

/-- Replacing `x` by what an instantiation gives it anyway changes no instance. -/
theorem subst_single {ρ : TySubst} {x : Name} {t : Ty}
    (h : (Ty.param x).substTys ρ = t.substTys ρ) (τ : Ty) :
    (τ.substTys [(x, t)]).substTys ρ = τ.substTys ρ :=
  Ty.subst_subst τ fun y _ => by
    rw [param_single]
    split
    · rename_i e; rw [e, h]
    · rfl

theorem fresh_single {S : Store} {x : Name} {t τ : Ty} (hx : x ∉ t.params) (ht : S.Fresh t)
    (hτ : S.Fresh τ) : ∀ y ∈ (τ.substTys [(x, t)]).params, y ≠ x ∧ y ∉ S.decided := by
  intro y hy
  obtain ⟨u, hu, hy⟩ := (Ty.mem_params_subst τ).1 hy
  rw [param_single] at hy
  split at hy
  · exact ⟨fun e => hx (e ▸ hy), ht y hy⟩
  · rename_i hne
    obtain rfl : y = u := by simpa [Ty.params] using hy
    exact ⟨hne, hτ y hu⟩

namespace Store

variable {S : Store} {x : Name} {t : Ty}

theorem decided_bind : (S.bind x t).decided = x :: S.decided := by
  simp [decided, bind, TySubst.then, Function.comp_def]

theorem mem_opened_bind {p : Name × Kind} : p ∈ (S.bind x t).opened ↔ p ∈ S.opened ∧ p.1 ≠ x := by
  simp [bind, List.mem_filter]

theorem Ok.bind (h : S.Ok) (hd : x ∉ S.decided) (hx : x ∉ t.params) (ht : S.Fresh t) :
    (S.bind x t).Ok where
  once := by rw [decided_bind]; exact List.nodup_cons.2 ⟨hd, h.once⟩
  nodup := (h.nodup.sublist ((List.filter_sublist).map _))
  apart y hy := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hp, hne⟩ := mem_opened_bind.1 hp
    rw [decided_bind]
    simp only [List.mem_cons, not_or]
    exact ⟨hne, h.apart _ (List.mem_map_of_mem hp)⟩
  images p hp := by
    intro y hy
    rw [decided_bind]
    simp only [List.mem_cons, not_or]
    simp only [Store.bind, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨fun e => hx (e ▸ hy), ht y hy⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact fresh_single hx ht (h.images q hq) y hy

theorem names_bind {k : Kind} (hx : (x, k) ∈ S.opened) (y : Name) :
    y ∈ (S.bind x t).names ↔ y ∈ S.names := by
  simp only [names, List.mem_append, decided_bind, List.mem_cons, List.mem_map, mem_opened_bind]
  constructor
  · rintro (⟨p, ⟨hp, -⟩, rfl⟩ | rfl | hy)
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inl ⟨_, hx, rfl⟩
    · exact .inr hy
  · rintro (⟨p, hp, rfl⟩ | hy)
    · by_cases e : p.1 = x
      · exact .inr (.inl e)
      · exact .inl ⟨p, ⟨hp, e⟩, rfl⟩
    · exact .inr (.inr hy)

theorem All.bind {P : Name → Prop} (h : S.All P) (ht : ∀ y ∈ t.params, P y) :
    (S.bind x t).All P := by
  intro p hp y hy
  simp only [Store.bind, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ht y hy
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨u, hu, hy⟩ := (Ty.mem_params_subst q.2).1 hy
    rw [param_single] at hy
    split at hy
    · exact ht y hy
    · obtain rfl : y = u := by simpa [Ty.params] using hy
      exact h q hq y hu

/-- What deciding `x` as `t` adds is that `x` stands for `t`, when `t` has the kind of `x`. -/
theorem sat_bind {k : Kind} (h : S.Ok) (hx : (x, k) ∈ S.opened) {ρ : TySubst}
    (hk : k.takes (t.substTys ρ) = true) :
    (S.bind x t).Sat ρ ↔ S.Sat ρ ∧ (Ty.param x).substTys ρ = t.substTys ρ := by
  constructor
  · intro hs
    have he : (Ty.param x).substTys ρ = t.substTys ρ := hs.types (x, t) (.head _)
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, he⟩
    · by_cases e : p.1 = x
      · obtain ⟨y, l⟩ := p
        obtain rfl : y = x := e
        rw [nodup_kind h.nodup hp hx]
        simp only [he]; exact hk
      · exact hs.kinds p (mem_opened_bind.2 ⟨hp, e⟩)
    · have := hs.types (p.1, p.2.substTys [(x, t)]) (.tail _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      simp only at this
      rw [this, subst_single he]
  · rintro ⟨hs, he⟩
    refine ⟨fun p hp => hs.kinds p (mem_opened_bind.1 hp).1, fun p hp => ?_⟩
    simp only [Store.bind, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simp only [Prod.map, id]
      rw [subst_single he]
      exact hs.types q hq

theorem keys_narrow (S : Store) (y : Name) (k : Kind) :
    (S.narrow y k).opened.map Prod.fst = S.opened.map Prod.fst := by
  simp only [narrow, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  split
  · rename_i e; exact e.symm
  · rfl

theorem Ok.narrow (h : S.Ok) (y : Name) (k : Kind) : (S.narrow y k).Ok where
  once := h.once
  nodup := by rw [keys_narrow]; exact h.nodup
  apart := by rw [keys_narrow]; exact h.apart
  images := h.images

theorem names_narrow (y : Name) (k : Kind) : (S.narrow y k).names = S.names := by
  simp only [names, keys_narrow]; rfl

theorem mem_narrow {y z : Name} {k l : Kind} (hne : z ≠ y) :
    (z, l) ∈ (S.narrow y k).opened ↔ (z, l) ∈ S.opened := by
  simp only [narrow, List.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩
    split at he
    · exact absurd (Prod.mk.inj he).1.symm hne
    · exact he ▸ hp
  · intro hp
    exact ⟨_, hp, by simp [hne]⟩

/-- What an unknown of a narrower kind can be, it could be before. -/
theorem sat_narrow {y : Name} {k l : Kind} (h : S.Ok) (hy : (y, l) ∈ S.opened) {ρ : TySubst} :
    (S.narrow y (k.meet l)).Sat ρ ↔ S.Sat ρ ∧ k.takes ((Ty.param y).substTys ρ) = true := by
  constructor
  · intro hs
    have hk := (Kind.meet_takes k l _).1 (hs.kinds (y, k.meet l) (List.mem_map.2 ⟨_, hy, by simp⟩))
    refine ⟨⟨fun ⟨z, m⟩ hp => ?_, hs.types⟩, hk.1⟩
    by_cases e : z = y
    · subst e; rw [nodup_kind h.nodup hp hy]; exact hk.2
    · exact hs.kinds (z, m) ((mem_narrow e).2 hp)
  · rintro ⟨hs, hk⟩
    refine ⟨fun p hp => ?_, hs.types⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    split
    · exact (Kind.meet_takes k l _).2 ⟨hk, hs.kinds (y, l) hy⟩
    · exact hs.kinds q hq

theorem length_bind {k : Kind} (hx : (x, k) ∈ S.opened) :
    (S.bind x t).opened.length < S.opened.length := by
  refine List.length_filter_lt_length_iff_exists.2 ⟨_, hx, by simp⟩

end Store

end Stilt.Inference
