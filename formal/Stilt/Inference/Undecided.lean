import Stilt.Inference.Sound

/-!
# What a body leaves undecided

What inference does at the end of a body with the unknowns that are still open: a literal's takes
its default type (numbers.literal-defaults), and any other is undecided (types.undecided-types),
an error at the first of the expressions whose types it became (types.undecided-type-location).
-/

namespace Stilt.Inference

/-- The type of a literal that nothing else decides (numbers.literal-defaults). An unknown that no
literal introduced has none, and the type here is one of many. -/
def Kind.default : Kind → Ty
  | .any => .unit
  | .int => .i64
  | .float => .float .f64

/-- The instantiation that gives each open unknown `x` of kind `k` the type `g x k`, and each
decided one its type at those. -/
def Store.close (S : Store) (g : Name → Kind → Ty) : TySubst :=
  let s := S.opened.map fun p => (p.1, g p.1 p.2)
  s ++ S.solved.then s

theorem lookup_opened {l : List (Name × Kind)} (h : (l.map Prod.fst).Nodup) (g : Name → Kind → Ty)
    {x : Name} {k : Kind} (hx : (x, k) ∈ l) : (l.map fun p => (p.1, g p.1 p.2)).lookup x = some (g x k) := by
  induction l with
  | nil => cases hx
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have : x ≠ p.1 := fun e => h.1 (e ▸ List.mem_map_of_mem hx)
      simp [List.lookup_cons, beq_false_of_ne this, ih h.2 hx]

theorem lookup_closed {l : List (Name × Kind)} (g : Name → Kind → Ty) {x : Name}
    (hx : x ∉ l.map Prod.fst) : (l.map fun p => (p.1, g p.1 p.2)).lookup x = none :=
  lookup_none_of (by simpa [Function.comp_def] using hx)

/-- An open unknown is given its type. -/
theorem Store.close_open {S : Store} (h : S.Ok) (g : Name → Kind → Ty) {x : Name} {k : Kind}
    (hx : (x, k) ∈ S.opened) : (Ty.param x).substTys (S.close g) = g x k := by
  simp [Ty.substTys, Store.close, List.lookup_append, lookup_opened h.nodup g hx]

/-- What is no unknown of the store is left as it is. -/
theorem Store.close_covers (S : Store) (g : Name → Kind → Ty) : S.Covers (S.close g) := fun x hx => by
  simp only [Store.names, List.mem_append, not_or] at hx
  rw [Store.close, List.lookup_append, lookup_closed g hx.1,
    lookup_none_of (by simpa [TySubst.then, Function.comp_def, Store.decided] using hx.2)]
  rfl

/-- A type without decided unknowns is given the types of its open ones alone. -/
theorem Store.close_fresh {S : Store} (g : Name → Kind → Ty) {τ : Ty} (hτ : S.Fresh τ) :
    τ.substTys (S.close g) = τ.substTys (S.opened.map fun p => (p.1, g p.1 p.2)) :=
  Ty.subst_congr τ fun x hx => by
    have : (S.solved.then (S.opened.map fun p => (p.1, g p.1 p.2))).lookup x = none :=
      lookup_none_of (by simpa [TySubst.then, Function.comp_def, Store.decided] using hτ x hx)
    simp [Ty.substTys, Store.close, List.lookup_append, this]

theorem lookup_mem {β : Type} {l : List (Name × β)} (h : (l.map Prod.fst).Nodup) {p : Name × β}
    (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => cases hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨x, b⟩ := p
    obtain ⟨y, c⟩ := q
    rcases List.mem_cons.1 hp with he | hp
    · cases he; simp
    · have : x ≠ y := fun e => h.1 (List.mem_map.2 ⟨_, hp, e⟩)
      simp [List.lookup_cons, beq_false_of_ne this, ih h.2 hp]

/-- Any types for the open unknowns, each of its kind, agree with all that inference knows. So what
inference leaves open, the body leaves open. -/
theorem Store.close_sat {S : Store} (h : S.Ok) {g : Name → Kind → Ty}
    (hg : ∀ x k, (x, k) ∈ S.opened → k.takes (g x k) = true) : S.Sat (S.close g) where
  kinds p hp := by rw [Store.close_open h g (k := p.2) hp]; exact hg _ _ hp
  types p hp := by
    rw [Store.close_fresh g (h.images p hp)]
    have hno : p.1 ∉ S.opened.map Prod.fst := fun h' => h.apart _ h' (List.mem_map_of_mem hp)
    simp [Ty.substTys, Store.close, List.lookup_append, lookup_closed g hno, TySubst.then,
      lookup_map_snd, lookup_mem h.once hp]

/-! ## Defaults -/

/-- The instantiation that a body ends with: each literal whose type is still open takes its
default. -/
def St.final (S : St) : TySubst := S.store.close fun _ k => k.default

/-- A literal whose type is still open at the end of its body becomes an `i64`, or an `f64` for a
float literal, and that agrees with all that the body decides (numbers.literal-defaults). -/
theorem St.final_defaults {S : St} (h : S.Ok) : S.store.Sat S.final ∧
    (∀ x, (x, Kind.int) ∈ S.store.opened → (Ty.param x).substTys S.final = .i64) ∧
    ∀ x, (x, Kind.float) ∈ S.store.opened → (Ty.param x).substTys S.final = .float .f64 :=
  ⟨Store.close_sat h.store fun _ k _ => by cases k <;> rfl, fun _ hx => Store.close_open h.store _ hx,
    fun _ hx => Store.close_open h.store _ hx⟩

/-- The body leaves no choice but the types of literals: when no unknown is undecided, two
instantiations that agree with it and give each literal the same type are one, on every type that
inference gives. -/
theorem Store.decided_unique {S : Store} {ρ ρ' : TySubst} (h : S.Sat ρ) (h' : S.Sat ρ')
    (hk : ∀ p ∈ S.opened, (Ty.param p.1).substTys ρ = (Ty.param p.1).substTys ρ') {τ : Ty}
    (hτ : ∀ x ∈ (τ.substTys S.solved).params, x ∈ S.opened.map Prod.fst) :
    τ.substTys ρ = τ.substTys ρ' := by
  rw [← h.resolve, ← h'.resolve]
  refine Ty.subst_congr _ fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hτ x hx)
  exact hk p hp

/-! ## Undecided types -/

/-- The unknowns that inference made one with the open unknown `x`, `x` among them, each with the
position of the expression that introduced it. -/
def St.became (S : St) (x : Name) : List (Name × Nat) :=
  S.origins.filter fun p => (Ty.param p.1).substTys S.store.solved = .param x

/-- The unknowns that are neither decided nor a literal's. -/
def St.open (S : St) : List Name := (S.store.opened.filter (·.2 = .any)).map Prod.fst

/-- Where the error of an undecided unknown is: at the first of the expressions that introduced the
types that it is one with (types.undecided-type-location). -/
def St.place (S : St) (x : Name) : Nat := ((S.became x).map Prod.snd).min?.getD 0

/-- The errors at the end of a body, one at each expression that introduced an undecided type,
however many it introduced (types.undecided-types and types.undecided-type-location). -/
def St.undecided (S : St) : List Nat := (S.open.reverse.map S.place).eraseDups

/-- An unknown is undecided exactly when the body leaves it so: whatever type is chosen for it,
some instantiation that agrees with the body gives it that type (types.undecided-types). -/
theorem St.open_iff {S : St} (h : S.Ok) {x : Name} (hx : x ∈ S.store.opened.map Prod.fst) :
    x ∈ S.open ↔ ∀ τ : Ty, ∃ ρ, S.store.Sat ρ ∧ (Ty.param x).substTys ρ = τ := by
  obtain ⟨⟨x, k⟩, hk, rfl⟩ := List.mem_map.1 hx
  simp only [St.open, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y, _⟩, ⟨hy, rfl⟩, rfl⟩ τ
    refine ⟨S.store.close fun z l => if z = y then τ else l.default, Store.close_sat h.store ?_, ?_⟩
    · intro z l hz
      split
      · rename_i e; subst e; rw [nodup_kind h.store.nodup hz hy]; rfl
      · cases l <;> rfl
    · rw [Store.close_open h.store _ hy]; simp
  · intro hall
    obtain ⟨ρ, hs, he⟩ := hall .bool
    have := hs.kinds _ hk
    simp only at he this
    rw [he] at this
    cases k <;> simp only [Kind.takes, reduceCtorEq] at this
    exact ⟨_, ⟨hk, rfl⟩, rfl⟩

/-- The unknowns that became `x` are those whose type is the type of `x` in every instantiation
that agrees with the body: inference makes no two types one that the body doesn't
(types.undecided-type-location).

Missing from types.undecided-type-location: the place of a type that a pattern introduces. The
calculus's patterns have no positions, so its error is where the type matched was introduced. -/
theorem St.became_iff {S : St} (h : S.Ok) {x y : Name} {p : Nat} (hx : x ∈ S.open) :
    (y, p) ∈ S.became x ↔ (y, p) ∈ S.origins ∧
      ∀ ρ, S.store.Sat ρ → (Ty.param y).substTys ρ = (Ty.param x).substTys ρ := by
  obtain ⟨⟨x, _⟩, hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨hx, hk⟩ := List.mem_filter.1 hx'
  obtain rfl := of_decide_eq_true hk
  simp only [St.became, List.mem_filter, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun he ρ hs => by rw [← hs.resolve (.param y), he], fun hall => ?_⟩
  let g : Name → Kind → Ty := fun z k => if k = .any then .param z else k.default
  have hs : S.store.Sat (S.store.close g) := Store.close_sat h.store fun z k _ => by cases k <;> rfl
  have he := hall _ hs
  rw [← hs.resolve (.param y), Store.close_open h.store g hx] at he
  have hf := h.store.fresh (.param y)
  generalize (Ty.param y).substTys S.store.solved = τ at he hf ⊢
  by_cases hb : ∃ z, τ = .param z
  · obtain ⟨z, rfl⟩ := hb
    by_cases hz : z ∈ S.store.opened.map Prod.fst
    · obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hz
      rw [Store.close_open h.store g hzk] at he
      cases k <;> simp [g, Kind.default] at he
      rw [he]
    · rw [Store.close_fresh g hf] at he
      simpa [Ty.substTys, lookup_closed g hz, g] using he
  · have := Ty.Built.subst (τ := τ) (fun T hT => hb ⟨T, hT⟩) (S.store.close g) x
    exact absurd (by simpa [g] using he) this

/-- The place of the error is where one of the types that `x` is one with was introduced, and none
of them was introduced before it. -/
theorem St.place_first {S : St} {x : Name} (h : S.became x ≠ []) :
    (∃ y, (y, S.place x) ∈ S.became x) ∧ ∀ p ∈ S.became x, S.place x ≤ p.2 := by
  unfold St.place
  cases hm : ((S.became x).map Prod.snd).min? with
  | none => simp [List.min?_eq_none_iff] at hm; exact absurd hm h
  | some n =>
    obtain ⟨hn, hle⟩ := List.min?_eq_some_iff.1 hm
    obtain ⟨⟨y, _⟩, hy, rfl⟩ := List.mem_map.1 hn
    exact ⟨⟨y, hy⟩, fun p hp => hle _ (List.mem_map_of_mem hp)⟩

end Stilt.Inference
