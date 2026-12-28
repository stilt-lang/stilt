import Stilt.Inference.Store

/-!
# Unification

Inference makes two types equal by deciding unknowns (types.inferred-per-body). This file states
the algorithm on the types of the calculus and proves what it answers: `unify` keeps exactly the
instantiations that make the two types one (`unify_spec`), so what it decides is decided in every
typing, and when it fails there is no such instantiation. It always ends: it recurses on the
number of open unknowns, and between two decisions on the weight of the types that are left.

Rows are compared as they are. No row holds an unknown, since inference of effects is another
part of the checker (effects.inference), which this model takes as done.
-/

namespace Stilt.Inference

/-- Types that must be equal, two by two. -/
abbrev Eqs := List (Ty × Ty)

/-- An instantiation that makes every pair one type. -/
def Eqs.Hold (W : Eqs) (ρ : TySubst) : Prop := ∀ p ∈ W, p.1.substTys ρ = p.2.substTys ρ

namespace Store

/-- Decides the open unknown `x`, of kind `k`, as `t`, another type. It fails where `t` holds `x`,
since no type contains itself (types.infinite-types), and where `x` can't be `t`. -/
def settle (S : Store) (x : Name) (k : Kind) (t : Ty) : Option Store :=
  match t with
  | .param y =>
    match S.opened.lookup y with
    | some l => some ((S.narrow y (k.meet l)).bind x t)
    | none => if k = .any then some (S.bind x t) else none
  | t => if x ∈ t.params ∨ k.takes t = false then none else some (S.bind x t)

/-- The open unknown that a type is, with its kind. -/
def openAt (S : Store) : Ty → Option (Name × Kind)
  | .param x => (S.opened.lookup x).map (x, ·)
  | _ => none

end Store

instance : DecidableEq Row := fun a b =>
  if h : Row.beq a b then isTrue (Row.eq_of_beq a h)
  else isFalse fun e => h (e ▸ Row.beq_refl a)

/-- The pairs of parts that must be one for two types to be, when their constructors are one. -/
def parts (a b : Ty) : Option Eqs :=
  if a.shape = b.shape then some (a.kids.zip b.kids) else none

/-- The pairs with `x` replaced by `t`. -/
def Eqs.replace (W : Eqs) (x : Name) (t : Ty) : Eqs :=
  W.map fun p => (p.1.substTys [(x, t)], p.2.substTys [(x, t)])

/-- The weight of the types that are left to compare. -/
def Eqs.weigh : Eqs → Nat
  | [] => 0
  | p :: W => p.1.weight + p.2.weight + weigh W

/-- Compares pairs until an unknown is decided, and goes on with `next` then. Each step takes one
unit of the fuel, which the weight of the pairs bounds. -/
def run (next : Eqs → Store → Option Store) : Nat → Eqs → Store → Option Store
  | _, [], S => some S
  | 0, _ :: _, _ => none
  | n + 1, (a, b) :: W, S =>
    if a = b then run next n W S
    else match S.openAt a, S.openAt b with
      | some (x, k), _ => (S.settle x k b).bind (next (Eqs.replace W x b))
      | none, some (y, l) => (S.settle y l a).bind (next (Eqs.replace W y a))
      | none, none => match parts a b with
        | some Q => run next n (Q ++ W) S
        | none => none

/-- Compares pairs with at most as many unknowns left to decide as the first argument says. -/
def solve : Nat → Eqs → Store → Option Store
  | 0, W, S => run (fun _ _ => none) W.weigh W S
  | u + 1, W, S => run (solve u) W.weigh W S

/-- Makes two types one, if any types of the unknowns do (types.mismatch). -/
def unify (S : Store) (a b : Ty) : Option Store :=
  solve S.opened.length [(a.substTys S.solved, b.substTys S.solved)] S

/-! ## What it answers -/

/-- What an answer says of the instantiations that make the pairs one. -/
def Answers (S : Store) (W : Eqs) : Option Store → Prop
  | some S' => S'.Ok ∧ (∀ x, x ∈ S'.names ↔ x ∈ S.names) ∧
      (∀ P : Name → Prop, S.All P → (∀ p ∈ W, ∀ x ∈ p.1.params ++ p.2.params, P x) → S'.All P) ∧
      ∀ ρ, S'.Sat ρ ↔ S.Sat ρ ∧ W.Hold ρ
  | none => ∀ ρ, S.Covers ρ → S.Sat ρ → ¬ W.Hold ρ

/-- A type that is no open unknown keeps its constructor in an instance of the store's unknowns. -/
theorem shape_subst {S : Store} {a : Ty} {ρ : TySubst} (hS : S.Covers ρ) (ha : S.Fresh a)
    (ho : S.openAt a = none) : (a.substTys ρ).shape = a.shape := by
  by_cases h : ∃ T, a = .param T
  · obtain ⟨T, rfl⟩ := h
    have h₁ : T ∉ S.opened.map Prod.fst := lookup_none (by simpa [Store.openAt] using ho)
    have h₂ : T ∉ S.decided := ha T (by simp [Ty.params])
    simp [Ty.substTys, hS T (by simp [Store.names, h₁, h₂])]
  · exact Ty.shape_subst (fun T hT => h ⟨T, hT⟩) ρ

theorem hold_zip {ρ : TySubst} : ∀ {as bs : List Ty}, as.length = bs.length →
    (Eqs.Hold (as.zip bs) ρ ↔ as.map (Ty.substTys ρ) = bs.map (Ty.substTys ρ))
  | [], [], _ => by simp [Eqs.Hold]
  | a :: as, b :: bs, h => by
    have := hold_zip (ρ := ρ) (as := as) (bs := bs) (by simpa using h)
    simp only [Eqs.Hold, List.zip_cons_cons, List.forall_mem_cons, List.map_cons, List.cons.injEq]
    exact and_congr_right fun _ => this

theorem hold_append {W V : Eqs} {ρ : TySubst} : (W ++ V : Eqs).Hold ρ ↔ W.Hold ρ ∧ V.Hold ρ := by
  simp [Eqs.Hold, or_imp, forall_and]

/-- Two types of one constructor are one in an instance when their parts are. -/
theorem parts_hold {a b : Ty} {Q : Eqs} (h : parts a b = some Q) (ρ : TySubst) :
    a.substTys ρ = b.substTys ρ ↔ Q.Hold ρ := by
  unfold parts at h
  split at h <;> cases h
  rename_i hs
  rw [hold_zip (Ty.kids_length hs)]
  by_cases ha : ∃ T, a = .param T
  · obtain ⟨T, rfl⟩ := ha
    obtain rfl := Ty.shape_param hs.symm
    simp
  · have ha : a.Built := fun T hT => ha ⟨T, hT⟩
    have hb : b.Built := fun T hT => by subst hT; exact ha T (Ty.shape_param hs)
    rw [← Ty.kids_subst ha, ← Ty.kids_subst hb]
    exact ⟨fun e => by rw [e], fun e =>
      Ty.eq_of_shape (by rw [Ty.shape_subst ha, Ty.shape_subst hb, hs]) e⟩

theorem weigh_append (W V : Eqs) : (W ++ V : Eqs).weigh = W.weigh + V.weigh := by
  induction W with
  | nil => simp [Eqs.weigh]
  | cons p W ih => simp only [List.cons_append, Eqs.weigh, ih]; omega

theorem weigh_zip : ∀ {as bs : List Ty}, as.length = bs.length →
    Eqs.weigh (as.zip bs) = tysWeight as + tysWeight bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, Eqs.weigh, tysWeight, weigh_zip (Nat.succ.inj h)]; omega

theorem weigh_parts {a b : Ty} {Q : Eqs} (h : parts a b = some Q) :
    Q.weigh < a.weight + b.weight := by
  unfold parts at h
  split at h <;> cases h
  rename_i hs
  rw [weigh_zip (Ty.kids_length hs), a.weight_kids, b.weight_kids]; omega

theorem params_parts {a b : Ty} {Q : Eqs} (h : parts a b = some Q) :
    ∀ p ∈ Q, ∀ x ∈ p.1.params ++ p.2.params, x ∈ a.params ++ b.params := by
  unfold parts at h
  split at h <;> cases h
  intro p hp x hx
  have hp := List.of_mem_zip hp
  have hk : ∀ {c κ : Ty}, κ ∈ c.kids → x ∈ κ.params → x ∈ c.params := by
    intro c κ hκ hx
    rw [Ty.params_kids fun T hT => by subst hT; simp [Ty.kids] at hκ]
    exact List.mem_flatMap.2 ⟨κ, hκ, hx⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (hk hp.1 hx)
  · exact List.mem_append_right _ (hk hp.2 hx)

/-- What an answer to `S.settle x k t` must be: a store with one open unknown less that knows in
addition that `x` is `t`, or the proof that it can't be. -/
theorem settle_spec {S : Store} (hS : S.Ok) {x : Name} {k : Kind} {t : Ty}
    (hx : (x, k) ∈ S.opened) (hne : t ≠ .param x) (ht : S.Fresh t) :
    Answers S [(.param x, t)] (S.settle x k t) ∧
      ∀ S', S.settle x k t = some S' → S'.opened.length < S.opened.length ∧
        S'.decided = x :: S.decided ∧ x ∉ t.params := by
  have hold : ∀ ρ, Eqs.Hold [(.param x, t)] ρ ↔ (Ty.param x).substTys ρ = t.substTys ρ := by
    simp [Eqs.Hold]
  have good : ∀ {S₁ : Store}, S₁.Ok → S₁.solved = S.solved → S₁.names = S.names →
      S₁.opened.length = S.opened.length → (∃ l, (x, l) ∈ S₁.opened) → x ∉ t.params →
      (∀ ρ, (S₁.bind x t).Sat ρ ↔ S.Sat ρ ∧ (Ty.param x).substTys ρ = t.substTys ρ) →
      Answers S [(.param x, t)] (some (S₁.bind x t)) ∧
        ((S₁.bind x t).opened.length < S.opened.length ∧
          (S₁.bind x t).decided = x :: S.decided ∧ x ∉ t.params) := by
    intro S₁ h₁ hs hn hl ⟨l, hx₁⟩ hocc hsat
    have hd : S₁.decided = S.decided := by simp [Store.decided, hs]
    refine ⟨⟨h₁.bind (h₁.apart x (List.mem_map_of_mem hx₁)) hocc fun y hy => hd ▸ ht y hy, fun y => ?_, fun P hP hW => ?_, fun ρ => ?_⟩,
      hl ▸ Store.length_bind hx₁, by rw [Store.decided_bind, hd], hocc⟩
    · rw [Store.names_bind hx₁, hn]
    · refine Store.All.bind (by simpa [Store.All, hs] using hP) fun y hy => ?_
      exact hW _ (.head _) y (List.mem_append_right _ hy)
    · rw [hsat, hold]
  by_cases hp : ∃ y, t = .param y
  · obtain ⟨y, rfl⟩ := hp
    have hyx : y ≠ x := fun e => hne (by rw [e])
    have hocc : x ∉ (Ty.param y).params := by simpa [Ty.params] using Ne.symm hyx
    simp only [Store.settle]
    split
    · rename_i l hl
      have hy := mem_of_lookup hl
      have := good (hS.narrow y (k.meet l)) rfl (Store.names_narrow _ _)
        (by simp [Store.narrow]) ⟨k, (Store.mem_narrow (Ne.symm hyx)).2 hx⟩ hocc fun ρ => ?_
      · exact ⟨this.1, fun S' h => by cases h; exact this.2⟩
      by_cases hk : k.takes ((Ty.param y).substTys ρ) = true
      · rw [Store.sat_bind (hS.narrow _ _) ((Store.mem_narrow (Ne.symm hyx)).2 hx) hk,
          Store.sat_narrow hS hy]
        simp [hk]
      · constructor
        · intro h
          have := (h.kinds (y, k.meet l) (Store.mem_opened_bind.2
            ⟨List.mem_map.2 ⟨_, hy, by simp⟩, hyx⟩))
          exact absurd ((Kind.meet_takes k l _).1 this).1 hk
        · rintro ⟨h, he⟩
          exact absurd (he ▸ h.kinds (x, k) hx) hk
    · rename_i hl
      split
      · rename_i hk
        have := good hS rfl rfl rfl ⟨k, hx⟩ hocc fun ρ =>
          Store.sat_bind hS hx (by simp [hk, Kind.takes])
        exact ⟨this.1, fun S' h => by cases h; exact this.2⟩
      · rename_i hk
        refine ⟨fun ρ hρ hs h => ?_, fun S' h => by cases h⟩
        have he := (hold ρ).1 h
        have h₁ := hs.kinds (x, k) hx
        have hnone := hρ y (by
          simp only [Store.names, List.mem_append, not_or]
          exact ⟨lookup_none hl, ht y (by simp [Ty.params])⟩)
        rw [he] at h₁
        simp only [Ty.substTys, hnone, Option.getD_none] at h₁
        cases k <;> simp_all [Kind.takes]
  · have hb : t.Built := fun T hT => hp ⟨T, hT⟩
    have hd : S.settle x k t = if x ∈ t.params ∨ k.takes t = false then none else some (S.bind x t) := by
      cases t <;> first | exact absurd rfl (hb _) | rfl
    have hk : ∀ ρ, k.takes (t.substTys ρ) = k.takes t := by
      intro ρ
      cases k <;> cases t <;> first | exact absurd rfl (hb _) | rfl
    rw [hd]
    split
    · rename_i h
      refine ⟨fun ρ _ hs hh => ?_, fun S' h => by cases h⟩
      have he := (hold ρ).1 hh
      rcases h with h | h
      · exact Ty.no_infinite h hb ρ he
      · have h₁ := hs.kinds (x, k) hx
        rw [he, hk, h] at h₁; cases h₁
    · rename_i h
      simp only [not_or, Bool.not_eq_false] at h
      have := good hS rfl rfl rfl ⟨k, hx⟩ h.1 fun ρ => Store.sat_bind hS hx (by rw [hk]; exact h.2)
      exact ⟨this.1, fun S' h => by cases h; exact this.2⟩

theorem openAt_some {S : Store} {a : Ty} {x : Name} {k : Kind} (h : S.openAt a = some (x, k)) :
    a = .param x ∧ (x, k) ∈ S.opened := by
  cases a <;> simp only [Store.openAt, reduceCtorEq, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨l, hl, rfl, rfl⟩ := h
  exact ⟨rfl, mem_of_lookup hl⟩

theorem hold_replace {W : Eqs} {x : Name} {t : Ty} {ρ : TySubst}
    (h : (Ty.param x).substTys ρ = t.substTys ρ) : (Eqs.replace W x t).Hold ρ ↔ W.Hold ρ := by
  constructor
  · intro hW p hp
    simpa [subst_single h] using hW _ (List.mem_map_of_mem hp)
  · intro hW p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa [subst_single h] using hW q hq

/-- Deciding an unknown and going on answers the pairs that were left. -/
theorem decide_spec {S : Store} (hS : S.Ok) {x : Name} {k : Kind} {t : Ty} {W : Eqs}
    (hx : (x, k) ∈ S.opened) (hne : t ≠ .param x) (ht : S.Fresh t)
    (hW : ∀ p ∈ W, S.Fresh p.1 ∧ S.Fresh p.2) {next : Eqs → Store → Option Store}
    (hn : ∀ S' : Store, S'.Ok → S'.opened.length < S.opened.length → ∀ V : Eqs,
      (∀ p ∈ V, S'.Fresh p.1 ∧ S'.Fresh p.2) → Answers S' V (next V S')) :
    Answers S ((.param x, t) :: W) ((S.settle x k t).bind (next (Eqs.replace W x t))) := by
  obtain ⟨h₁, h₂⟩ := settle_spec hS hx hne ht
  have hcons : ∀ ρ, Eqs.Hold ((.param x, t) :: W) ρ ↔
      Eqs.Hold [(.param x, t)] ρ ∧ W.Hold ρ := fun ρ => hold_append (W := [_])
  cases hs : S.settle x k t with
  | none =>
    rw [hs] at h₁
    exact fun ρ hρ hsat h => h₁ ρ hρ hsat ((hcons ρ).1 h).1
  | some S' =>
    rw [hs] at h₁
    obtain ⟨hlen, hdec, hocc⟩ := h₂ S' hs
    obtain ⟨hok, hnames, hall, hiff⟩ := h₁
    have hfresh : ∀ p ∈ Eqs.replace W x t, S'.Fresh p.1 ∧ S'.Fresh p.2 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      constructor <;> intro y hy <;> rw [hdec, List.mem_cons, not_or]
      · exact fresh_single hocc ht (hW q hq).1 y hy
      · exact fresh_single hocc ht (hW q hq).2 y hy
    have hrest := hn S' hok hlen _ hfresh
    have hone : ∀ {ρ}, Eqs.Hold [(.param x, t)] ρ → (Ty.param x).substTys ρ = t.substTys ρ :=
      fun h => h _ (.head _)
    simp only [Option.bind_some]
    cases hr : next (Eqs.replace W x t) S' with
    | none =>
      rw [hr] at hrest
      intro ρ hρ hsat h
      obtain ⟨h, hW'⟩ := (hcons ρ).1 h
      exact hrest ρ (fun y hy => hρ y fun hy' => hy ((hnames y).2 hy')) ((hiff ρ).2 ⟨hsat, h⟩)
        ((hold_replace (hone h)).2 hW')
    | some S'' =>
      rw [hr] at hrest
      obtain ⟨hok', hnames', hall', hiff'⟩ := hrest
      refine ⟨hok', fun y => (hnames' y).trans (hnames y), fun P hP hP' => hall' P (hall P hP
        fun p hp => hP' p (by simp only [List.mem_singleton] at hp; exact hp ▸ .head _)) ?_, fun ρ => ?_⟩
      · intro p hp y hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have key : ∀ τ : Ty, (∀ y ∈ τ.params, P y) → ∀ y ∈ (τ.substTys [(x, t)]).params, P y := by
          intro τ hτ y hy
          obtain ⟨u, hu, hy⟩ := (Ty.mem_params_subst τ).1 hy
          rw [param_single] at hy
          split at hy
          · exact hP' _ (.head _) y (List.mem_append_right _ hy)
          · obtain rfl : y = u := by simpa [Ty.params] using hy
            exact hτ y hu
        have hq' := hP' q (.tail _ hq)
        rcases List.mem_append.1 hy with hy | hy
        · exact key q.1 (fun y hy => hq' y (List.mem_append_left _ hy)) y hy
        · exact key q.2 (fun y hy => hq' y (List.mem_append_right _ hy)) y hy
      · rw [hiff', hiff, hcons, and_assoc]
        exact and_congr_right fun _ => and_congr_right fun h => hold_replace (hone h)

theorem run_spec {S : Store} (hS : S.Ok) {next : Eqs → Store → Option Store}
    (hn : ∀ S' : Store, S'.Ok → S'.opened.length < S.opened.length → ∀ V : Eqs,
      (∀ p ∈ V, S'.Fresh p.1 ∧ S'.Fresh p.2) → Answers S' V (next V S')) :
    ∀ (n : Nat) (W : Eqs), W.weigh ≤ n → (∀ p ∈ W, S.Fresh p.1 ∧ S.Fresh p.2) →
      Answers S W (run next n W S)
  | n, [], _, _ => by
    unfold run
    exact ⟨hS, fun _ => .rfl, fun _ h _ => h, fun _ => by simp [Eqs.Hold]⟩
  | 0, p :: W, hw, _ => by
    have := p.1.weight_kids; simp only [Eqs.weigh] at hw; omega
  | n + 1, (a, b) :: W, hw, hW => by
    have hcons : ∀ (V : Eqs) ρ, Eqs.Hold ((a, b) :: V) ρ ↔
        a.substTys ρ = b.substTys ρ ∧ V.Hold ρ := by simp [Eqs.Hold]
    have hab := hW _ (.head _)
    have hW' : ∀ p ∈ W, S.Fresh p.1 ∧ S.Fresh p.2 := fun p hp => hW p (.tail _ hp)
    have ha := a.weight_kids
    simp only [Eqs.weigh] at hw
    unfold run
    split
    · rename_i e
      subst e
      have := run_spec hS hn n W (by omega) hW'
      cases hr : run next n W S with
      | none => rw [hr] at this; exact fun ρ hρ hs h => this ρ hρ hs ((hcons W ρ).1 h).2
      | some S' =>
        rw [hr] at this
        exact ⟨this.1, this.2.1, fun P hP h => this.2.2.1 P hP fun p hp => h p (.tail _ hp),
          fun ρ => by rw [this.2.2.2, hcons]; simp⟩
    · rename_i hne
      split
      · rename_i x k ho
        obtain ⟨rfl, hx⟩ := openAt_some ho
        exact decide_spec hS hx (Ne.symm hne) hab.2 hW' hn
      · rename_i y l _ ho
        obtain ⟨rfl, hy⟩ := openAt_some ho
        have := decide_spec hS hy hne hab.1 hW' hn
        have hswap : ∀ ρ, Eqs.Hold ((.param y, a) :: W) ρ ↔ Eqs.Hold ((a, .param y) :: W) ρ := by
          simp [Eqs.Hold, eq_comm]
        cases hr : (S.settle y l a).bind (next (Eqs.replace W y a)) with
        | none => rw [hr] at this; exact fun ρ hρ hs h => this ρ hρ hs ((hswap ρ).2 h)
        | some S' =>
          rw [hr] at this
          refine ⟨this.1, this.2.1, fun P hP h => this.2.2.1 P hP fun p hp => ?_,
            fun ρ => by rw [this.2.2.2, hswap]⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · intro x hx; exact h _ (.head _) x (by simpa [or_comm] using hx)
          · exact h p (.tail _ hp)
      · rename_i ho₁ ho₂
        split
        · rename_i Q hQ
          have hwQ := weigh_parts hQ
          have := run_spec hS hn n (Q ++ W) (by rw [weigh_append]; omega) (by
            intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · have h := params_parts hQ p hp
              have hf : ∀ x ∈ a.params ++ b.params, x ∉ S.decided := fun x hx =>
                (List.mem_append.1 hx).elim (hab.1 x) (hab.2 x)
              exact ⟨fun x hx => hf x (h x (List.mem_append_left _ hx)),
                fun x hx => hf x (h x (List.mem_append_right _ hx))⟩
            · exact hW' p hp)
          have hiff : ∀ ρ, (Q ++ W : Eqs).Hold ρ ↔ Eqs.Hold ((a, b) :: W) ρ := fun ρ => by
            rw [hold_append, hcons, parts_hold hQ]
          cases hr : run next n (Q ++ W) S with
          | none => rw [hr] at this; exact fun ρ hρ hs h => this ρ hρ hs ((hiff ρ).2 h)
          | some S' =>
            rw [hr] at this
            refine ⟨this.1, this.2.1, fun P hP h => this.2.2.1 P hP fun p hp => ?_,
              fun ρ => by rw [this.2.2.2, hiff]⟩
            rcases List.mem_append.1 hp with hp | hp
            · exact fun x hx => h _ (.head _) x (params_parts hQ p hp x hx)
            · exact h p (.tail _ hp)
        · rename_i hQ
          intro ρ hρ _ h
          have he := congrArg Ty.shape ((hcons W ρ).1 h).1
          rw [shape_subst hρ hab.1 ho₁, shape_subst hρ hab.2 ho₂] at he
          simp [parts, he] at hQ

theorem solve_spec : ∀ (u : Nat) {S : Store}, S.Ok → S.opened.length ≤ u → ∀ W : Eqs,
    (∀ p ∈ W, S.Fresh p.1 ∧ S.Fresh p.2) → Answers S W (solve u W S)
  | 0, _, hS, hu, W, hW => run_spec hS (fun _ _ h => absurd h (by omega)) _ W (Nat.le_refl _) hW
  | u + 1, _, hS, hu, W, hW =>
    run_spec hS (fun S' hS' h V hV => solve_spec u hS' (by omega) V hV) _ W (Nat.le_refl _) hW

/-- What the store has decided of a type's unknowns changes none of the instances that agree with
the store. -/
theorem Store.Sat.resolve {S : Store} {ρ : TySubst} (h : S.Sat ρ) (τ : Ty) :
    (τ.substTys S.solved).substTys ρ = τ.substTys ρ :=
  Ty.subst_subst τ fun x _ => by
    cases hl : S.solved.lookup x with
    | none => simp [Ty.substTys, hl]
    | some t =>
      have := h.types (x, t) (mem_of_lookup hl)
      simp only at this
      rw [this]
      simp [Ty.substTys, hl]

/-- A type with what the store has decided filled in names no decided unknown. -/
theorem Store.Ok.fresh {S : Store} (h : S.Ok) (τ : Ty) : S.Fresh (τ.substTys S.solved) := by
  intro x hx
  obtain ⟨u, -, hx⟩ := (Ty.mem_params_subst τ).1 hx
  cases hl : S.solved.lookup u with
  | none =>
    obtain rfl : x = u := by simpa [Ty.substTys, hl, Ty.params] using hx
    exact lookup_none hl
  | some t => exact h.images (u, t) (mem_of_lookup hl) x (by simpa [Ty.substTys, hl] using hx)

/-- **Unification answers rightly.** When `unify S a b` gives a store, the instantiations that agree
with it are those that agree with `S` and make `a` and `b` one type: what it decides is decided by
every typing, so nothing is lost. When it gives none, no instantiation of the unknowns that agrees
with `S` makes them one: the types differ, whatever the unknowns are (types.mismatch). In both
cases it has ended with an answer. -/
theorem unify_spec {S : Store} (h : S.Ok) (a b : Ty) :
    match unify S a b with
    | some S' => S'.Ok ∧ (∀ x, x ∈ S'.names ↔ x ∈ S.names) ∧
        (∀ P : Name → Prop, S.All P → (∀ x ∈ a.params ++ b.params, P x) → S'.All P) ∧
        ∀ ρ, S'.Sat ρ ↔ S.Sat ρ ∧ a.substTys ρ = b.substTys ρ
    | none => ∀ ρ, S.Covers ρ → S.Sat ρ → a.substTys ρ ≠ b.substTys ρ := by
  have := solve_spec S.opened.length h (Nat.le_refl _)
    [(a.substTys S.solved, b.substTys S.solved)] (by
      simp only [List.mem_singleton, forall_eq]; exact ⟨h.fresh a, h.fresh b⟩)
  have hold : ∀ ρ, S.Sat ρ → (Eqs.Hold [(a.substTys S.solved, b.substTys S.solved)] ρ ↔
      a.substTys ρ = b.substTys ρ) := by
    intro ρ hs; simp [Eqs.Hold, hs.resolve]
  unfold unify
  cases hr : solve S.opened.length [(a.substTys S.solved, b.substTys S.solved)] S with
  | none => rw [hr] at this; exact fun ρ hρ hs h => this ρ hρ hs ((hold ρ hs).2 h)
  | some S' =>
    rw [hr] at this
    refine ⟨this.1, this.2.1, fun P hP h => this.2.2.1 P hP ?_, fun ρ => by
      rw [this.2.2.2]; exact and_congr_right fun hs => hold ρ hs⟩
    have key : ∀ τ : Ty, (∀ x ∈ τ.params, P x) → ∀ x ∈ (τ.substTys S.solved).params, P x := by
      intro τ hτ x hx
      obtain ⟨u, hu, hx⟩ := (Ty.mem_params_subst τ).1 hx
      cases hl : S.solved.lookup u with
      | none =>
        obtain rfl : x = u := by simpa [Ty.substTys, hl, Ty.params] using hx
        exact hτ x hu
      | some t => exact hP (u, t) (mem_of_lookup hl) x (by simpa [Ty.substTys, hl] using hx)
    simp only [List.mem_singleton, forall_eq]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact key a (fun x hx => h x (List.mem_append_left _ hx)) x hx
    · exact key b (fun x hx => h x (List.mem_append_right _ hx)) x hx

end Stilt.Inference
