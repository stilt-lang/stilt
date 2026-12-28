import Stilt.Staging.TypeWalk

/-!
# The walk ends on every type of the calculus

`growParts` is the walk of meta.types-without-shape, with its rule on types that grow, over the
types and the declarations of the calculus: a type goes into the parts of its shape, and the graph
is that of the program's own declarations (`Classing.heads`).

* `walk_ends_on_types`: the walk ends on every type of every program.
* `accepted_reflectable`: a type that it accepts holds only types with a shape or a guard's impl.
  So a function written over shapes has a result on each of its values (`derive_total`).
* `refused_type`: a type that it refuses has no shape, or holds infinitely many types
  when the walk skips only the declarations with an impl of a guard for every argument.
-/

namespace Stilt.Staging

open Recovery.Growth

variable {C : Type} [DecidableEq C]

/-- What a function that reflects on a type's parts goes into, from a type and the declarations
that grow above it, one for each of their types (meta.types-without-shape). Nothing, for a type
that fails: one without a shape, or the fourth type of a declaration that grows, each held by the
one before. -/
noncomputable def growParts (K : Classing C) (D : Decls) (closed : Label C → Bool) (S : List Sym) :
    List Nat × Ty → Option (List (List Nat × Ty))
  | (p, τ) => open Classical in (τ.shape D).bind fun Sh =>
    if Grows (shutHeads K D closed S) (headOf K S τ) then
      if p.count (headOf K S τ) < 3 then some (Sh.parts.map (headOf K S τ :: p, ·)) else none
    else some (Sh.parts.map (p, ·))

/-- The types with an impl of a guard, as heads. -/
noncomputable def guardedCode (K : Classing C) (closed : Label C → Bool) (S : List Sym)
    (guarded : Ty → Bool) (g : GTy) : Bool :=
  open Classical in decide ((∃ σ, In S σ ∧ K.code (K.labels S) σ = g ∧ guarded σ = true) ∨
    ∃ h as, g = .app h as ∧ closedAt K closed S h = true)

/-- A state of the walk, as heads. -/
def stateCode (K : Classing C) (S : List Sym) (x : List Nat × Ty) : List Nat × GTy :=
  (x.1, K.code (K.labels S) x.2)

variable {K : Classing C} {D : Decls} {closed : Label C → Bool} {S : List Sym} {guarded : Ty → Bool}

open Classical in
theorem guardedCode_eq (hc : ∀ τ, closed (K.label τ) = true → guarded τ = true) {τ : Ty} (h : In S τ) :
    guardedCode K closed S guarded (K.code (K.labels S) τ) = guarded τ := by
  unfold guardedCode
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro (⟨σ, hσ, he, hg⟩ | ⟨i, as, he, hi⟩)
    · exact code_inj hσ h he ▸ hg
    · rw [code_eq] at he
      injection he with he _
      exact hc τ (by rw [← closed_head (closed := closed) h, headOf, he]; exact hi)
  · exact fun hg => .inl ⟨τ, h, rfl, hg⟩

open Classical in
/-- The walk goes into the same types, written as heads. -/
theorem growParts_code {x : List Nat × Ty} (h : In S x.2) :
    shapeParts (K.heads D (K.labels S)) (bareAt K D S) (closedAt K closed S) (stateCode K S x) =
      (growParts K D closed S x).map (List.map (stateCode K S)) := by
  obtain ⟨p, τ⟩ := x
  have h : In S τ := h
  have hb := bare_head (K := K) (D := D) h
  have hh : (K.labels S).idxOf (K.label τ) = headOf K S τ := rfl
  simp only [stateCode, code_eq τ, shapeParts, growParts, hh, hb]
  cases hs : τ.shape D with
  | none => rw [ite_eq_left ((bareSym_iff τ).2 hs)]; rfl
  | some Sh =>
    have hn : ¬bareSym D τ.sym = true := fun h => by rw [(bareSym_iff τ).1 h] at hs; cases hs
    have hp := parts_code (K := K) (D := D) (L := K.labels S) hs (label_mem h)
    rw [hh] at hp
    rw [ite_eq_right hn, ← hp, Option.bind_some]
    show (if Grows (shutHeads K D closed S) (headOf K S τ) then _ else _) = _
    by_cases hG : Grows (shutHeads K D closed S) (headOf K S τ)
    · rw [ite_eq_left hG, ite_eq_left hG]
      by_cases hl : p.count (headOf K S τ) < 3
      · rw [ite_eq_left hl, ite_eq_left hl]
        simp only [Option.map_some, List.map_map]
        rfl
      · rw [ite_eq_right hl, ite_eq_right hl]; rfl
    · rw [ite_eq_right hG, ite_eq_right hG]
      simp only [Option.map_some, List.map_map]
      rfl

/-- What the walk goes into is a part of the type's shape. -/
theorem growParts_part {x y : List Nat × Ty} {ps : List (List Nat × Ty)}
    (hp : growParts K D closed S x = some ps) (hy : y ∈ ps) :
    ∃ Sh, x.2.shape D = some Sh ∧ y.2 ∈ Sh.parts := by
  obtain ⟨p, τ⟩ := x
  simp only [growParts, Option.bind_eq_some_iff] at hp
  obtain ⟨Sh, hs, hp⟩ := hp
  refine ⟨Sh, hs, ?_⟩
  split at hp
  · split at hp
    · cases hp; obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hy; exact hρ
    · cases hp
  · cases hp; obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hy; exact hρ

theorem reaches_code (hS : ∀ s ∈ D.syms, s ∈ S) (hc : ∀ τ, closed (K.label τ) = true → guarded τ = true)
    {x y : List Nat × Ty} (h : Reaches (growParts K D closed S) (guarded ·.2) x y) (hx : In S x.2) :
    In S y.2 ∧ Reaches (shapeParts (K.heads D (K.labels S)) (bareAt K D S) (closedAt K closed S))
      (guardedCode K closed S guarded ·.2) (stateCode K S x) (stateCode K S y) := by
  induction h with
  | refl => exact ⟨hx, .refl⟩
  | @step x r y ps hg hp hr _ ih =>
    obtain ⟨Sh, hs, hm⟩ := growParts_part hp hr
    obtain ⟨hy, ih⟩ := ih (hx.parts hS hs hm)
    have hcode := growParts_code (K := K) (D := D) (closed := closed) hx
    rw [hp] at hcode
    exact ⟨hy, .step ((guardedCode_eq hc hx).trans hg) hcode (List.mem_map_of_mem hr) ih⟩

/-- What is written as one of finitely many is one of finitely many. -/
theorem finite_preimage {α β : Type} {f : α → β} {P : α → Prop}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) : ∀ l : List β, ∃ m : List α, ∀ a, P a → f a ∈ l → a ∈ m
  | [] => ⟨[], fun _ _ h => by cases h⟩
  | b :: l => by
    obtain ⟨m, hm⟩ := finite_preimage hf l
    by_cases hb : ∃ a, P a ∧ f a = b
    · obtain ⟨a, ha, rfl⟩ := hb
      refine ⟨a :: m, fun c hc h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · rw [hf c a hc ha h]; simp
      · exact List.mem_cons_of_mem _ (hm c hc h)
    · refine ⟨m, fun c hc h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd ⟨c, hc, h⟩ hb
      · exact hm c hc h

theorem stateCode_inj {x y : List Nat × Ty} (hx : In S x.2) (hy : In S y.2)
    (h : stateCode K S x = stateCode K S y) : x = y := by
  injection h with h₁ h₂
  exact Prod.ext h₁ (code_inj hx hy h₂)

/-! ## The heads of declared types that the classes give fine fields -/

/-- The declarations as heads are fine. -/
theorem heads_fine (hS : ∀ s ∈ D.syms, s ∈ S) : (K.heads D (K.labels S)).Fine := by
  intro h hh fs hfs f hf
  have hl : (K.labels S)[h]? = some ((K.labels S)[h]) := List.getElem?_eq_getElem hh
  have ha : (K.heads D (K.labels S)).arity h = ((K.labels S)[h]).1.arity := by
    simp only [Classing.heads, hl, Option.map_some, Option.getD_some]
  simp only [Classing.heads, hl, Option.map_some, Option.getD_some, Classing.fields] at hfs
  rw [ha]
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 (List.getElem_mem hh)
  obtain ⟨cs, hcs, he⟩ := List.mem_map.1 hm
  rw [← he] at hfs ⊢
  dsimp only at hfs ⊢
  have hlen : cs.length = s.arity := length_vectors hcs
  split at hfs
  · cases hfs
  · cases hfs
    cases hd : declParts D s with
    | none => rw [hd] at hf; cases hf
    | some d =>
      rw [hd] at hf
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hf
      exact (fold_fine d.1 cs hlen τ fun c hc => hS c (declParts_syms hd τ hτ c hc)).2
where
  length_vectors {all : List C} : ∀ {n : Nat} {cs : List C}, cs ∈ vectors all n → cs.length = n
    | 0, cs, h => by rw [List.mem_singleton.1 h]; rfl
    | n + 1, cs, h => by
      obtain ⟨c, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨ds, h', rfl⟩ := List.mem_map.1 h
      rw [List.length_cons, length_vectors h']
  /-- A type of a declaration, written as heads, is fine with the declaration's parameters. -/
  fold_fine (ps : List Name) (cs : List C) {n : Nat} (hn : cs.length = n) (τ : Ty) (h : In S τ) :
      True ∧ Fine (K.heads D (K.labels S)) n
        (τ.fold ((ps.zip (places cs)).lookup ·) (K.step2 (K.labels S))).2 := by
    refine ⟨trivial, ?_⟩
    induction τ using Ty.byArgs with
    | h τ ih =>
      have atom : ∀ cs' : List C, cs'.length = τ.sym.arity →
          (τ.sym, cs') ∈ K.labels S := fun cs' hl =>
        List.mem_flatMap.2 ⟨_, h _ (sym_mem τ), List.mem_map.2 ⟨cs', hl ▸ mem_vectors K.complete cs', rfl⟩⟩
      have app : ∀ (cs' : List C) (as : List GTy), cs'.length = τ.sym.arity → as.length = cs'.length →
          (∀ a ∈ as, Fine (K.heads D (K.labels S)) n a) →
          Fine (K.heads D (K.labels S)) n (.app ((K.labels S).idxOf (τ.sym, cs')) as) := by
        intro cs' as hl hl' has
        refine .app (List.idxOf_lt_length_of_mem (atom cs' hl)) ?_ has
        simp only [Classing.heads, getElem?_idxOf (atom cs' hl), Option.map_some, Option.getD_some, hl', hl]
      by_cases hp : ∃ x, τ = .param x
      · obtain ⟨x, rfl⟩ := hp
        simp only [Ty.fold]
        rcases lookup_places x ps (places cs) (places cs) rfl with ⟨hx, -⟩ | ⟨i, b, c, hb, -, hx, -⟩
        · rw [hx]; exact app [] [] rfl rfl fun _ h => by cases h
        · rw [hx]
          simp only [places, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at hb
          obtain ⟨_, ⟨c', hc', rfl⟩, rfl⟩ := hb
          obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hc'
          exact .param (by simpa [← hn] using hi)
      · rw [fold_eq τ fun x h => absurd ⟨x, h⟩ hp]
        refine app _ _ (by rw [List.length_map, List.length_map, inner_length]) (by simp) fun a ha => ?_
        obtain ⟨_, hr, rfl⟩ := List.mem_map.1 ha
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hr
        exact ih σ hσ fun c hc => h c (syms_arg hσ c hc)

/-! ## The walk ends -/

open Classical in
theorem closedAt_guarded {h : Nat} {as : List GTy} (hh : closedAt K closed S h = true) :
    guardedCode K closed S guarded (.app h as) = true := by
  unfold guardedCode
  exact decide_eq_true_iff.2 (.inr ⟨h, as, rfl, hh⟩)

open Classical in
/-- The walk ends from every type, whatever tells the instances of a declaration apart. -/
theorem growParts_ends (hS : ∀ s ∈ D.syms, s ∈ S) (hc : ∀ τ, closed (K.label τ) = true → guarded τ = true)
    {τ : Ty} (hτ : In S τ) :
    ∃ fuel, (walk (growParts K D closed S) (guarded ·.2) fuel [([], τ)] []).isSome = true := by
  obtain ⟨l, hl⟩ := reaches_finite (bare := bareAt K D S) (closed := closedAt K closed S)
    (guarded := guardedCode K closed S guarded) (heads_fine (K := K) (D := D) hS)
    (fun _ _ => closedAt_guarded) _ [] _ (Nat.le_refl _) (fine_shut (code_fine hτ))
  obtain ⟨m, hm⟩ := finite_preimage (f := stateCode K S) (P := fun x => In S x.2)
    (fun _ _ => stateCode_inj) l
  refine walk_ends ⟨m, fun y hy => .inr ?_⟩
  obtain ⟨hy', hr⟩ := reaches_code hS hc hy hτ
  exact hm y hy' (hl _ hr)

/-! ## What the walk accepts and refuses -/

/-- What a type without an impl of a guard goes into is in what the walk goes into, once the walk
accepts it. -/
theorem reached_of_accepted {τ₀ : Ty} (h : ∀ x, Reaches (growParts K D closed S) (guarded ·.2) ([], τ₀) x →
    guarded x.2 = true ∨ (growParts K D closed S x).isSome = true) {p : List Nat} {τ σ : Ty}
    (hp : Reaches (growParts K D closed S) (guarded ·.2) ([], τ₀) (p, τ)) (hr : Reaches D.shapeParts guarded τ σ) :
    ∃ q, Reaches (growParts K D closed S) (guarded ·.2) ([], τ₀) (q, σ) := by
  induction hr generalizing p with
  | refl => exact ⟨p, hp⟩
  | @step τ ρ σ ps hg hs hρ _ ih =>
    obtain ⟨qs, hq⟩ := Option.isSome_iff_exists.1 ((h _ hp).resolve_left (by simp [hg]))
    have hmem : ∃ q, (q, ρ) ∈ qs := by
      obtain ⟨Sh, hSh, hps⟩ := Option.map_eq_some_iff.1 hs
      simp only [growParts, hSh, Option.bind_some] at hq
      rw [← hps] at hρ
      split at hq
      · split at hq
        · cases hq; exact ⟨_, List.mem_map_of_mem hρ⟩
        · cases hq
      · cases hq; exact ⟨_, List.mem_map_of_mem hρ⟩
    obtain ⟨q, hm⟩ := hmem
    exact ih (hp.trans (.step hg hq hm .refl))

/-- The walk accepts a type only when each type that it holds can be reflected on. -/
theorem growParts_accepts {fuel : Nat} {τ : Ty}
    (h : walk (growParts K D closed S) (guarded ·.2) fuel [([], τ)] [] = some none) : Reflectable D guarded τ := by
  have ha := (walk_accepts h).1
  intro σ hσ
  obtain ⟨q, hq⟩ := reached_of_accepted ha .refl hσ
  refine (ha _ hq).imp_right fun hs => ?_
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hs
  simp only [growParts, Option.bind_eq_some_iff] at hps
  obtain ⟨Sh, hSh, -⟩ := hps
  rw [hSh]; rfl

/-- What the walk reaches, the type holds. -/
theorem reaches_shape {x y : List Nat × Ty} (h : Reaches (growParts K D closed S) (guarded ·.2) x y) :
    Reaches D.shapeParts guarded x.2 y.2 := by
  induction h with
  | refl => exact .refl
  | step hg hp hr _ ih =>
    obtain ⟨Sh, hs, hm⟩ := growParts_part hp hr
    exact .step hg (shapeParts_of hs) hm ih

/-- What the head of a type holds, the type holds, through declarations without an impl of a guard
for every argument. -/
theorem holds_code (hS : ∀ s ∈ D.syms, s ∈ S) {τ : Ty} {g : GTy} (hτ : In S τ)
    (h : Holds (shutHeads K D closed S) (K.code (K.labels S) τ) g) :
    ∃ σ, In S σ ∧ Reaches D.shapeParts (fun ρ => closed (K.label ρ)) τ σ ∧ K.code (K.labels S) σ = g := by
  induction h with
  | self => exact ⟨τ, hτ, .refl, rfl⟩
  | @part g g' _ hp ih =>
    obtain ⟨σ, hσ, hr, rfl⟩ := ih
    -- The head of a type whose declaration is closed, or that has no shape, holds nothing.
    have hopen : closed (K.label σ) = false ∧
        g' ∈ children (K.heads D (K.labels S)) (headOf K S σ) (σ.inner.map (K.code (K.labels S))) := by
      rw [code_eq] at hp
      have hcl := closed_head (K := K) (closed := closed) hσ
      unfold children
      cases hp with
      | arg hf ha =>
        simp only [shutHeads, shut] at hf
        split at hf
        · cases hf
        · rename_i hn
          change ¬closedAt K closed S (headOf K S σ) = true at hn
          rw [hcl, Bool.not_eq_true] at hn
          change (K.heads D (K.labels S)).fields (headOf K S σ) = none at hf
          exact ⟨hn, by rw [hf]; exact ha⟩
      | field hf hm =>
        simp only [shutHeads, shut] at hf
        split at hf
        · cases hf; cases hm
        · rename_i hn
          change ¬closedAt K closed S (headOf K S σ) = true at hn
          rw [hcl, Bool.not_eq_true] at hn
          change (K.heads D (K.labels S)).fields (headOf K S σ) = some _ at hf
          exact ⟨hn, by rw [hf]; exact substAll_mem hm⟩
    cases hs : σ.shape D with
    | none =>
      exfalso
      have hb := (bareSym_iff σ).2 hs
      have hf := headFields (K := K) (D := D) hσ
      have hnil : K.fields D (K.labels S) (K.label σ) = some [] := by
        have hh : σ.sym.holds = false ∧ declParts D σ.sym = none := by
          cases hsym : σ.sym <;> rw [hsym] at hb <;>
            simp_all [bareSym, Sym.holds, declParts]
        simp only [Classing.fields, Classing.label, hh, Bool.false_eq_true, ite_false]
        rfl
      have := hopen.2
      unfold children at this
      rw [hf, hnil] at this
      cases this
    | some Sh =>
      have hp := parts_code (K := K) (D := D) (L := K.labels S) hs (label_mem hσ)
      have hm := hopen.2
      rw [← show (K.labels S).idxOf (K.label σ) = headOf K S σ from rfl, ← hp] at hm
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hm
      exact ⟨ρ, hσ.parts hS hs hρ, hr.trans (.step hopen.1 (shapeParts_of hs) hρ .refl), rfl⟩

/-- A type of a declaration that grows holds infinitely many types. -/
theorem grows_infinite (hS : ∀ s ∈ D.syms, s ∈ S) {τ : Ty} (hτ : In S τ)
    (hg : Grows (shutHeads K D closed S) (headOf K S τ)) :
    ¬∃ l : List Ty, ∀ σ, Reaches D.shapeParts (fun ρ => closed (K.label ρ)) τ σ → σ ∈ l := by
  rintro ⟨l, hl⟩
  have hfine : (shutHeads K D closed S).Fine := shut_fine (heads_fine hS)
  have hself : Holds (shutHeads K D closed S) (K.code (K.labels S) τ)
      (.app (headOf K S τ) (τ.inner.map (K.code (K.labels S)))) := by
    rw [code_eq]; exact .self
  refine (finite_iff_none_grows hfine (fine_shut (code_fine hτ))).1
    ⟨l.map (K.code (K.labels S)), fun g hg => ?_⟩ _ _ hself hg
  obtain ⟨σ, -, hr, rfl⟩ := holds_code hS hτ hg
  exact List.mem_map_of_mem (hl σ hr)

/-- The walk refuses a type that has no shape or that holds infinitely many. -/
theorem growParts_rejects (hS : ∀ s ∈ D.syms, s ∈ S) (hc : ∀ τ, closed (K.label τ) = true → guarded τ = true)
    {fuel : Nat} {τ σ : Ty} {p : List Nat} (hτ : In S τ)
    (h : walk (growParts K D closed S) (guarded ·.2) fuel [([], τ)] [] = some (some (p, σ))) :
    Reaches D.shapeParts guarded τ σ ∧ guarded σ = false ∧ (σ.shape D = none ∨
      ¬∃ l : List Ty, ∀ ρ, Reaches D.shapeParts (fun ρ => closed (K.label ρ)) σ ρ → ρ ∈ l) := by
  obtain ⟨⟨x, hx, hr⟩, hg, hp⟩ := walk_rejects h
  rw [List.mem_singleton] at hx
  subst hx
  refine ⟨reaches_shape hr, hg, ?_⟩
  simp only [growParts, Option.bind_eq_none_iff] at hp
  cases hs : σ.shape D with
  | none => exact .inl rfl
  | some Sh =>
    refine .inr (grows_infinite hS (reaches_code hS hc hr hτ).1 ?_)
    have := hp Sh hs
    split at this
    · assumption
    · cases this

/-! ## The rule of the Reference -/

/-- The walk of meta.types-without-shape from `τ`, over the declarations of a program: into the
parts of each type's shape (meta.shapes), and not into the fourth type of a declaration that grows
(tests.growth-test), each held by the one before. `closed` says which type declarations have an
impl of a guard for every argument. -/
noncomputable def _root_.Stilt.Decls.walkParts (D : Decls) (closed : Sym → Bool) (τ : Ty) :
    List Nat × Ty → Option (List (List Nat × Ty)) :=
  growParts oneClass D (fun l => closed l.1) (τ.syms ++ D.syms)

open Classical in
/-- **The walk ends on every type of every program** (meta.types-without-shape): no declaration is
asked anything, and any type may have an impl of a guard. -/
theorem walk_ends_on_types (D : Decls) {closed : Sym → Bool} {guarded : Ty → Bool}
    (hc : ∀ τ, closed τ.sym = true → guarded τ = true) (τ : Ty) :
    ∃ fuel, (walk (D.walkParts closed τ) (guarded ·.2) fuel [([], τ)] []).isSome = true :=
  growParts_ends (fun _ h => List.mem_append_right _ h) hc fun _ h => List.mem_append_left _ h

open Classical in
/-- **A type that the walk accepts holds only types that can be reflected on**
(meta.types-without-shape), so a function over shapes has a result on each of its values
(`derive_total`). -/
theorem accepted_reflectable {closed : Sym → Bool} {guarded : Ty → Bool} {fuel : Nat} {τ : Ty}
    (h : walk (D.walkParts closed τ) (guarded ·.2) fuel [([], τ)] [] = some none) : Reflectable D guarded τ :=
  growParts_accepts h

open Classical in
/-- **A type that the walk refuses is held, has no impl of a guard, and has no shape or holds types
without end** (meta.types-without-shape), in a walk that skips only the declarations with an impl of
a guard for every argument. An impl with a bound may end the walk further on (`late_refused`). -/
theorem refused_type {closed : Sym → Bool} {guarded : Ty → Bool} (hc : ∀ τ, closed τ.sym = true → guarded τ = true)
    {fuel : Nat} {τ σ : Ty} {p : List Nat}
    (h : walk (D.walkParts closed τ) (guarded ·.2) fuel [([], τ)] [] = some (some (p, σ))) :
    Reaches D.shapeParts guarded τ σ ∧ guarded σ = false ∧ (σ.shape D = none ∨
      ¬∃ l : List Ty, ∀ ρ, Reaches D.shapeParts (closed ·.sym) σ ρ → ρ ∈ l) :=
  growParts_rejects (fun _ h => List.mem_append_right _ h) hc (fun _ h => List.mem_append_left _ h) h

end Stilt.Staging
