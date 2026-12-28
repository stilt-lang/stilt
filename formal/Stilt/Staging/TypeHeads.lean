import Stilt.Recovery.Exact
import Stilt.Staging.TypeFold
import Stilt.Staging.Shapes

/-!
# The declarations of a program as heads

`Stilt.Recovery.Growth` states the graph of tests.growth-test on types that are a head applied to
arguments, over declarations that give each head the types it holds. This module writes the types
and the declarations of the calculus so (`Classing.code`, `Classing.heads`), and proves that the
two agree: what a type of the calculus holds at once is written as what its head holds at once
(`parts_code`), and two types written alike are one (`code_inj`).

A head is a symbol of the calculus with a **class** for each of its arguments. A class is any
finite thing that a type's symbol and the classes of its arguments give, such as the traits that
the type has an impl of. With one class for every type a head is the symbol alone, and the graph is
that of the Reference. With more, `Stilt.Staging.ExactWalk` tells apart the instances of one
declaration whose walks differ.
-/

namespace Stilt.Staging

open Recovery.Growth

/-- A class for each type, computed from its symbol and the classes of its arguments. -/
structure Classing (C : Type) where
  all : List C
  complete : ∀ c, c ∈ all
  step : Sym → List C → C

/-- The one class of the types where nothing tells them apart. -/
def oneClass : Classing Unit := ⟨[()], fun _ => List.mem_singleton.2 rfl, fun _ _ => ()⟩

variable {C : Type}

/-- The class of a type. -/
def Classing.of (K : Classing C) : Ty → C := Ty.fold (fun _ => none) K.step

/-- A symbol, with the classes of the types that it is applied to. -/
abbrev Label (C : Type) := Sym × List C

/-- The label at the root of a type. -/
def Classing.label (K : Classing C) (τ : Ty) : Label C := (τ.sym, τ.inner.map K.of)

/-- The lists of `n` elements of a list. -/
def vectors (all : List C) : Nat → List (List C)
  | 0 => [[]]
  | n + 1 => all.flatMap fun c => (vectors all n).map (c :: ·)

theorem mem_vectors {all : List C} (h : ∀ c, c ∈ all) : ∀ cs : List C, cs ∈ vectors all cs.length
  | [] => by simp [vectors]
  | c :: cs => List.mem_flatMap.2 ⟨c, h c, List.mem_map.2 ⟨cs, mem_vectors h cs, rfl⟩⟩

variable [DecidableEq C]

/-- The class of a type and the type as heads, from those of its arguments. A head is the place
of its label in `L`. -/
def Classing.step2 (K : Classing C) (L : List (Label C)) (s : Sym) (rs : List (C × GTy)) : C × GTy :=
  (K.step s (rs.map Prod.fst), .app (L.idxOf (s, rs.map Prod.fst)) (rs.map Prod.snd))

/-- A type as heads. -/
def Classing.code (K : Classing C) (L : List (Label C)) (τ : Ty) : GTy :=
  (τ.fold (fun _ => none) (K.step2 L)).2

variable {K : Classing C} {L : List (Label C)}

theorem code_class (τ : Ty) : (τ.fold (fun _ => none) (K.step2 L)).1 = K.of τ := by
  induction τ using Ty.byArgs with
  | h τ ih =>
    rw [fold_none, Classing.of, fold_none, Classing.step2, List.map_map]
    exact congrArg _ (List.map_congr_left ih)

theorem code_eq (τ : Ty) :
    K.code L τ = .app (L.idxOf (K.label τ)) (τ.inner.map (K.code L)) := by
  have h : τ.inner.map (Prod.fst ∘ Ty.fold (fun _ => none) (K.step2 L)) = τ.inner.map K.of :=
    List.map_congr_left fun σ _ => code_class (K := K) (L := L) σ
  rw [Classing.code, fold_none, Classing.step2, List.map_map, List.map_map, Classing.label, h]
  rfl

/-! ## Labels -/

/-- Every label of the symbols `S`. -/
def Classing.labels (K : Classing C) (S : List Sym) : List (Label C) :=
  S.flatMap fun s => (vectors K.all s.arity).map (s, ·)

omit [DecidableEq C] in
theorem label_mem {S : List Sym} {τ : Ty} (h : ∀ s ∈ τ.syms, s ∈ S) : K.label τ ∈ K.labels S := by
  refine List.mem_flatMap.2 ⟨_, h _ (sym_mem τ), List.mem_map.2 ⟨_, ?_, rfl⟩⟩
  have := mem_vectors K.complete (τ.inner.map K.of)
  rwa [List.length_map, inner_length] at this

/-- **Two types written alike are one type.** -/
theorem code_inj {S : List Sym} {τ σ : Ty} (hτ : ∀ s ∈ τ.syms, s ∈ S) (hσ : ∀ s ∈ σ.syms, s ∈ S)
    (h : K.code (K.labels S) τ = K.code (K.labels S) σ) : τ = σ := by
  induction τ using Ty.byArgs generalizing σ with
  | h τ ih =>
    rw [code_eq τ, code_eq σ] at h
    injection h with hi has
    have hl := idxOf_inj (label_mem hτ) hi
    refine Ty.ext (congrArg Prod.fst hl) ?_
    refine map_inj_on ?_ has
    intro a ha b hb hab
    exact ih a ha (fun s hs => hτ s (syms_arg ha s hs)) (fun s hs => hσ s (syms_arg hb s hs)) hab
where
  idxOf_inj {L : List (Label C)} {a b : Label C} (ha : a ∈ L) (h : L.idxOf a = L.idxOf b) : a = b := by
    have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have hb : L.idxOf b < L.length := h ▸ List.idxOf_lt_length_of_mem ha
    have h₂ := List.getElem_idxOf hb
    rw [← h₁, ← h₂]
    simp only [h]
  map_inj_on {α β : Type} {f : α → β} : ∀ {as bs : List α},
      (∀ a ∈ as, ∀ b ∈ bs, f a = f b → a = b) → as.map f = bs.map f → as = bs
    | [], [], _, _ => rfl
    | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
    | a :: as, b :: bs, hf, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a (by simp) b (by simp) h.1, map_inj_on (fun a ha b hb =>
        hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) h.2]

/-! ## Declarations -/

/-- The parameters of a declared type and the types that its shape's parts are written as
(meta.shapes), or nothing for a type that has no shape of its own declaration. -/
def declParts (D : Decls) : Sym → Option (List Name × List Ty)
  | .record R _ => (D.record? R).bind fun r =>
    if arrayName r.name then
      match r.fields, arraySize? r.name with
      | [(_, .list e)], some _ => some ([], [e])
      | _, _ => none
    else some (r.typeParams, r.fields.map Prod.snd)
  | .variant T n => (D.variant? T).map fun t =>
    if n = 1 ∧ t.name = "Option" then (["T"], [.param "T"]) else (t.typeParams, t.ctors.flatMap Prod.snd)
  | _ => none

/-- Whether a symbol is that of a type that holds its arguments. -/
def Sym.holds : Sym → Bool
  | .list | .tuple _ | .map | .set => true
  | _ => false

/-- What a declaration's parameters stand for, by their places: the classes `cs`, and the
parameters of the head. -/
def places (cs : List C) : List (C × GTy) := cs.zipIdx.map fun c => (c.1, .param c.2)

/-- The types that a head holds, written as heads. -/
def Classing.fields (K : Classing C) (D : Decls) (L : List (Label C)) (l : Label C) : Option (List GTy) :=
  if l.1.holds then none
  else some (((declParts D l.1).map fun d => d.2.map fun τ =>
    (τ.fold ((d.1.zip (places l.2)).lookup ·) (K.step2 L)).2).getD [])

/-- The declarations of a program, as heads. -/
def Classing.heads (K : Classing C) (D : Decls) (L : List (Label C)) : Heads where
  count := L.length
  arity h := (L[h]?.map (·.1.arity)).getD 0
  fields h := (L[h]?.map (K.fields D L)).getD (some [])

theorem substAll_map (as : List GTy) : ∀ bs : List GTy, substAll as bs = bs.map (GTy.subst as)
  | [] => rfl
  | b :: bs => by simp [substAll, substAll_map as bs]

/-- Two lists that a name finds its place in find it at one place. -/
theorem lookup_places {β γ : Type} (x : Name) : ∀ (ps : List Name) (bs : List β) (cs : List γ),
    bs.length = cs.length → ((ps.zip bs).lookup x = none ∧ (ps.zip cs).lookup x = none) ∨
      ∃ (i : Nat) (b : β) (c : γ), bs[i]? = some b ∧ cs[i]? = some c ∧ (ps.zip bs).lookup x = some b ∧
        (ps.zip cs).lookup x = some c
  | [], _, _, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, [], [], _ => .inl ⟨rfl, rfl⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by cases h
  | p :: ps, b :: bs, c :: cs, h => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    split
    · exact .inr ⟨0, b, c, rfl, rfl, rfl, rfl⟩
    · rcases lookup_places x ps bs cs (by simpa using h) with h | ⟨i, b, c, h₁, h₂, h₃, h₄⟩
      · exact .inl h
      · exact .inr ⟨i + 1, b, c, by simpa using h₁, by simpa using h₂, h₃, h₄⟩

/-- **An instance is written as its type is, with its arguments in the places of the
parameters**, and has the class that those of the arguments give. -/
theorem code_instance (ps : List Name) (as : List Ty) (τ : Ty) :
    (τ.substTys (ps.zip as)).fold (fun _ => none) (K.step2 L) =
      ((τ.fold ((ps.zip (places (as.map K.of))).lookup ·) (K.step2 L)).1,
        (τ.fold ((ps.zip (places (as.map K.of))).lookup ·) (K.step2 L)).2.subst (as.map (K.code L))) := by
  rw [fold_subst]
  induction τ using Ty.byArgs with
  | h τ ih =>
    by_cases hp : ∃ x, τ = .param x
    · obtain ⟨x, rfl⟩ := hp
      simp only [Ty.fold]
      rcases lookup_places x ps as (places (as.map K.of)) (by simp [places]) with ⟨h, h'⟩ | ⟨i, b, c, hb, hc, h, h'⟩
      · rw [h, h']; rfl
      · rw [h, h']
        simp only [places, List.getElem?_map, List.getElem?_zipIdx, hb, Option.map_some,
          Option.some.injEq] at hc
        subst hc
        simp only [Option.map_some, Option.getD_some, GTy.subst, List.getElem?_map, Nat.zero_add, hb]
        exact Prod.ext (code_class b) rfl
    · have hn : ∀ x, τ ≠ .param x := fun x h => hp ⟨x, h⟩
      rw [fold_eq τ fun x h => absurd h (hn x), fold_eq τ fun x h => absurd h (hn x)]
      simp only [Classing.step2, List.map_map, GTy.subst, substAll_map]
      have h₁ : τ.inner.map (Prod.fst ∘ Ty.fold (fun x => ((ps.zip as).lookup x).map
            (Ty.fold (fun _ => none) (K.step2 L))) (K.step2 L)) =
          τ.inner.map (Prod.fst ∘ Ty.fold ((ps.zip (places (as.map K.of))).lookup ·) (K.step2 L)) :=
        List.map_congr_left fun σ hσ => by simp only [Function.comp, ih σ hσ]
      have h₂ : τ.inner.map (Prod.snd ∘ Ty.fold (fun x => ((ps.zip as).lookup x).map
            (Ty.fold (fun _ => none) (K.step2 L))) (K.step2 L)) =
          τ.inner.map (GTy.subst (as.map (K.code L)) ∘ (Prod.snd ∘
            Ty.fold ((ps.zip (places (as.map K.of))).lookup ·) (K.step2 L))) :=
        List.map_congr_left fun σ hσ => by simp only [Function.comp, ih σ hσ]
      rw [h₁, h₂]

end Stilt.Staging
