import Stilt.Recovery.Made
import Stilt.Recovery.ScalarCandidates

/-!
# The candidates of a value

`Cand D F τ v c`: the value `c` is a candidate of the value `v` of the type `τ`, as the table of
tests.shrink-candidates lists them. The relation leaves out their order, which decides which
counterexample is found and not what it guarantees (`Stilt.Recovery.Shrink`).

Three things could be false of the table. A candidate could be outside of its type, and then the
closure would run on values it was never written for: `Cand.made` proves that none is. A chain of
candidates could go on for ever, as a variant's minimal value isn't smaller by any count of its
parts: `cand_ends`, in `Stilt.Recovery.Chains`, proves that none does. And shrinking could stop
short of a type's minimal value on a property that always fails: `minimal_iff` proves that the
values without a candidate are exactly the minimal values.

The candidates of floats are a parameter, `F`, with what is needed of them: Lean doesn't compute
with the bits of the core model's floats. `Flt.cands_smaller` and `Flt.cands_nil` prove it of
the table's candidates on a model of floats.
-/

namespace Stilt.Recovery

/-- The candidates of floats. -/
structure FloatCands where
  cands : FloatVal → List FloatVal
  size : FloatVal → Nat
  typed : ∀ x, ∀ c ∈ cands x, c.type = x.type
  smaller : ∀ x, ∀ c ∈ cands x, size c < size x
  zero : ∀ x, cands x = [] ↔ x = zeroFloat x.type

/-- A list without some of its elements: with none, without its first half, that half, or without
one element. -/
def Removal {α : Type} (vs ws : List α) : Prop :=
  ws ≠ vs ∧ (ws = [] ∨ ws = vs.drop (vs.length / 2) ∨ ws = vs.take (vs.length / 2) ∨
    ∃ i < vs.length, ws = vs.eraseIdx i)

theorem Removal.sublist {α : Type} {vs ws : List α} (h : Removal vs ws) : ws.Sublist vs := by
  rcases h.2 with rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact List.nil_sublist _
  · exact List.drop_sublist _ _
  · exact List.take_sublist _ _
  · exact List.eraseIdx_sublist _ _

theorem Removal.length_lt {α : Type} {vs ws : List α} (h : Removal vs ws) :
    ws.length < vs.length := by
  have h1 := h.sublist.length_le
  have h2 : ws.length ≠ vs.length := fun he => h.1 (h.sublist.eq_of_length he)
  omega

mutual

/-- A candidate of a value (tests.shrink-candidates).

Missing from tests.shrink-candidates: the order of the candidates. Those of a float are a parameter
here, and `Stilt.Recovery.ScalarCandidates` has the table's, on a model of floats. -/
inductive Cand (D : Decls) (F : FloatCands) : Ty → Value → Value → Prop
  | bool : Cand D F .bool (.bool true) (.bool false)
  | int {k x c} : c ∈ intCands k x → Cand D F (.int k) (.int x) (.int c)
  | float {k x c} : c ∈ F.cands x → Cand D F (.float k) (.float x) (.float c)
  | str {s cs} : cs ∈ charCands s.toList → Cand D F .str (.str s) (.str (String.ofList cs))
  | removal {τ vs ws} : Removal vs ws → Cand D F (.list τ) (.list vs) (.list ws)
  | element {τ xs v c ys} :
      Cand D F τ v c → Cand D F (.list τ) (.list (xs ++ v :: ys)) (.list (xs ++ c :: ys))
  | entries {κ τ es fs} : Removal es fs → Cand D F (.map κ τ) (.mapOf es none) (.mapOf fs none)
  /-- Only the value of an entry is shrunk in place: a key has no candidate. -/
  | entry {κ τ xs k v c ys} :
      Cand D F τ v c →
      Cand D F (.map κ τ) (.mapOf (xs ++ (k, v) :: ys) none) (.mapOf (xs ++ (k, c) :: ys) none)
  | tuple {τs vs ws} : PartCand D F τs vs ws → Cand D F (.tuple τs) (.tuple vs) (.tuple ws)
  | record {R args r vs ws} :
      D.record? R = some r → vs.length = (r.fieldsAt args).length →
      PartCand D F ((r.fieldsAt args).map Prod.snd) vs ws →
      Cand D F (.record R args) (.record R (((r.fieldsAt args).map Prod.fst).zip vs))
        (.record R (((r.fieldsAt args).map Prod.fst).zip ws))
  /-- A value of a variant type has the type's minimal value as a candidate. -/
  | minimal {T args C vs m} :
      Minimal D (.variant T args) m → m ≠ .variant T C vs →
      Cand D F (.variant T args) (.variant T C vs) m
  /-- So is each of its payloads of its own type. -/
  | payload {T args t C σs vs w} {i : Nat} :
      D.variant? T = some t → (C, σs) ∈ t.ctorsAt args → σs[i]? = some (Ty.variant T args) →
      vs[i]? = some w → Cand D F (.variant T args) (.variant T C vs) w
  | inPayload {T args t C σs vs ws} :
      D.variant? T = some t → (C, σs) ∈ t.ctorsAt args → PartCand D F σs vs ws →
      Cand D F (.variant T args) (.variant T C vs) (.variant T C ws)

/-- One component is replaced by one of its candidates. -/
inductive PartCand (D : Decls) (F : FloatCands) : List Ty → List Value → List Value → Prop
  | here {τ τs v c vs} : Cand D F τ v c → PartCand D F (τ :: τs) (v :: vs) (c :: vs)
  | there {τ τs v vs ws} : PartCand D F τs vs ws → PartCand D F (τ :: τs) (v :: vs) (v :: ws)

end

variable {D : Decls} {F : FloatCands}

theorem MadeAll.at : ∀ {τs vs}, MadeAll D τs vs → ∀ {i : Nat} {τ v}, τs[i]? = some τ →
    vs[i]? = some v → Made D τ v
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h hs, i, _, _, h1, h2 => by
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact h
    | succ i => exact hs.at (by simpa using h1) (by simpa using h2)

/-- A constructor names its payload types once. -/
theorem ctor_unique (hD : CtorNames D) {T : Name} {t : VariantDecl} (ht : D.variant? T = some t)
    {args : List Ty} {C : Name} {σs ρs : List Ty} (h : (C, σs) ∈ t.ctorsAt args)
    (h' : (C, ρs) ∈ t.ctorsAt args) : σs = ρs :=
  Option.some.inj ((lookup_ctor hD ht h).symm.trans (lookup_ctor hD ht h'))

theorem zip_injective {ns : List Name} : ∀ {vs ws : List Value}, ns.length = vs.length →
    ns.length = ws.length → ns.zip vs = ns.zip ws → vs = ws := by
  intro vs ws h1 h2 h
  have := congrArg (List.map Prod.snd) h
  rwa [List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at this

theorem tuple_injective {vs ws : List Value} (h : Value.tuple vs = .tuple ws) : vs = ws := by
  have key : ∀ (vs ws : List Value) i, positionsFrom i vs = positionsFrom i ws → vs = ws := by
    intro vs
    induction vs with
    | nil => intro ws i h; cases ws <;> simp_all [positionsFrom]
    | cons v vs ih =>
      intro ws i h
      cases ws with
      | nil => simp [positionsFrom] at h
      | cons w ws =>
        simp only [positionsFrom, List.cons.injEq, Prod.mk.injEq, true_and] at h
        rw [h.1, ih ws _ h.2]
  simp only [Value.tuple, Value.record.injEq, true_and] at h
  exact key vs ws _ h

mutual

/-- **A candidate has its value's type** (tests.shrink-candidates): the closure runs only on
values of its parameters' types. -/
theorem Cand.made (hD : CtorNames D) : ∀ {τ v c}, Cand D F τ v c → Made D τ v → Made D τ c
  | _, _, _, .bool, _ => .bool
  | _, _, _, .int h, .int hx => .int (intCands_spec hx h).1
  | _, _, _, .float h, .float hx => .float ((F.typed _ _ h).trans hx)
  | _, _, _, .str _, _ => .str
  | _, _, _, .removal h, hm => Made.list_iff.2 fun w hw =>
      Made.list_iff.1 hm w (h.sublist.subset hw)
  | _, _, _, .element h, hm => by
    have hm := Made.list_iff.1 hm
    have h1 := h.made hD (hm _ (by simp))
    refine Made.list_iff.2 fun w hw => ?_
    rcases List.mem_append.1 hw with hw | hw
    · exact hm w (List.mem_append_left _ hw)
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact h1
      · exact hm w (by simp [hw])
  | _, _, _, .entries h, hm => by
    obtain ⟨es, he, hm⟩ := hm.entries
    obtain ⟨rfl, _⟩ := mapOf_injective he
    exact EntriesMade.map fun e he => hm e (h.sublist.subset he)
  | _, _, _, .entry h, hm => by
    obtain ⟨es, he, hm⟩ := hm.entries
    obtain ⟨rfl, _⟩ := mapOf_injective he
    have h1 := h.made hD (hm _ (List.mem_append_right _ List.mem_cons_self)).2
    refine EntriesMade.map fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact hm e (List.mem_append_left _ he)
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨(hm _ (List.mem_append_right _ List.mem_cons_self)).1, h1⟩
      · exact hm e (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  | _, _, _, .tuple h, hm => by
    generalize hv : Value.tuple _ = v at hm
    cases hm with
    | tuple hm => rw [← tuple_injective hv] at hm; exact .tuple (h.made hD hm)
  | _, _, _, .record hr hl h, hm => by
    generalize hv : Value.record _ _ = v at hm
    cases hm with
    | record hr' hm =>
      cases hr.symm.trans hr'
      have hl' := hm.length_eq
      rw [List.length_map] at hl'
      injection hv with _ hz
      rw [← zip_injective (by rw [List.length_map, hl]) (by rw [List.length_map, hl']) hz] at hm
      exact .record hr (h.made hD hm)
  | _, _, _, .minimal h _, _ => h.made
  | _, _, _, .payload ht hc hσ hw, .variant ht' hc' hm => by
    cases ht.symm.trans ht'
    cases ctor_unique hD ht hc hc'
    exact hm.at hσ hw
  | _, _, _, .inPayload ht hc h, .variant ht' hc' hm => by
    cases ht.symm.trans ht'
    cases ctor_unique hD ht hc hc'
    exact .variant ht hc (h.made hD hm)

theorem PartCand.made (hD : CtorNames D) : ∀ {τs vs ws}, PartCand D F τs vs ws →
    MadeAll D τs vs → MadeAll D τs ws
  | _, _, _, .here h, .cons hv hs => .cons (h.made hD hv) hs
  | _, _, _, .there h, .cons hv hs => .cons hv (h.made hD hs)

theorem PartCand.length_eq : ∀ {τs vs ws}, PartCand D F τs vs ws →
    vs.length = ws.length
  | _, _, _, .here _ => rfl
  | _, _, _, .there h => congrArg (· + 1) h.length_eq

end

end Stilt.Recovery
