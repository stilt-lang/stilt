import Stilt.Instances.Context
import Stilt.Names.Sorted

/-!
# Updates of a value of a type parameter

`{ ..p, name: to }`, where `p` has the type of a type parameter with a record bound, builds a record
of the type of `p`, whichever it is at a call (records.update). A body is checked once, with the
fields that the bound names alone, and doesn't know the others, which the update copies.

So the update is written for the record that the parameter stands for: `boundedUpdate` builds it from
the record's declaration, with the fields written read from their temporaries and every other copied
from the base, those that the bound doesn't name among them. `boundedUpdate_typed` proves that at
every instance that a call may choose, it is an update of the calculus (`Expr.Update`), and has the
parameter's type.
-/

namespace Stilt.Generics

variable {D : Decls} {scope scope' : RowScope}

/-- The expression that gives the field `f` of the record that an update builds: the temporary of the
field written, or the base's own field. -/
def updated (b : Name) (written : List (Name × Name)) (f : Name) : Expr :=
  match written.lookup f with
  | some t => .var t
  | none => .field (.var b) f

/-- `{ ..base, f: e, … }` at the record `R` of the arguments `args`: `writes` gives each field written
with its temporary, its type and its expression, in the order they are written. -/
def boundedUpdate (R : Name) (args : List Ty) (r : RecordDecl) (b : Name) (base : Expr)
    (writes : List (Name × Name × Ty × Expr)) : Expr :=
  .letIn b (.record R args) base (Expr.lets (writes.map (·.2)) (.record R args
    (r.fields.map fun f => (f.1, updated b (writes.map fun w => (w.1, w.2.1)) f.1))))

/-- Temporaries are given their values in order, each after those before it. -/
inductive LetsFit (D : Decls) (scope : RowScope) (fx : Effects) : Ctx → List (Name × Ty × Expr) → Ctx → Prop
  | nil {Γ} : LetsFit D scope fx Γ [] Γ
  | cons {Γ t τ e σ ts Δ} : τ.WellFormed scope → HasType D scope Γ fx e σ → Fits σ τ →
      LetsFit D scope fx (Γ.bind t ⟨τ, false⟩) ts Δ → LetsFit D scope fx Γ ((t, τ, e) :: ts) Δ

theorem LetsFit.typed {fx : Effects} {body : Expr} {τ : Ty} : ∀ {ts : List (Name × Ty × Expr)} {Γ Δ : Ctx},
    LetsFit D scope fx Γ ts Δ → HasType D scope Δ fx body τ → HasType D scope Γ fx (Expr.lets ts body) τ
  | [], _, _, .nil, h => h
  | _ :: _, _, _, .cons hw he hf hs, h => .letIn hw he hf (hs.typed h)

theorem LetsFit.lookup_other {fx : Effects} {x : Name} : ∀ {ts : List (Name × Ty × Expr)} {Γ Δ : Ctx},
    LetsFit D scope fx Γ ts Δ → x ∉ ts.map (·.1) → Δ.lookup x = Γ.lookup x
  | [], _, _, .nil, _ => rfl
  | (t, _, _) :: ts, Γ, _, .cons _ _ _ hs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [hs.lookup_other h.2]
    simp [Ctx.lookup, Ctx.bind, List.lookup_cons, beq_false_of_ne h.1]

theorem LetsFit.lookup {fx : Effects} : ∀ {ts : List (Name × Ty × Expr)} {Γ Δ : Ctx}, LetsFit D scope fx Γ ts Δ →
    (ts.map (·.1)).Nodup → ∀ t ∈ ts, Δ.lookup t.1 = some ⟨t.2.1, false⟩
  | (t, τ, e) :: ts, _, _, .cons _ _ _ hs, hn, q, hq => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [hs.lookup_other hn.1]; simp [Ctx.lookup, Ctx.bind]
    · exact hs.lookup hn.2 q hq

/-- The fields of an update fit the record's: one written at its declared type, which the bound gives
it, and every other at the type that the base's own has. -/
theorem updated_fits {Δ : Ctx} {fx : Effects} {R b : Name} {args : List Ty} {r : RecordDecl} {written : List (Name × Name)}
    (hR : D.record? R = some r) (hl : args.length = r.typeParams.length)
    (hb : Δ.lookup b = some ⟨.record R args, false⟩)
    (hw : ∀ f t, written.lookup f = some t → ∃ τ, (r.fieldsAt args).lookup f = some τ ∧ Δ.lookup t = some ⟨τ, false⟩) :
    ∀ fs : List Name, (∀ f ∈ fs, ∃ τ, (r.fieldsAt args).lookup f = some τ) →
      FieldsFit D scope Δ fx (fs.map fun f => (f, updated b written f)) (r.fieldsAt args)
  | [], _ => .nil
  | f :: fs, h => by
    have hs := updated_fits (fx := fx) hR hl hb hw fs fun g hg => h g (.tail _ hg)
    obtain ⟨τ, hτ⟩ := h f (.head _)
    rw [List.map_cons]
    unfold updated
    split
    · rename_i t ht
      obtain ⟨τ', hτ', ht⟩ := hw f t ht
      exact .cons hτ' (.var ht) (.refl _) hs
    · exact .cons hτ (.field (.var hb) hR hl hτ) (.refl _) hs

/-- What a body writes in an update of a `P`: the fields are distinct ones of its bound, each given an
expression of its type at the instance `s`, and the temporaries are distinct names of their own. -/
structure Writes (s : TySubst) (P : TypeParam) (b : Name) (writes : List (Name × Name × Ty × Expr)) : Prop where
  fields : (writes.map (·.1)).Nodup
  temporaries : (b :: writes.map (·.2.1)).Nodup
  bound : ∀ w ∈ writes, ∃ T, P.fields.lookup w.1 = some T ∧ w.2.2.1 = T.substTys s

theorem lookup_of_mem {α : Type} : ∀ {l : List (Name × α)} {f : Name} {a : α}, l.lookup f = some a → (f, a) ∈ l
  | (g, c) :: l, f, a, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hg; cases h; rw [beq_iff_eq.1 hg]; exact .head _
    · exact .tail _ (lookup_of_mem h)

theorem lookup_self {α : Type} : ∀ {l : List (Name × α)}, ∀ f ∈ l.map Prod.fst, ∃ a, l.lookup f = some a
  | (g, a) :: l, f, h => by
    rw [List.lookup_cons]
    by_cases hg : f = g
    · exact ⟨a, by simp [hg]⟩
    · rw [beq_false_of_ne hg]
      exact lookup_self f ((List.mem_cons.1 h).resolve_left hg)

/-- **An update of a value of a type parameter has its type, at every instance**
(records.update and records.bound-fields): whatever record `R` at `args` the parameter `P` stands
for, which has the fields that its bound names, the update builds a record of that type, with the
fields that the body doesn't know copied. Its form is the calculus's own, so its evaluation order is
that of every update (records.update-fields).

Missing from records.update: an update in a generic body as it is checked, before an instance
replaces its type parameters. The calculus has no form for it, and the export leaves it out. -/
theorem boundedUpdate_typed {s : TySubst} (hs : s.Fits D scope scope') {P : TypeParam}
    (hP : P ∈ scope.types) {R : Name} {args : List Ty} {r : RecordDecl} (hσ : s.lookup P.name = some (.record R args))
    (hR : D.record? R = some r) (hl : args.length = r.typeParams.length)
    (hw₀ : (Ty.record R args).WellFormed scope') (hargs : ∀ τ ∈ args, τ.WellFormed scope') {Γ Δ : Ctx} {fx : Effects}
    {b : Name} {base : Expr} {writes : List (Name × Name × Ty × Expr)} (hws : Writes s P b writes)
    (hb : HasType D scope' Γ fx base ((Ty.param P.name).substTys s))
    (ht : LetsFit D scope' fx (Γ.bind b ⟨.record R args, false⟩) (writes.map (·.2)) Δ) :
    HasType D scope' Γ fx (.form .update (boundedUpdate R args r b base writes)) ((Ty.param P.name).substTys s) := by
  have hτ : (Ty.param P.name).substTys s = .record R args := by simp [Ty.substTys, hσ]
  rw [hτ] at hb ⊢
  obtain ⟨hnb, hnt⟩ := List.nodup_cons.1 hws.temporaries
  have hmap : (writes.map (·.2)).map (·.1) = writes.map (·.2.1) := by rw [List.map_map]; rfl
  have hbΔ : Δ.lookup b = some ⟨.record R args, false⟩ := by
    rw [ht.lookup_other (by rwa [hmap])]; simp [Ctx.lookup, Ctx.bind]
  -- A field written is one of the record's, at its type there.
  have hwrote : ∀ w ∈ writes, (r.fieldsAt args).lookup w.1 = some w.2.2.1 := by
    intro w hw
    obtain ⟨T, hT, e⟩ := hws.bound w hw
    rcases hs.records P hP _ hσ _ (lookup_of_mem hT) with ⟨_, _, r', h, hR', _, hf⟩ | ⟨_, _, h, _⟩
    · cases h; rw [hR] at hR'; cases hR'; rw [e]; exact hf
    · cases h
  have hfind : ∀ f t, (writes.map fun w => (w.1, w.2.1)).lookup f = some t → ∃ w ∈ writes, w.1 = f ∧ w.2.1 = t := by
    intro f t h
    obtain ⟨w, hw, e⟩ := List.mem_map.1 (lookup_of_mem h)
    exact ⟨w, hw, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
  have hfits := updated_fits (scope := scope') (fx := fx) (Δ := Δ) (written := writes.map fun w => (w.1, w.2.1)) hR hl hbΔ
    (fun f t h => by
      obtain ⟨w, hw, rfl, rfl⟩ := hfind f t h
      exact ⟨_, hwrote w hw, ht.lookup (by rwa [hmap]) _ (List.mem_map_of_mem hw)⟩)
    (r.fields.map Prod.fst) fun f hf => lookup_self f (by rwa [RecordDecl.names_fieldsAt])
  rw [List.map_map] at hfits
  refine .shaped (show Expr.Update _ from ?_) (.letIn hw₀ hb (.refl _) (ht.typed (.record hR hl hargs ?_ hfits)))
  · refine .mk (ws := writes.map (·.1)) hws.fields (by simp) (fun p hp => ?_) fun fe hfe => ?_
    · rw [hmap] at hp
      obtain ⟨w, hw, rfl⟩ : ∃ w ∈ writes, (w.1, w.2.1) = p := by
        rw [List.zip_map'] at hp; exact List.mem_map.1 hp
      have hmem : w.1 ∈ r.fields.map Prod.fst := by
        rw [← RecordDecl.names_fieldsAt r args]
        exact List.mem_map.2 ⟨_, lookup_of_mem (hwrote w hw), rfl⟩
      obtain ⟨f, hf, e⟩ := List.mem_map.1 hmem
      refine List.mem_map.2 ⟨f, hf, ?_⟩
      have hlk : (writes.map fun w => (w.1, w.2.1)).lookup w.1 = some w.2.1 := by
        obtain ⟨t, ht⟩ := lookup_self (l := writes.map fun w => (w.1, w.2.1)) w.1
          (by rw [List.map_map]; exact List.mem_map.2 ⟨w, hw, rfl⟩)
        obtain ⟨w', hw', e₁, rfl⟩ := hfind _ _ ht
        rw [ht, Names.same_key hws.fields hw' hw e₁]
      rw [e]; unfold updated; rw [hlk]
    · obtain ⟨f, _, rfl⟩ := List.mem_map.1 hfe
      rw [hmap]
      unfold Expr.UpdateField updated
      split
      · rename_i t h
        obtain ⟨w, hw, e₁, e₂⟩ := hfind _ _ h
        refine .inl ⟨t, ?_, rfl⟩
        rw [List.zip_map']; exact List.mem_map.2 ⟨w, hw, by rw [e₁, e₂]⟩
      · rename_i h
        refine .inr ⟨fun hmem => ?_, rfl⟩
        obtain ⟨t, ht⟩ := lookup_self (l := writes.map fun w => (w.1, w.2.1)) f.1 (by rw [List.map_map]; exact hmem)
        rw [h] at ht; cases ht
  · rw [List.map_map]; exact .refl _

/-! ## Examples

`fn renamed<P: { name: str, .. }>(p: P, to: str) -> P { { ..p, name: to } }`. -/

def person : RecordDecl := ⟨"Person", [("name", .str), ("age", .i64)], [], []⟩
def named : TypeParam := { name := "P", bounds := [], fields := [("name", .str)] }

/-- At `Person`, the update takes `name` from what is written and copies `age`, which the bound
doesn't name (records.update). -/
example : boundedUpdate "Person" [] person "b" (.var "p") [("name", "t", .str, .var "to")] =
    .letIn "b" (.record "Person" []) (.var "p") (.letIn "t" .str (.var "to")
      (.record "Person" [] [("name", .var "t"), ("age", .field (.var "b") "age")])) := by rfl

/-- With no field written, it is a copy of the base (records.update-fields). -/
example : boundedUpdate "Person" [] person "b" (.var "p") [] = .letIn "b" (.record "Person" []) (.var "p")
    (.record "Person" [] [("name", .field (.var "b") "name"), ("age", .field (.var "b") "age")]) := by rfl

/-- The body may write `name`. It may not write `age`, which the bound doesn't name (E0313), though
`Person` has it, nor `name` twice (E0316), nor `name` at another type (E0311). -/
example (s : TySubst) : Writes s named "b" [("name", "t", .str, .var "to")] :=
  ⟨by decide, by decide, fun w hw => by
    obtain rfl := List.mem_singleton.1 hw; exact ⟨.str, rfl, by simp [Ty.substTys]⟩⟩
example (s : TySubst) : ¬ Writes s named "b" [("age", "t", .i64, .int 3)] := fun h => by
  obtain ⟨_, hT, _⟩ := h.bound _ (.head _); simp [named, List.lookup_cons] at hT
example (s : TySubst) : ¬ Writes s named "b" [("name", "t", .str, .var "to"), ("name", "u", .str, .var "to")] :=
  fun h => absurd h.fields (by decide)
example (s : TySubst) : ¬ Writes s named "b" [("name", "t", .i64, .int 3)] := fun h => by
  obtain ⟨T, hT, e⟩ := h.bound _ (.head _)
  obtain rfl : .str = T := by simpa [named, List.lookup_cons] using hT
  simp [Ty.substTys] at e

end Stilt.Generics
