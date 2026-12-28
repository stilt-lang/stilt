import Stilt.Soundness.Patterns
import Stilt.Unreachable.Lists

/-!
# What the earlier arms leave

`leavesNone D fuel P Q τs` runs the usefulness algorithm (patterns.algorithm) on the rows `P` of
the earlier arms with the rows `Q` of the arm under test beside them: it says yes when each vector
of values of the types `τs` that a row of `Q` matches is one that a row of `P` matches, so that
`Q` matches nothing that `P` leaves (`leavesNone_sound`). It takes the first column apart as
`exhaustive` does, `Q` by the same constructors as `P`; integers and strings, whose constructors
no type lists, by the literals that `Q` writes, and by everything else together. When `Q` matches
nothing any more there is nothing to leave, which is what makes an arm unreachable where the arms
together aren't exhaustive.

It runs on fuel, and says no when the fuel runs out, or when it finds a value that `Q` may match
and `P` doesn't. That a no means that the arm can match some value isn't proved: that needs a value
of every type that has one.
-/

namespace Stilt

/-- The literals that the first patterns of the rows write. -/
def firstLits (Q : Rows) : List Lit :=
  Q.flatMap fun
    | p :: _ => p.lits
    | [] => []

/-- Whether every first pattern of the rows has `g`. -/
def firstAll (g : Pattern → Bool) (Q : Rows) : Bool :=
  Q.all fun
    | p :: _ => g p
    | [] => true

theorem firstAll_mem {g : Pattern → Bool} {Q : Rows} (h : firstAll g Q = true) {p : Pattern}
    {rest : List Pattern} (hp : p :: rest ∈ Q) : g p = true :=
  List.all_eq_true.1 h _ hp

theorem mem_firstLits {Q : Rows} {p : Pattern} {rest : List Pattern} (hp : p :: rest ∈ Q) {l : Lit}
    (hl : l ∈ p.lits) : l ∈ firstLits Q :=
  List.mem_flatMap.2 ⟨p :: rest, hp, hl⟩

/-- Whether the usefulness algorithm finds that the rows `Q` match nothing of the types that the
rows `P` leave. -/
def leavesNone (D : Decls) : Nat → Rows → Rows → List Ty → Bool
  | 0, _, _, _ => false
  | _ + 1, P, Q, [] => Q.isEmpty || P.any List.isEmpty
  | n + 1, P, Q, τ :: τs =>
    if Q.isEmpty || (τ :: τs).any D.uninhabited then true else if P.isEmpty then false else
    let step (f : Spec) (σs : List Ty) := leavesNone D n (specialize f P) (specialize f Q) (σs ++ τs)
    leavesNone D n (specialize defaultRow P) (specialize restRow Q) τs ||
    match τ with
    | .bool => step (boolRow true) [] && step (boolRow false) []
    | .unit => step unitRow []
    | .int _ | .str => (firstLits Q).all (fun l => step (litRow l) []) && step defaultRow []
    | .tuple σs => firstAll Pattern.notRecord Q && step (tupleRow σs.length) σs
    | .record R args =>
      match D.record? R with
      | some r => firstAll Pattern.notTuple Q &&
          step (recordRow (r.fields.map Prod.fst)) ((r.fieldsAt args).map Prod.snd)
      | none => false
    | .variant T args =>
      match D.variant? T with
      | some t => (t.ctorsAt args).all fun c => step (variantRow c.1 c.2.length) c.2
      | none => false
    | .list σ =>
      let m := max (firstListed P) (firstListed Q)
      (List.range (m + 1)).all (fun k => step (listRow k false) (List.replicate k σ)) &&
        step (listRow m true) (List.replicate m σ)
    | _ => false

section

variable {D : Decls} {η : REnv}

/-- The rows `Q` match nothing of the types `τs` that the rows `P` leave: each vector of values
that a plain row of `Q` matches, a row of `P` matches. -/
def LeavesNone (D : Decls) (η : REnv) (P Q : Rows) (τs : List Ty) : Prop :=
  ∀ vs : List Value, ValuesAt D η vs τs →
    (∃ row ∈ Q, patternsPlain row = true ∧ RowMatches row vs) → ∃ row ∈ P, RowMatches row vs

/-- A step that takes `v` apart into `ws`, the earlier rows by `f` and the arm's by `g`. -/
private theorem step_sound {G : Pattern → Prop} {f g : Spec} {v : Value} {ws vs : List Value}
    {P Q : Rows} {σs : List Ty} (hs : SpecSound f v ws) (hf : SpecFull G g v ws)
    (hG : ∀ p rest, p :: rest ∈ Q → G p)
    (h : LeavesNone D η (specialize f P) (specialize g Q) σs) (hvs : ValuesAt D η (ws ++ vs) σs)
    (hq : ∃ row ∈ Q, patternsPlain row = true ∧ RowMatches row (v :: vs)) :
    ∃ row ∈ P, RowMatches row (v :: vs) :=
  hs.lift (h _ hvs (hf.lift hG hq))

private theorem uninhabited_none (hD : D.WellFormed) : ∀ {τs : List Ty} {vs : List Value},
    τs.any D.uninhabited = true → ¬ ValuesAt D η vs τs
  | [], _, h, _ => by simp at h
  | τ :: τs, _, h, .cons hv hvs => by
    rw [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Decls.uninhabited_sound h (hv.inhabited hD _ _ rfl)
    · exact uninhabited_none hD h hvs

/-- What the algorithm says yes to is so: the rows `Q` match nothing that the rows `P` leave. -/
theorem leavesNone_sound (hD : D.WellFormed) : ∀ (n : Nat) {P Q : Rows} {τs : List Ty},
    leavesNone D n P Q τs = true → LeavesNone D η P Q τs
  | 0, _, _, _, h => by simp [leavesNone] at h
  | n + 1, P, Q, [], h => by
    intro vs hvs ⟨row, hrow, _, hm⟩
    cases hvs
    simp only [leavesNone, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at h
    rcases h with rfl | ⟨r, hr, rfl⟩
    · exact nomatch hrow
    · exact ⟨[], hr, rowMatches_nil⟩
  | n + 1, P, Q, τ :: τs, h => by
    intro vs hvs hq
    have ih := fun {P Q τs} => leavesNone_sound hD n (P := P) (Q := Q) (τs := τs)
    rw [leavesNone] at h
    split at h
    · rename_i h'
      rcases (Bool.or_eq_true _ _).mp h' with h' | h'
      · obtain ⟨row, hrow, _⟩ := hq
        rw [List.isEmpty_iff.1 h'] at hrow
        exact nomatch hrow
      · exact absurd hvs (uninhabited_none hD h')
    split at h
    · exact nomatch h
    cases hvs with | cons hv hvs => _
    rename_i v vs
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact step_sound (defaultRow_sound v) (restRow_full v) (fun _ _ _ => trivial) (ih h) hvs hq
    cases τ with
    | bool =>
      simp only [Bool.and_eq_true, List.nil_append] at h
      obtain ⟨b, rfl⟩ := hv.bool_inv
      cases b
      · exact step_sound (boolRow_sound false) (boolRow_full false) (fun _ _ _ => trivial) (ih h.2) hvs hq
      · exact step_sound (boolRow_sound true) (boolRow_full true) (fun _ _ _ => trivial) (ih h.1) hvs hq
    | unit =>
      obtain rfl := hv.unit_inv
      exact step_sound unitRow_sound unitRow_full (fun _ _ _ => trivial) (ih h) hvs hq
    | int k =>
      obtain ⟨m, rfl, -⟩ := hv.int_inv
      exact lits_sound (.int m) h ih hvs hq
    | str =>
      obtain ⟨s, rfl⟩ := hv.str_inv
      exact lits_sound (.str s) h ih hvs hq
    | tuple σs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨ws, rfl, hws⟩ := hv.tuple_inv
      have hw := ValuesAt.of_elems hws
      have h₂ := h.2
      rw [← hw.length] at h₂
      exact step_sound (tupleRow_sound ws) (tupleRow_full ws) (fun _ _ => firstAll_mem h.1) (ih h₂)
        (hw.append hvs) hq
    | record R args =>
      obtain ⟨r, fields, rfl, hR, -, hfs⟩ := hv.record_inv
      simp only [hR, Bool.and_eq_true] at h
      obtain ⟨hn, hw⟩ := Fields.Typed.at η _ _ (hD.fieldsClosed _ (Decls.mem_of_record? hR)) hfs
      have hw' := hw.append hvs
      simp only [Function.comp_def] at hw'
      have h₂ := h.2
      rw [← hn] at h₂
      exact step_sound (recordRow_sound R fields) (recordRow_full R fields
          (hn ▸ hD.fieldNames _ (Decls.mem_of_record? hR))) (fun _ _ => firstAll_mem h.1) (ih h₂)
        (by simpa [RecordDecl.fieldsAt, RecordDecl.typeArgs, Function.comp_def] using hw') hq
    | variant T args =>
      obtain ⟨t, C, τs', payload, rfl, hT, -, hC, hp⟩ := hv.variant_inv
      simp only [hT, List.all_eq_true] at h
      have hmem := List.mem_of_lookup hC
      have hw := hp.at η _ _ (hD.payloadsClosed _ (Decls.mem_of_variant? hT) _ hmem)
      have h := h (C, τs'.map (Ty.substTys (t.typeArgs args))) (List.mem_map_of_mem hmem)
      have hl : payload.length = τs'.length := by simpa using hw.length
      simp only [List.length_map] at h
      rw [← hl] at h
      exact step_sound (variantRow_sound T C payload) (variantRow_full T C payload)
        (fun _ _ _ => trivial) (ih h) (hw.append hvs) hq
    | list σ =>
      obtain ⟨xs, rfl, hxs⟩ := hv.list_inv
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      by_cases hm : xs.length ≤ max (firstListed P) (firstListed Q)
      · exact step_sound (listRow_sound xs) (listRow_full xs) (fun _ _ _ => trivial)
          (ih (h.1 xs.length (by omega))) ((ValuesAt.of_replicate hxs).append hvs) hq
      · have hw := ValuesAt.of_replicate (vs := xs.take (max (firstListed P) (firstListed Q)))
          fun u hu => hxs u (List.mem_of_mem_take hu)
        rw [List.length_take, Nat.min_eq_left (by omega)] at hw
        exact step_sound (listRow_long_sound _ xs (by omega)) (listRow_long_full _ xs (by omega))
          (fun _ _ h => Nat.le_trans (listed_le_firstListed h) (Nat.le_max_right _ _)) (ih h.2)
          (hw.append hvs) hq
    | _ => exact nomatch h
where
  /-- The step for a type whose constructors aren't listed, by the literals of `Q`. -/
  lits_sound {n : Nat} {P Q : Rows} {τs : List Ty} {vs : List Value} (l : Lit)
      (h : ((firstLits Q).all (fun l => leavesNone D n (specialize (litRow l) P)
          (specialize (litRow l) Q) ([] ++ τs)) &&
        leavesNone D n (specialize defaultRow P) (specialize defaultRow Q) ([] ++ τs)) = true)
      (ih : ∀ {P Q : Rows} {τs : List Ty}, leavesNone D n P Q τs = true → LeavesNone D η P Q τs)
      (hvs : ValuesAt D η vs τs)
      (hq : ∃ row ∈ Q, patternsPlain row = true ∧ RowMatches row (l.value :: vs)) :
      ∃ row ∈ P, RowMatches row (l.value :: vs) := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.nil_append] at h
    by_cases hl : l ∈ firstLits Q
    · exact step_sound (litRow_sound l) (litRow_full l) (fun _ _ _ => trivial) (ih (h.1 l hl)) hvs hq
    · exact step_sound (defaultRow_sound l.value) (defaultRow_full l)
        (fun _ _ hp hl' => hl (mem_firstLits hp hl')) (ih h.2) hvs hq

end

end Stilt
