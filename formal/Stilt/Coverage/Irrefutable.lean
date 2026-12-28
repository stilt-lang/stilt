import Stilt.Soundness.Patterns
import Stilt.Typing.Else

/-!
# Irrefutable patterns match every value

A pattern is irrefutable by its form alone (`Pattern.Irrefutable`, patterns.irrefutable-positions).
`irrefutable_matches` proves what the form promises: an irrefutable pattern that fits a type matches
every value of it. So a `let`, a `for` head and a closure parameter, which take irrefutable
patterns only, never fail to match.
-/

namespace Stilt.Coverage

variable {D : Decls} {η : REnv}

theorem lookup_single {α : Type} {l : List (Name × α)} (h : l.length = 1) {C C' : Name} {a a' : α}
    (ha : l.lookup C = some a) (ha' : l.lookup C' = some a') : C = C' := by
  obtain ⟨⟨c, x⟩, rfl⟩ := List.length_eq_one_iff.1 h
  have : ∀ {C : Name} {a : α}, [(c, x)].lookup C = some a → C = c := by
    intro C a h
    by_cases hc : C = c
    · exact hc
    · rw [List.lookup_cons, beq_false_of_ne hc] at h; exact nomatch h
  exact (this ha).trans (this ha').symm

mutual

/-- **An irrefutable pattern matches every value of its type** (patterns.irrefutable-positions). -/
theorem irrefutable_matches (hD : D.WellFormed) : ∀ {p : Pattern} {τ : Ty} {σs : List Ty}, PatFits D p τ σs →
    p.Irrefutable D → ∀ {v : Value}, Value.Typed D v (τ.close η) → (p.matchOn v).isSome = true
  | _, _, _, .wild, _, _, _ | _, _, _, .bind, _, _, _ => rfl
  | _, _, _, .unit, _, _, hv => by rw [Value.Typed.unit_inv hv]; rfl
  | _, _, _, .int _, h, _, _ | _, _, _, .bool, h, _, _ | _, _, _, .str, h, _, _
  | _, _, _, .const .., h, _, _ => nomatch h
  | _, _, _, .tuple hps, .tuple h, _, hv => by
    obtain ⟨ws, rfl, hws⟩ := hv.tuple_inv
    simp only [Value.tuple, Pattern.matchOn, positions, map_snd_positionsFrom]
    exact irrefutable_all hD hps h (ValuesAt.of_elems hws)
  | _, _, _, .record hR _ _ hfps, .record h, _, hv => by
    obtain ⟨r, fields, rfl, hR', -, hfs⟩ := hv.record_inv
    obtain rfl := Option.some.inj (hR.symm.trans hR')
    exact irrefutable_fields hD (hD.fieldsClosed _ (Decls.mem_of_record? hR)) hfps h hfs
  | _, _, _, .variant hT _ hC hps, .variant hT₁ hone h, _, hv => by
    obtain ⟨t, C', τs', payload, rfl, hT', -, hC', hp⟩ := hv.variant_inv
    obtain rfl := Option.some.inj (hT.symm.trans hT')
    obtain rfl := Option.some.inj (hT.symm.trans hT₁)
    obtain ⟨τs₀, hC₀, rfl⟩ := VariantDecl.exists_lookup_ctorsAt hC
    obtain rfl := lookup_single hone hC₀ hC'
    obtain rfl := Option.some.inj (hC₀.symm.trans hC')
    simp only [Pattern.matchOn, ↓reduceIte]
    exact irrefutable_all hD hps h (hp.at η _ _ (hD.payloadsClosed _ (Decls.mem_of_variant? hT) _
      (List.mem_of_lookup hC₀)))
  | _, _, _, .or hp _ _, .orLeft h, v, hv => by
    have := irrefutable_matches hD hp h hv
    simp only [Pattern.matchOn]
    split
    · rfl
    · rename_i hn; rw [hn] at this; exact nomatch this
  | _, _, _, .or _ hq _, .orRight h, v, hv => by
    have := irrefutable_matches hD hq h hv
    simp only [Pattern.matchOn]
    split
    · rfl
    · exact this
  | _, _, _, .list (r := r) _, .rest h, _, hv => by
    obtain ⟨vs, rfl, -⟩ := hv.list_inv
    cases r <;> first | exact absurd rfl h | (cases vs <;> rfl)

theorem irrefutable_all (hD : D.WellFormed) : ∀ {ps : List Pattern} {τs σs : List Ty}, PatsFit D ps τs σs →
    (∀ p ∈ ps, p.Irrefutable D) → ∀ {vs : List Value}, ValuesAt D η vs τs → (matchOnAll ps vs).isSome = true
  | _, _, _, .nil, _, _, .nil => rfl
  | _, _, _, .cons hp hps, h, _, .cons hv hvs => by
    have h₁ := irrefutable_matches hD hp (h _ List.mem_cons_self) hv
    have h₂ := irrefutable_all hD hps (fun p hp => h p (List.mem_cons_of_mem _ hp)) hvs
    obtain ⟨us, h₁⟩ := Option.isSome_iff_exists.1 h₁
    obtain ⟨us', h₂⟩ := Option.isSome_iff_exists.1 h₂
    simp only [matchOnAll, h₁, h₂, Option.isSome_some]

theorem irrefutable_fields (hD : D.WellFormed) : ∀ {declared : List (Name × Ty)} {names : List Name}
    {args : List Ty} {fps : List (Name × Pattern)} {σs : List Ty}, (∀ f ∈ declared, f.2.Closed) →
    FieldPatsFit D (declared.map (Prod.map id (Ty.substTys (names.zip args)))) fps σs →
    (∀ f ∈ fps, f.2.Irrefutable D) → ∀ {fields : List (Name × Value)},
      Fields.Typed D fields declared (names.zip (closeTys η args)) → (matchOnFields fps fields).isSome = true
  | _, _, _, _, _, _, .nil, _, _, _ => rfl
  | declared, names, args, _, _, hc, .cons (τ := τ) hl hp hfps, h, fields, hfs => by
    rw [lookup_map_snd] at hl
    cases hl₀ : declared.lookup _ with
    | none => rw [hl₀] at hl; exact nomatch hl
    | some τ₀ =>
      rw [hl₀] at hl
      obtain rfl := Option.some.inj hl
      obtain ⟨v, hv, hvt⟩ := hfs.lookup hl₀
      have hvt' : Value.Typed D v ((τ₀.substTys (names.zip args)).close η) :=
        (hc _ (mem_of_lookup hl₀)).close_substTys names args η ▸ hvt
      obtain ⟨us, h₁⟩ := Option.isSome_iff_exists.1
        (irrefutable_matches hD hp (h _ List.mem_cons_self) hvt')
      obtain ⟨us', h₂⟩ := Option.isSome_iff_exists.1
        (irrefutable_fields hD hc hfps (fun f hf => h f (List.mem_cons_of_mem _ hf)) hfs)
      simp only [matchOnFields, hv, h₁, h₂, Option.isSome_some]

end

/-- `type T = | A(i64) | B(i64)`. -/
private def two : VariantDecl := { name := "T", ctors := [("A", [.i64]), ("B", [.i64])], typeParams := [] }

/-- `A(x) | B(x)` is refutable, though it matches every value of a type with no other variant
(patterns.irrefutable-positions). -/
example : let p := Pattern.or (.variant "T" "A" [.bind "x"]) (.variant "T" "B" [.bind "x"])
    ¬ p.Irrefutable ⟨[], [two], [], [], [], [], [], []⟩ ∧
      ∀ v n, v = .variant "T" "A" [.int n] ∨ v = .variant "T" "B" [.int n] → (p.matchOn v).isSome = true := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h with
    | orLeft h | orRight h => cases h with
      | variant ht hone _ => cases ht; exact absurd hone (by decide)
  · rintro v n (rfl | rfl) <;> rfl

end Stilt.Coverage
