import Stilt.Counts.Translate.Parts
import Stilt.Soundness.Ops

/-!
# Values that are read whole, and made

`Rep.decode`: what stands for a value of a type is a tree, and `decode` reads the value back from
it. `Rep.encode`: the tree that `encode` gives for a value that an operation makes stands for it.
`applied_ok` puts them together: an operation applied to trees gives the tree of what the calculus
says.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put)

variable {D : Known} {σ τ : Ty} {τs gs : List Ty} {v : Value} {vs : List Value} {w : Val}
  {ws : List Val} {o : Op} {r n : Nat} {R : List Val}

/-! ## Read back -/

theorem decodes_of : ∀ {τs : List Ty} {vs : List Value} {ws : List Val}, vs.length = τs.length →
    vs.length = ws.length →
    (∀ (i : Nat) τ v w, τs[i]? = some τ → vs[i]? = some v → ws[i]? = some w →
      ∃ t : Tree, w = t.val ∧ decode D t τ = some v) →
    ∃ ts : List Tree, ws = treeVals ts ∧ decodes D ts τs = some vs
  | [], [], [], _, _, _ => ⟨[], rfl, rfl⟩
  | τ :: τs, v :: vs, w :: ws, h₁, h₂, h => by
    obtain ⟨t, rfl, ht⟩ := h 0 τ v w rfl rfl rfl
    obtain ⟨ts, rfl, hts⟩ := decodes_of (τs := τs) (vs := vs) (ws := ws) (by simpa using h₁)
      (by simpa using h₂) fun i τ v w hτ hv hw => h (i + 1) τ v w (by simpa using hτ)
        (by simpa using hv) (by simpa using hw)
    exact ⟨t :: ts, rfl, by simp only [decodes, ht, hts]; rfl⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp at h
  | _, [], _ :: _, _, h, _ | _, _ :: _, [], _, h, _ => by simp at h

theorem treeVals_length (ts : List Tree) : (treeVals ts).length = ts.length := by
  rw [treeVals_eq, List.length_map]

/-- **What stands for a value is a tree, from which `decode` reads the value.** -/
theorem Rep.decode (h : Rep D τ v w) :
    ∃ t : Tree, w = t.val ∧ Translate.decode D t τ = some v := by
  induction h with
  | @int k n h => exact ⟨.num (.ofInt n), rfl, by simp only [Translate.decode, wrap_ofInt h]⟩
  | str s => exact ⟨.node (bytes s), rfl, by simp only [Translate.decode, string_bytes]⟩
  | bool b => exact ⟨.num (if b then 1 else 0), rfl, by cases b <;> rfl⟩
  | unit => exact ⟨.num 0, rfl, rfl⟩
  | @list τ vs ws hl _ ih =>
    obtain ⟨ts, rfl, hts⟩ := decodes_of (τs := List.replicate vs.length τ) (by simp) hl
      fun i τ' v w ht hv hw => by
        obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? ht)
        exact ih i v w hv hw
    rw [treeVals_length] at hl
    exact ⟨.node ts, rfl, by simp only [Translate.decode, partTypes, ← hl, hts]; rfl⟩
  | @record σ N fs us ws hd hn hl _ ih =>
    have hlen : us.length = fs.length := by simpa using congrArg List.length hn
    obtain ⟨ts, rfl, hts⟩ := decodes_of (τs := fs.map (·.2)) (vs := us.map (·.2)) (by simp [hlen])
      (by simpa using hl) ih
    refine ⟨.node ts, rfl, ?_⟩
    have hz : (fs.map (·.1)).zip (us.map (·.2)) = us := by
      rw [← hn]; exact (List.zip_of_prod rfl rfl).symm
    have he : Translate.decode D (.node ts) σ =
        (decodes D ts (fs.map (·.2))).bind fun vs => some (.record N ((fs.map (·.1)).zip vs)) := by
      cases σ <;> first
        | (cases hd; done)
        | (cases hd; rfl)
        | (simp only [Translate.decode, partTypes, hd]
           congr 1; funext vs; simp only [gather, hd, Option.map_some])
    rw [he, hts, Option.bind_some, hz]
  | @variant T C args τs k vs ws hc hτ hl _ ih =>
    obtain ⟨ts, rfl, hts⟩ := decodes_of hτ hl ih
    refine ⟨.node (.num (.ofNat k) :: ts), rfl, ?_⟩
    simp only [ctorAt, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
      Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨d, hd, k', hk, c, hc, hm, rfl, rfl⟩ := hc
    have hi : (Int64.ofNat k').toInt = k' :=
      Int64.toInt_ofNat_of_lt (Nat.lt_trans hm (by decide))
    have hw : IntTy.i64.wrap (Int64.ofNat k').toInt = k' := by
      rw [Coverage.wrap_self (contains_toInt _), hi]
    have hC : c.1 = C := by
      obtain ⟨h, he, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
      rw [List.getElem?_eq_getElem h] at hc; cases hc; exact eq_of_beq he
    have h₁ : partTypes D (.variant T args) (.num (.ofNat k') :: ts) = .i64 :: c.2 := by
      simp only [partTypes, hi, Int.toNat_natCast, hd, Option.bind_some, hc]
    have h₂ : decodes D (.num (.ofNat k') :: ts) (.i64 :: c.2) = some (.int k' :: vs) := by
      rw [decodes, hts, show Translate.decode D (.num (.ofNat k')) .i64 = some (.int k') by
        rw [← hw]; rfl]
      rfl
    show (decodes D _ (partTypes D (.variant T args) _)).bind _ = _
    rw [h₁, h₂, Option.bind_some]
    simp only [gather, Int.toNat_natCast, hd, Option.bind_some, hc, Option.map_some, hC]

  | @fn k L ρ v vs ws hv hm hc hs hl _ ih =>
    obtain ⟨ts, rfl, hts⟩ := decodes_of (by rw [List.length_map]; exact hc) hl ih
    refine ⟨.node (.num (.ofNat (k + 1)) :: ts), rfl, ?_⟩
    have hi : (Int64.ofNat (k + 1)).toInt = (k + 1 : Nat) :=
      Int64.toInt_ofNat_of_lt (Nat.lt_trans hm (by decide))
    have hw : IntTy.i64.wrap (Int64.ofNat (k + 1)).toInt = (k + 1 : Nat) := by
      rw [Coverage.wrap_self (contains_toInt _), hi]
    have h₁ : partTypes D (.fn (L.params.map Param.sig) L.result ρ) (.num (.ofNat (k + 1)) :: ts) =
        .i64 :: L.caps.map (·.2) := by
      simp only [partTypes, hi, Int.toNat_natCast, Nat.add_sub_cancel, hv.code]
    have h₂ : decodes D (.num (.ofNat (k + 1)) :: ts) (.i64 :: L.caps.map (·.2)) =
        some (.int (k + 1 : Nat) :: vs) := by
      rw [decodes, hts, show Translate.decode D (.num (.ofNat (k + 1))) .i64 =
        some (.int (k + 1 : Nat)) by rw [← hw]; rfl]
      rfl
    show (decodes D _ (partTypes D (.fn ..) _)).bind _ = _
    rw [h₁, h₂, Option.bind_some]
    simp only [gather, Int.toNat_natCast, Nat.add_sub_cancel]
    cases hv with
    | function hd => simp only [hd]
    | @closure _ captured hk hL hn =>
      rw [List.getElem?_eq_none_iff.2 hk]
      simp only [hL, Option.map_some, ← hn]
      have hz : (captured.map (·.1)).zip (captured.map (·.2)) = captured :=
        (List.zip_of_prod rfl rfl).symm
      rw [hz]

/-- Registers that hold values are read whole. -/
theorem Holds.reads (σs : List Val) : ∀ {τs : List Ty} {vs : List Value} {r : Nat},
    Holds D r τs vs R → ∃ ts, Counts.reads byValue σs R (List.range' r τs.length) = .ok ts ∧
      decodes D ts τs = some vs
  | [], vs, r, h => by cases h.nil_inv; exact ⟨[], rfl, rfl⟩
  | τ :: τs, vs, r, h => by
    obtain ⟨v, vs, rfl, hv, h⟩ := h.uncons
    obtain ⟨t, ht, hd⟩ := hv.decode
    obtain ⟨ts, hts, hds⟩ := h.reads σs
    refine ⟨t :: ts, ?_, by simp only [decodes, hd, hds]; rfl⟩
    have h₁ : byValue.whole σs (look R r) = .ok t := by rw [ht]; exact t.whole_val
    simp only [List.length_cons, List.range'_succ, Counts.reads, h₁]
    change (do return t :: (← Counts.reads byValue σs R (List.range' (r + 1) τs.length))) = _
    rw [hts]; rfl

/-! ## Made -/

theorem encodes_eq (vs : List Value) : encodes vs = vs.map encode := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [encodes, ih]; rfl

/-- Values of the types that operations make are typed as the calculus types them. -/
theorem Rep.typed {η : REnv} : ∀ {τ : Ty} {v : Value} {w : Val}, made τ = true → Rep D τ v w →
    Value.Typed D v (τ.close η)
  | .int k, _, _, _, h => by obtain ⟨n, hn, rfl, _⟩ := h.ints_inv; exact .int hn
  | .bool, _, _, _, h => by obtain ⟨b, rfl, _⟩ := h.bool_inv; exact .bool
  | .str, _, _, _, h => by obtain ⟨s, rfl, _⟩ := h.str_inv; exact .str
  | .list τ, _, _, hm, h => by
    obtain ⟨vs, ws, rfl, _, hl, hs⟩ := h.list_inv
    refine .list fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact Rep.typed (τ := τ) hm (hs i _ _ (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem (hl ▸ hi)))

/-- **What `encode` gives for a value stands for it**, at a type that operations make. -/
theorem Rep.encode {η : REnv} : ∀ {τ : Ty} {v : Value}, made τ = true →
    Value.Typed D v (τ.close η) → Rep D τ v (Translate.encode v).val
  | .int k, _, _, h => by obtain ⟨n, rfl, hn⟩ := h.int_inv; exact .int hn
  | .bool, _, _, h => by
    obtain ⟨b, rfl⟩ := h.bool_inv
    cases b
    · exact .bool false
    · exact .bool true
  | .str, _, _, h => by obtain ⟨s, rfl⟩ := h.str_inv; exact .str s
  | .list τ, _, hm, h => by
    obtain ⟨vs, rfl, hs⟩ := h.list_inv
    refine .list (by rw [treeVals_length, encodes_eq, List.length_map]) fun i v w hv hw => ?_
    rw [treeVals_eq, encodes_eq, List.map_map, List.getElem?_map, hv] at hw
    cases hw
    exact Rep.encode (τ := τ) hm (hs v (List.mem_of_getElem? hv))

theorem Holds.typed {η : REnv} : ∀ {τs : List Ty} {vs : List Value} {r : Nat},
    (∀ τ ∈ τs, made τ = true) → Holds D r τs vs R → ValuesAt D η vs τs
  | [], _, _, _, h => by cases h.nil_inv; exact .nil
  | τ :: τs, _, _, hm, h => by
    obtain ⟨v, vs, rfl, hv, h⟩ := h.uncons
    exact .cons (hv.typed (hm τ List.mem_cons_self))
      (h.typed fun σ hσ => hm σ (List.mem_cons_of_mem _ hσ))

theorem boundsOf_some {lo hi : Int} {k : IntTy} (h : boundsOf lo hi = some k) :
    k.min = lo ∧ k.max = hi := by simpa using List.find?_some h

/-- `madeSig` gives the types of the operation's signature. -/
theorem madeSig_sig (h : madeSig gs n o = some (τs, τ)) :
    o.Sig τs τ ∧ (∀ k, o ≠ .world k) ∧ o.keyTypes τs τ = [] ∧ o.valueArg? = none ∧
      made τ = true ∧ ∀ σ ∈ τs, made σ = true := by
  unfold madeSig at h
  split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨by repeat constructor, nofun, rfl, rfl, rfl, by simp [made]⟩)
    | (cases h; rename_i m k
       exact ⟨.intMethod, nofun, rfl, rfl, rfl, by cases m.second k <;> simp [made]⟩)
    | (obtain ⟨hc, h⟩ := ensure_some.1 h; cases h
       exact ⟨by first | exact .neg hc | exact .convert hc.1 hc.2, nofun, rfl, rfl, rfl,
         by simp [made]⟩)
    | (obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 h; cases h
       obtain ⟨rfl, rfl⟩ := boundsOf_some hk
       exact ⟨.list .checked, nofun, rfl, rfl, rfl, by simp [made]⟩)
    | skip
  · split at h <;> cases h
    exact ⟨.list .range, nofun, rfl, rfl, rfl, by simp [made]⟩
  · split at h
    · obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 h; cases h
      obtain ⟨rfl, rfl⟩ := boundsOf_some hk
      exact ⟨.list .narrow, nofun, rfl, rfl, rfl, by simp [made]⟩
    · cases h

end Translate

end Counts

end Stilt
