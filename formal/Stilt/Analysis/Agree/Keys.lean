import Stilt.Analysis.Agree.Scopes
import Stilt.Panics.Stored

/-!
# Keys of maps

The release run meets what the analysis says of keys (facts.map-keys): `m.contains(k)` that is
true leaves the map that `m` holds with the key (`agree_keyRes`), a store `m = m.insert(k, v)`
leaves it with `k` and with every key it had whose binding the store doesn't write
(`agree_storeKeys`), and a read `m[k]` of a key the facts know present finds it, so its check of
`missing-key` never fails (`keyProved_ok`).
-/

namespace Stilt

/-- A key whose term the facts bound below by 1 is present. -/
theorem present_of_bound {fr : Copy.Frame} {st : List Value} {v : Value} {m : Name} {k : KeyTerm}
    {c : Int} (h : fr.nu st v .zero - fr.nu st v (.has m k) ≤ c) (hc : c ≤ -1) :
    (Known.has m k).Holds fr := by
  rw [← KeyTerm.present_iff]
  cases hp : k.present fr m
  · simp [Copy.Frame.nu, hp] at h; omega
  · rfl

theorem Facts.Holds.present_of {F : Facts} {fr : Copy.Frame} {st : List Value} {v : Value}
    {m : Name} {k : KeyTerm} (h : F.Holds (fr.nu st v)) (hk : F.hasKey m k = true) :
    (Known.has m k).Holds fr := by
  simp only [Facts.hasKey, Option.any_eq_true, decide_eq_true_eq] at hk
  obtain ⟨c, hb, hc⟩ := hk
  exact present_of_bound (h.bound hb) hc

theorem Diff.present_holds {fr : Copy.Frame} {st : List Value} {v : Value} {m : Name}
    {k : KeyTerm} (h : (Known.has m k).Holds fr) : (Diff.present m k).Holds (fr.nu st v) := by
  simp [Diff.Holds, Diff.present, Copy.Frame.nu, KeyTerm.present_iff.mpr h]

theorem mem_keptKeys {F : Facts} {x : Name} {W : List Name} {d : Diff} (h : d ∈ keptKeys F x W) :
    ∃ k c, (⟨.zero, .has x k, c⟩ : Diff) ∈ F.diffs ∧ c ≤ -1 ∧ x ∉ k.reads ∧
      (∀ y ∈ k.reads, y ∉ W) ∧ d = Diff.present x k := by
  simp only [keptKeys, List.mem_filterMap] at h
  obtain ⟨⟨t, u, c⟩, hd0, he⟩ := h
  simp only at he
  split at he
  · split at he
    · rename_i m k hc
      cases he
      obtain ⟨rfl, hc⟩ := hc
      exact ⟨k, c, hd0, hc.1, hc.2.1, hc.2.2, rfl⟩
    · cases he
  · cases he

theorem mem_aliasedKeys {F : Facts} {x y : Name} {d : Diff} (h : d ∈ aliasedKeys F x y) :
    ∃ m c, (⟨.zero, .has m (.var y), c⟩ : Diff) ∈ F.diffs ∧ m ≠ x ∧ c ≤ -1 ∧
      d = Diff.present m (.var x) := by
  simp only [aliasedKeys, List.mem_filterMap] at h
  obtain ⟨⟨t, u, c⟩, hd0, he⟩ := h
  simp only at he
  split at he
  · split at he
    · rename_i m z hc
      cases he
      obtain ⟨rfl, hc⟩ := hc
      exact ⟨m, c, hd0, hc.1, hc.2, rfl⟩
    · cases he
  · cases he

theorem Entries.has_insert_of {k v x : Value} {es : List (Value × Value)}
    (h : Entries.has x es = true) : Entries.has x (Entries.insert k v es) = true := by
  unfold Entries.insert
  split
  · unfold Entries.has at h ⊢
    obtain ⟨e, he, hp⟩ := List.any_eq_true.1 h
    refine List.any_eq_true.2 ⟨if k.keyEq e.1 then (e.1, v) else e, List.mem_map_of_mem he, ?_⟩
    split <;> simpa using hp
  · unfold Entries.has at h ⊢
    simp [List.any_append, h]

variable {D : Decls} {w : WriteBack}

/-- A store `m = m.insert(k, v)` keeps every key that the map had whose binding is neither `m`
nor one that `v` writes. -/
theorem eval_insert_keeps {n : Nat} {m : Name} {k v : Expr} {kt k' : KeyTerm}
    (hk : k.keyTerm? = some kt) (hm : m ∉ k'.reads) (hv : ∀ y ∈ k'.reads, y ∉ v.writes)
    {s s' : Copy.State} {u : Value} (hh : (Known.has m k').Holds s.1)
    (h : (eval D (Copy.memoryWith w) n (.assign ⟨m, []⟩ (.op (.map .insert) [.var m, k, v]))
      s).Reaches u s') : (Known.has m k').Holds s'.1 := by
  cases n with
  | zero => cases h
  | succ n =>
    change (Eval.assign (Copy.memoryWith w) (eval D (Copy.memoryWith w) n) m []
      (.op (.map .insert) [.var m, k, v]) s).Reaches _ _ at h
    unfold Eval.assign Eval.path at h
    obtain ⟨p, s₀, h₀, h₁⟩ := Eval.bind_reaches h
    obtain ⟨rfl, rfl⟩ := Eval.pure_reaches h₀
    obtain ⟨mv', s₁, h₂, h₃⟩ := Eval.bind_reaches h₁
    obtain ⟨_, s₂, h₄, h₅⟩ := Eval.bind_reaches h₃
    obtain ⟨rfl, rfl⟩ := Eval.pure_reaches h₅
    obtain ⟨n', vs, hl, ha⟩ := eval_op_reaches h₂ (fun _ h => by cases h)
    obtain ⟨mv, t₁, kv, t₂, vv, hr₁, hr₂, hr₃, rfl⟩ := Eval.list_triple_reaches hl
    obtain ⟨e₁, hmv⟩ := eval_var_reaches hr₁
    obtain ⟨e₂, -⟩ := eval_key_reaches hk hr₂
    subst e₁ e₂
    have kk := (hr₃.keeps (eval_keeps D w n' v v.writes v.resizes (List.Subset.refl _)
      (List.Subset.refl _) _)).2
    obtain ⟨mv0, kv0, es0, d0, hm0, hk0, hmap0, hhas0⟩ := hh
    rw [hm0] at hmv
    cases hmv
    simp only [Op.apply, MapOp.apply, onMap] at ha
    split at ha
    · rename_i es d hmap
      rw [hmap0] at hmap
      simp only [Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      split at ha
      · simp only [Except.ok.injEq] at ha
        subst ha
        simp only [Eval.update, Eval.Keeps.memoryWith_write] at h₄
        unfold Copy.write at h₄
        cases hm₁ : s₁.1.lookup m with
        | none =>
          simp only [hm₁] at h₄
          exact nomatch h₄
        | some old =>
          simp only [hm₁, Value.set, Functor.map, Except.map] at h₄
          obtain ⟨-, rfl⟩ := h₄.inv
          refine ⟨_, kv0, _, d0, lookup_assocSet_self _ _ _ (by simp [hm₁]), ?_,
            Value.map?_mapOf _ _, Entries.has_insert_of hhas0⟩
          cases k' with
          | var y =>
            simp only [KeyTerm.reads, List.mem_singleton, forall_eq] at hm hv
            simp only [KeyTerm.value] at hk0 ⊢
            rw [lookup_assocSet_ne _ _ (Ne.symm hm), kk.lookup hv, hk0]
          | int _ | bool _ | str _ => exact hk0
      · cases ha
    · cases ha

local notation "M" => Copy.memoryWith w

/-- The binding of an integer to a binding `y`: the keys it makes present are (facts.map-keys). -/
theorem aliasKeys_holds {n : Nat} {L : Bool} {d : Nat} {F : Facts} {x : Name} {τ : Ty}
    {init : Expr} {st : List Value} {s s₁ : Copy.State} {v : Value}
    (hF : F.Holds (s.1.nu st .unit)) (hv : (an L d F init).Done st v s₁)
    (hr : (eval D M n init s).Reaches v s₁) :
    (aliasKeys F x τ init ((an L d F init).post.assignTo x)).Holds
      (Copy.Frame.nu ((x, v) :: s₁.1) st .unit) := by
  have h0 := hv.1.assignTo (x := x) (u := .unit)
  unfold aliasKeys
  split
  · rename_i y
    obtain ⟨rfl, hy⟩ := eval_var_reaches hr
    refine h0.insertAll fun e he => ?_
    obtain ⟨m, c, hmem, hmx, hc, rfl⟩ := mem_aliasedKeys he
    obtain ⟨mv, kv, es, dd, hm, hk, hmap, hh⟩ := present_of_bound (hF.1 _ hmem) hc
    have hkv : kv = v := by
      simp only [KeyTerm.value, hy, Option.some.injEq] at hk
      exact hk.symm
    subst hkv
    refine Diff.present_holds ⟨mv, kv, es, dd, ?_, ?_, hmap, hh⟩
    · simp [List.lookup_cons, beq_false_of_ne hmx, hm]
    · simp [KeyTerm.value]
  · exact h0

/-- `m.contains(k)`: where it is true, the map that `m` holds has the key (facts.map-keys). -/
theorem agree_keyRes {n : Nat} {o : Op} {es : List Expr} {r : Res} {st : List Value}
    {s : Copy.State}
    (h : r.Agrees st (evalR D M (n + 1) (.op o es)) (eval D M (n + 1) (.op o es)) s) :
    (keyRes o es r).Agrees st (evalR D M (n + 1) (.op o es)) (eval D M (n + 1) (.op o es)) s := by
  unfold keyRes
  split
  · split
    · rename_i m k kt hk
      refine h.withReach.mono ?_ (fun _ h => h) (fun _ h => h)
      rintro a s' ⟨hd, hr⟩
      refine ⟨hd.1, fun e => (hd.2.1 e).insert (Diff.present_holds ?_), hd.2.2⟩
      subst e
      exact eval_contains_true hk hr
    · exact h
  · exact h

/-- A store into a map: the keys that `storeKeys` says present are (facts.map-keys). -/
theorem agree_storeKeys {n : Nat} {F G : Facts} {r : Res} {x : Name} {val : Expr}
    {st : List Value} {s : Copy.State} (hF : F.Holds (s.1.nu st .unit))
    (h : (assignRes G r).Agrees st
      (evalR D M (n + 1) (.assign ⟨x, []⟩ val)) (eval D M (n + 1) (.assign ⟨x, []⟩ val)) s) :
    (assignRes (storeKeys F x val G) r).Agrees st
      (evalR D M (n + 1) (.assign ⟨x, []⟩ val)) (eval D M (n + 1) (.assign ⟨x, []⟩ val)) s := by
  unfold storeKeys
  split
  · rename_i m kt a b v hst
    obtain ⟨k, v', he, hk, hm, hv⟩ := Expr.storedKey?_spec hst
    cases he
    refine h.withReach.mono ?_ (fun _ h => h) (fun _ h => h)
    rintro u s' ⟨hd, hr⟩
    have hp : ((G.insert (Diff.present x kt)).insertAll (keptKeys F x v.writes)).Holds
        (s'.1.nu st u) := by
      refine (hd.1.insert (Diff.present_holds (eval_stored_holds hst hr))).insertAll fun d hd' => ?_
      obtain ⟨k', c, hmem, hc, hxk, hW, rfl⟩ := mem_keptKeys hd'
      have h0 := hF.1 _ hmem
      exact Diff.present_holds (eval_insert_keeps hk hxk hW (present_of_bound h0 hc) hr)
    exact ⟨hp, fun _ => hp, fun _ => hp⟩
  · exact h

/-- A read `m[k]` of a key that the facts before it know present finds it: it doesn't panic
with the kind its mark names (facts.map-keys). -/
theorem keyProved_ok {n : Nat} {F : Facts} {o : Op} {es : List Expr} {st : List Value}
    {s : Copy.State} (hF : F.Holds (s.1.nu st .unit)) {vs : List Value} {s₁ : Copy.State}
    (hr : (Eval.list (eval D M n) es s).Reaches vs s₁) {p : PanicKind}
    (hp : keyProved F o es p = true) : o.apply vs ≠ .error (.panic p) := by
  unfold keyProved at hp
  split at hp
  · split at hp
    · rename_i m e kt hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hh⟩ := hp
      intro he
      exact absurd ((index_calm (ov := false) hk (hF.present_of hh) hr) _ he).2 (by simp)
    · cases hp
  · cases hp

end Stilt
