import Stilt.Counts.Translate.Exprs
import Stilt.Soundness.Identity

/-!
# Calls

`call_post`: a call of the machine does what the calculus's call does. The registers of the `inout`
arguments are empty while the callee runs, and hold what it gives back once it has returned, as
copy-in, copy-out writes them (values.inout-arguments).
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put)

/-! ## Several registers at once, over values -/

theorem takeAll_vals : ∀ (xs : List Nat) (R : List Val), xs.Nodup →
    (takeAll R xs).1 = xs.map (look R) ∧ ∀ y, y ∉ xs → look (takeAll R xs).2 y = look R y
  | [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | x :: xs, R, hn => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨h₁, h₂⟩ := takeAll_vals xs (put R x default) hn
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [takeAll, List.map_cons, h₁]
      congr 1
      exact List.map_congr_left fun y hy => Builds.look_put_ne _ _ fun he => hx (he ▸ hy)
    · simp only [List.mem_cons, not_or] at hy
      exact (h₂ y hy.2).trans (Builds.look_put_ne _ _ hy.1)

theorem look_of_get : ∀ {ws : List Val} {k : Nat} {w : Val}, ws[k]? = some w → look ws k = w
  | v :: ws, 0, _, h => by simpa [look] using h
  | v :: ws, k + 1, _, h => look_of_get (ws := ws) (k := k) (by simpa using h)

theorem setRegs_vals (σ : List Val) : ∀ (ds : List Nat) (ws R : List Val), ds.length = ws.length →
    ds.Nodup → ∃ R', setRegs byValue σ R ds ws = .ok (σ, R') ∧
      (∀ y, y ∉ ds → look R' y = look R y) ∧
      ∀ (i : Nat) d w, ds[i]? = some d → ws[i]? = some w → look R' d = w
  | [], [], R, _, _ => ⟨R, rfl, fun _ _ => rfl, by simp⟩
  | d :: ds, w :: ws, R, hl, hn => by
    obtain ⟨hd, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨R', h₁, h₂, h₃⟩ := setRegs_vals σ ds ws (put R d w) (by simpa using hl) hn
    refine ⟨R', h₁, fun y hy => ?_, fun i d' w' hi hw => ?_⟩
    · simp only [List.mem_cons, not_or] at hy
      exact (h₂ y hy.2).trans (Builds.look_put_ne _ _ hy.1)
    · cases i with
      | zero => cases hi; cases hw; exact (h₂ d hd).trans (Builds.look_put_same ..)
      | succ i => exact h₃ i d' w' (by simpa using hi) (by simpa using hw)
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-! ## Arguments -/

/-- The registers `xs` pass the arguments: a value's is the register of its position, from `r` on,
and an `inout` variable's is its slot, one of `ios`. -/
inductive Passes (Γ : Slots) (R : List Val) :
    Nat → List Passed → List Nat → List Nat → Prop
  | nil (r : Nat) : Passes Γ R r [] [] []
  | value {r : Nat} {a : Passed} {v : Value} {as : List Passed} {xs ios : List Nat}
      (ha : a.value? = some v) (hv : Rep v (look R r)) (t : Passes Γ R (r + 1) as xs ios) :
      Passes Γ R r (a :: as) (r :: xs) ios
  | place {r : Nat} {y : Name} {p : Nat} {as : List Passed} {xs ios : List Nat}
      (hp : Γ.lookup y = some p) (t : Passes Γ R (r + 1) as xs ios) :
      Passes Γ R r (.place y [] :: as) (p :: xs) (p :: ios)

variable {P : Prog} {D : Decls} {K : Site} {outs : List Nat} {l : Option (Nat × Nat)} {Γ : Slots}
  {r pc k : Nat} {R A : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {ps : List Passed} {xs ios : List Nat} {params : List Param} {bound : List (Name × Passed)}

theorem Passes.slots (h : Passes Γ R r ps xs ios) : ∀ x ∈ ios, ∃ y, Γ.lookup y = some x := by
  induction h with
  | nil => simp
  | value _ _ _ ih => exact ih
  | place hp _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, hp⟩
    · exact ih x hx

theorem Passes.regs (h : Passes Γ R r ps xs ios) : ∀ x ∈ xs, x ∈ ios ∨ r ≤ x := by
  induction h with
  | nil => simp
  | value _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr (Nat.le_refl _)
    · exact (ih x hx).imp id Nat.le_of_succ_le
  | place _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (ih x hx).imp (List.mem_cons_of_mem _) Nat.le_of_succ_le

/-- No register is passed twice, when no variable is. -/
theorem Passes.nodup (h : Passes Γ R r ps xs ios) (hlt : ∀ q ∈ Γ, q.2 < r) (hn : ios.Nodup) :
    xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @value r a v as xs ios _ _ t ih =>
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih (fun q hq => Nat.lt_succ_of_lt (hlt q hq)) hn⟩
    rcases t.regs _ hm with h | h
    · obtain ⟨y, hy⟩ := t.slots _ h
      exact Nat.lt_irrefl _ (hlt _ (mem_of_lookup' hy))
    · exact Nat.not_succ_le_self _ h
  | @place r y p as xs ios hp t ih =>
    obtain ⟨hp', hn⟩ := List.nodup_cons.1 hn
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih (fun q hq => Nat.lt_succ_of_lt (hlt q hq)) hn⟩
    rcases t.regs _ hm with h | h
    · exact hp' h
    · have := hlt _ (mem_of_lookup' hp)
      simp only at this; omega

/-! ## Parameters -/

theorem outsOf_range : ∀ (params : List Param) (k : Nat), (outsOf params k).Nodup ∧
    ∀ q ∈ outsOf params k, k ≤ q ∧ q < k + params.length
  | [], _ => ⟨List.nodup_nil, by simp [outsOf]⟩
  | p :: params, k => by
    obtain ⟨h₁, h₂⟩ := outsOf_range params (k + 1)
    have h₃ : ∀ q ∈ outsOf params (k + 1), k ≤ q ∧ q < k + (p :: params).length := fun q hq => by
      have := h₂ q hq
      simp only [List.length_cons]; omega
    unfold outsOf
    split
    · refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, h₁⟩, fun q hq => ?_⟩
      · have := h₂ k hm; omega
      · rcases List.mem_cons.1 hq with rfl | hq
        · simp only [List.length_cons]; omega
        · exact h₃ q hq
    · exact ⟨h₁, h₃⟩

theorem slotsOf_below : ∀ (params : List Param) (k : Nat) (acc : Slots), (acc.map (·.2)).Nodup →
    (∀ q ∈ acc, q.2 < k) → ((slotsOf params k acc).map (·.2)).Nodup ∧
      ∀ q ∈ slotsOf params k acc, q.2 < k + params.length
  | [], _, _, hn, hl => ⟨hn, hl⟩
  | p :: params, k, acc, hn, hl => by
    have h := slotsOf_below params (k + 1) ((p.name, k) :: acc)
      (List.nodup_cons.2 ⟨fun hm => by
        obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
        have := hl q hq
        simp only at he; omega, hn⟩)
      (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hl q hq))
    refine ⟨h.1, fun q hq => ?_⟩
    have := h.2 q hq
    simp only [List.length_cons]; omega

theorem slotsOf_ne {x : Name} : ∀ (params : List Param) (k : Nat) (acc : Slots),
    x ∉ params.map (·.name) → (slotsOf params k acc).lookup x = acc.lookup x
  | [], _, _, _ => rfl
  | p :: params, k, acc, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (slotsOf_ne params (k + 1) _ h.2).trans (lookup_cons_ne h.1)

/-- A parameter's slot is its position. -/
theorem slotsOf_lookup : ∀ (params : List Param) (k : Nat) (acc : Slots),
    (params.map (·.name)).Nodup → ∀ (i : Nat) p, params[i]? = some p →
      (slotsOf params k acc).lookup p.name = some (k + i)
  | p :: params, k, acc, hn, i, q, hi => by
    simp only [List.map_cons, List.nodup_cons] at hn
    cases i with
    | zero =>
      cases hi
      exact (slotsOf_ne params (k + 1) _ hn.1).trans (by simp)
    | succ i =>
      have := slotsOf_lookup params (k + 1) ((p.name, k) :: acc) hn.2 i q (by simpa using hi)
      rw [slotsOf, this]; congr 1; omega

/-! ## The start and the end of a call -/

/-- A parameter bound to its argument, whose modes agree. -/
theorem bindArgs_cons {p : Param} {a : Passed} (h : bindArgs (p :: params) (a :: ps) = some bound) :
    ∃ b, bindArgs params ps = some b ∧ bound = (p.name, a) :: b ∧
      (p.mode = .inout ↔ a.value? = none) := by
  unfold bindArgs at h
  split at h
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨b, hb, rfl, ?_⟩
    simp_all [Passed.value?]

/-- **The callee's variables** are in its first registers, which hold what was passed. -/
theorem enter_env (h : Passes Γ R r ps xs ios) (e : Env R ρ Γ) : ∀ {params : List Param}
    {bound : List (Name × Passed)} {k : Nat} {acc : List (Name × Value)} {Γ' : Slots},
    bindArgs params ps = some bound →
      (∀ (i : Nat) x, xs[i]? = some x → look A (k + i) = look R x) → Env A acc Γ' →
        ∃ fr, Copy.enter ρ acc bound = .ok fr ∧ Env A fr (slotsOf params k Γ') ∧
          (outsOf params k).length = ios.length := by
  induction h with
  | nil =>
    intro params bound k acc Γ' hb _ ea
    cases params with
    | nil => cases hb; exact ⟨acc, rfl, ea, rfl⟩
    | cons => cases hb
  | @value r a v as xs ios ha hv _ ih =>
    intro params bound k acc Γ' hb hA ea
    cases params with
    | nil => cases hb
    | cons p params =>
      obtain ⟨b, hb', rfl, hm⟩ := bindArgs_cons hb
      have h0 := hA 0 r rfl
      obtain ⟨fr, h₁, h₂, h₃⟩ := ih (k := k + 1) (acc := (p.name, v) :: acc)
        (Γ' := (p.name, k) :: Γ') hb' (fun i x hi => by
          have := hA (i + 1) x (by simpa using hi)
          rwa [show k + (i + 1) = k + 1 + i by omega] at this)
        (.cons (.inr (by rw [show k = k + 0 from rfl, h0]; exact hv)) ea)
      refine ⟨fr, ?_, h₂, ?_⟩
      · cases a with
        | value u => cases ha; exact h₁
        | moved _ u => cases ha; exact h₁
        | place => cases ha
      · unfold outsOf
        rw [ite_eq_right fun he => by rw [hm.1 he] at ha; cases ha]; exact h₃
  | @place r y q as xs ios hq _ ih =>
    intro params bound k acc Γ' hb hA ea
    cases params with
    | nil => cases hb
    | cons p params =>
      obtain ⟨b, hb', rfl, hm⟩ := bindArgs_cons hb
      have h0 := hA 0 q rfl
      obtain ⟨v, hv, hr⟩ := e.lookup hq
      obtain ⟨fr, h₁, h₂, h₃⟩ := ih (k := k + 1) (acc := (p.name, v) :: acc)
        (Γ' := (p.name, k) :: Γ') hb' (fun i x hi => by
          have := hA (i + 1) x (by simpa using hi)
          rwa [show k + (i + 1) = k + 1 + i by omega] at this)
        (.cons (.inr (by rw [show k = k + 0 from rfl, h0]; exact hr)) ea)
      refine ⟨fr, ?_, h₂, ?_⟩
      · have hread : Copy.read ρ y [] = .ok v := by simp only [Copy.read, hv, Value.get]
        unfold Copy.enter at h₁ ⊢
        simp only [List.foldlM_cons, hread]
        exact h₁
      · unfold outsOf
        rw [ite_eq_left (hm.2 rfl), List.length_cons, List.length_cons, h₃]

/-- **The caller's variables** once the callee has returned: each `inout` argument's slot holds what
its parameter held, and its variable has that value. -/
theorem leave_env {Rc R₃ : List Val} {fr : List (Name × Value)} {Γc : Slots}
    (h : Passes Γ R r ps xs ios) (ec : Env Rc fr Γc) (hn : (Γ.map (·.2)).Nodup) :
    ∀ {params : List Param} {bound : List (Name × Passed)} {k : Nat} {ρ : List (Name × Value)},
    bindArgs params ps = some bound →
      (∀ (i : Nat) p, params[i]? = some p → Γc.lookup p.name = some (k + i)) →
      (∀ (i : Nat) x o, ios[i]? = some x → (outsOf params k)[i]? = some o → look R₃ x = look Rc o) →
      EnvBut ios R₃ ρ Γ → ∃ ρ', Copy.leave ρ fr bound = .ok ρ' ∧ Env R₃ ρ' Γ := by
  induction h with
  | nil =>
    intro params bound k ρ hb _ _ e
    cases params with
    | nil => cases hb; exact ⟨ρ, rfl, e⟩
    | cons => cases hb
  | @value r a v as xs ios ha _ _ ih =>
    intro params bound k ρ hb hs ho e
    cases params with
    | nil => cases hb
    | cons p params =>
      obtain ⟨b, hb', rfl, hm⟩ := bindArgs_cons hb
      have hout : outsOf (p :: params) k = outsOf params (k + 1) := by
        rw [outsOf, ite_eq_right fun he => by rw [hm.1 he] at ha; cases ha]
      rw [hout] at ho
      obtain ⟨ρ', h₁, h₂⟩ := ih (k := k + 1) hb' (fun i q hi => by
        have := hs (i + 1) q (by simpa using hi)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this) ho e
      refine ⟨ρ', ?_, h₂⟩
      cases a with
      | value | moved => exact h₁
      | place => cases ha
  | @place r y q as xs ios hq _ ih =>
    intro params bound k ρ hb hs ho e
    cases params with
    | nil => cases hb
    | cons p params =>
      obtain ⟨b, hb', rfl, hm⟩ := bindArgs_cons hb
      have hout : outsOf (p :: params) k = k :: outsOf params (k + 1) := by
        rw [outsOf, ite_eq_left (hm.2 rfl)]
      rw [hout] at ho
      obtain ⟨v, hv, hr⟩ := ec.lookup (hs 0 p rfl)
      obtain ⟨u, hu, _⟩ := e.lookup hq
      have h0 : look R₃ q = look Rc k := ho 0 q k rfl rfl
      obtain ⟨ρ', h₁, h₂⟩ := ih (k := k + 1) (ρ := assocSet ρ y v) hb' (fun i q hi => by
        have := hs (i + 1) q (by simpa using hi)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this)
        (fun i x o hi hj => ho (i + 1) x o (by simpa using hi) (by simpa using hj))
        (e.assign hn hq (by rw [h0]; exact hr))
      refine ⟨ρ', ?_, h₂⟩
      have hread : Copy.read fr p.name [] = .ok v := by simp only [Copy.read, hv, Value.get]
      have hwrite : Copy.write ρ y [] v = .ok (assocSet ρ y v) := by
        simp only [Copy.write, hu, Value.set]; rfl
      unfold Copy.leave at h₁ ⊢
      simp only [List.foldlM_cons, hread]
      change (Copy.write ρ y [] v >>= _) = _
      rw [hwrite]; exact h₁

end Translate

end Counts

end Stilt
