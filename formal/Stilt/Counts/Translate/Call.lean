import Stilt.Counts.Translate.Calls

/-!
# A call does what the calculus's call does

`invoke_post`, from what the callee's body does (`Sim`), which the proof has for less fuel, and
`call_post`, of a function called by its name.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put)

/-- What the code of every expression does, with the fuel `n`. -/
def Sim (P : Prog) (D : Known) (n : Nat) : Prop :=
  ∀ (K : Site) (F : Fn) (l : Exits) (e : Expr) (τ : Ty) (Γ : Slots) (r pc : Nat)
    (code : List Instr) (ρ : List (Name × Value)) (w : Stilt.World) (R : List Val) (wd : World),
    comp D F e τ Γ r l pc = some code → CodeAt P K.fn pc code → Env D R ρ Γ → Below F.outs Γ r →
      w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
          (eval D Copy.memory n e (ρ, w))

/-- The program holds the code of each function, declared or of a closure literal, after
`main`'s. -/
def Table (P : Prog) (D : Known) : Prop :=
  ∀ (k : Nat) L, D.codes[k]? = some L → ∃ c, compLam D L = some c ∧ P[k + 1]? = some c

theorem find?_findIdx? {α : Type} {p : α → Bool} : ∀ {l : List α} {k : Nat},
    l.findIdx? p = some k → l.find? p = l[k]?
  | [], _, h => by simp at h
  | a :: l, k, h => by
    rw [List.findIdx?_cons] at h
    by_cases ha : p a = true
    · simp only [ha, ite_true, Option.some.injEq] at h
      subst h; simp [ha]
    · simp only [ha, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      simp [ha, find?_findIdx? hk]

variable {P : Prog} {D : Known} {K : Site} {F : Fn} {l : Exits} {Γ : Slots}
  {r pc n fin : Nat} {R A : List Val} {wd : World} {ρ : List (Name × Value)} {w : Stilt.World}
  {ps : List Passed} {xs ios : List Nat} {α : Type} {V : α → List Val → Prop}
  {S : State (List Val) Val} {s : Copy.State}

/-- The function that a name calls. -/
theorem fnAt_inv {f : Name} {g : Nat} {d : FnDecl} (h : fnAt D f = some (g, d)) :
    ∃ k, g = k + 1 ∧ D.fns[k]? = some d ∧ D.fn? f = some d ∧ d.typeParams = [] ∧
      d.rowParams = [] := by
  simp only [fnAt, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨k, hk, d', hd, ⟨h₁, h₂⟩, rfl, rfl⟩ := h
  exact ⟨k, rfl, hd, (find?_findIdx? hk).trans hd, h₁, h₂⟩

/-- **A call** of a function of the table, with its arguments in registers, and in `cs` what it
captured. -/
theorem invoke_post (hsim : Sim P D n) (ht : Table P D) {k : Nat} {L : Lam} {cs : List Nat}
    {captured : List (Name × Value)} (hk : D.codes[k]? = some L)
    (hi : instr? P K.fn pc = some (.call (k + 1) (cs ++ xs) (r :: ios)))
    (hp : Passes D Γ R L.params r ps xs ios) (hn : ios.Nodup) (hcs : cs.Nodup)
    (hcx : ∀ q ∈ cs, q ∉ xs ∧ r ≤ q) (hcl : cs.length = L.caps.length)
    (hnm : captured.map (·.1) = L.caps.map (·.1))
    (hcap : ∀ (i : Nat) τ v q, (L.caps.map (·.2))[i]? = some τ →
      (captured.map (·.2))[i]? = some v → cs[i]? = some q → Rep D τ v (look R q))
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D L.result r) (K.at pc R wd)
      (Eval.invoke Copy.memory captured L.params ps (eval D Copy.memory n L.body) (ρ, w)) := by
  unfold Eval.invoke
  cases hbd : bindArgs L.params ps with
  | none => exact .inr trivial
  | some bound =>
    -- The callee's registers are what the call passes.
    have hxs : (cs ++ xs).Nodup := List.nodup_append.2
      ⟨hcs, hp.nodup hb.lt hn, fun a ha b hb' he => (hcx a ha).1 (he ▸ hb')⟩
    obtain ⟨ht₁, ht₂⟩ := takeAll_vals (cs ++ xs) R hxs
    have hget : ∀ (i : Nat) q, (cs ++ xs)[i]? = some q →
        look (takeAll R (cs ++ xs)).1 i = look R q := fun i q hq => by
      rw [ht₁]
      exact look_of_get (by rw [List.getElem?_map, hq]; rfl)
    have hcapEnv : Env D (takeAll R (cs ++ xs)).1 captured (capSlots L.caps 0) :=
      capSlots_env hnm fun j τ v hτ hv => by
        have hj : j < cs.length := by
          have := (List.getElem?_eq_some_iff.1 hτ).1
          rw [hcl]; simpa using this
        have hq := List.getElem?_eq_getElem hj
        rw [Nat.zero_add, hget j _ ((List.getElem?_append_left hj).trans hq)]
        exact hcap j τ v _ hτ hv hq
    obtain ⟨fr, hen, ec, hlen⟩ := enter_env (A := (takeAll R (cs ++ xs)).1)
      (k := L.caps.length) hp e hbd (fun i x hi => by
        refine hget _ x ?_
        rw [← hcl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hi) hcapEnv
    have henter : Copy.memory.enter (ρ, w) captured bound = .ok (fr, w) := by
      show (·, w) <$> Copy.enter ρ captured bound = _
      rw [hen]; rfl
    simp only [henter]
    obtain ⟨c, hc, hP⟩ := ht k L hk
    simp only [compLam, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
      Option.some.injEq] at hc
    obtain ⟨code, hcode, hnames, rfl⟩ := hc
    generalize hm : L.caps.length = m at hcode hP ec hlen
    let K' : Site :=
      ⟨k + 1, r :: ios, ⟨K.fn, pc + 1, (takeAll R (cs ++ xs)).2, K.rets⟩ :: K.callers, K.store⟩
    have hat : CodeAt P K'.fn 0 (code ++ [.ret ((m + L.params.length) :: outsOf L.params m)]) :=
      fun i j hj => by
        show P[k + 1]? >>= (·[0 + i]?) = _
        rw [hP, Nat.zero_add]; exact hj
    have hcaps := capSlots_below L.caps 0
    have hslots := slotsOf_below L.params m (capSlots L.caps 0) hcaps.1 fun q hq => by
      have := (hcaps.2 q hq).2; omega
    have houts := outsOf_range L.params m
    have hbc : Below (outsOf L.params m) (slotsOf L.params m (capSlots L.caps 0))
        (m + L.params.length) :=
      ⟨hslots.1, fun q hq => hslots.2 q hq, fun q hq => (houts.2 q hq).2⟩
    have hsp : Star P (K.at pc R wd) (K'.at 0 (takeAll R (cs ++ xs)).1 wd) := .one hi rfl
    have hpost := hsim K' ⟨outsOf L.params m, L.result⟩ (none, none) L.body L.result
      (slotsOf L.params m (capSlots L.caps 0)) (m + L.params.length) 0
      code fr w (takeAll R (cs ++ xs)).1 wd hcode hat.left ec hbc hw
    have hr₀ : r ∉ ios := fun hm => by
      obtain ⟨y, s, hy, he⟩ := hp.slots r hm
      exact Nat.lt_irrefl _ (he ▸ hb.lt _ (mem_of_lookup' hy))
    -- What the callee gives back, with `u` in the register for its value: the caller's variables.
    have back : ∀ {Rc : List Val} {fr' : List (Name × Value)} (u : Val) (w' : Stilt.World),
        Env D Rc fr' (slotsOf L.params m (capSlots L.caps 0)) →
        ∃ R₃ ρ', setRegs byValue K.store (takeAll R (cs ++ xs)).2 (r :: ios)
            (u :: (outsOf L.params m).map (look Rc)) = .ok (K.store, R₃) ∧ look R₃ r = u ∧
          (∀ y, y < r → y ∉ ios → look R₃ y = look R y) ∧
          Copy.memory.leave (ρ, w) (fr', w') bound = .ok (ρ', w') ∧ Env D R₃ ρ' Γ := by
      intro Rc fr' u w' ec'
      obtain ⟨R₃, h₁, h₂, h₃⟩ := setRegs_vals K.store (r :: ios)
        (u :: (outsOf L.params m).map (look Rc)) (takeAll R (cs ++ xs)).2 (by simp [hlen])
        (List.nodup_cons.2 ⟨hr₀, hn⟩)
      have hsame : ∀ y, y < r → y ∉ ios → look R₃ y = look R y := fun y hy hio => by
        rw [h₂ y (by simp only [List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt hy, hio⟩)]
        refine ht₂ y fun hm => (List.mem_append.1 hm).elim (fun h => ?_) fun h =>
          (hp.regs y h).elim hio fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hy h)
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hy (hcx y h).2)
      obtain ⟨ρ', hl, e'⟩ := leave_env (R₃ := R₃) (k := m) hp ec' hb.nodup hbd
        (slotsOf_lookup L.params m _ hnames)
        (fun i x o hx ho => h₃ (i + 1) x (look Rc o) (by simpa using hx) (by
          rw [List.getElem?_cons_succ, List.getElem?_map, ho]; rfl))
        ((EnvBut.more e (by simp)).same fun q hq hio => hsame _ (hb.lt q hq) hio)
      refine ⟨R₃, ρ', h₁, h₃ 0 r u rfl rfl, hsame, ?_, e'⟩
      show (·, w') <$> Copy.leave ρ fr' bound = _
      rw [hl]; rfl
    -- The return, from wherever it is.
    have ret : ∀ {pc' q : Nat} {Rc : List Val} {wd' : World} {v : Value}
        {fr' : List (Name × Value)} {w' : Stilt.World},
        Star P (K'.at 0 (takeAll R (cs ++ xs)).1 wd) (K'.at pc' Rc wd') →
        instr? P K'.fn pc' = some (.ret (q :: outsOf L.params m)) → q ∉ outsOf L.params m →
        Rep D L.result v (look Rc q) → Env D Rc fr' (slotsOf L.params m (capSlots L.caps 0)) →
        w'.out = text wd'.out →
        ∃ s, Copy.memory.leave (ρ, w) (fr', w') bound = .ok s ∧
          Post P D K F l Γ r (pc + 1) R (InReg D L.result r) (K.at pc R wd) (.done v s) := by
      intro pc' q Rc wd' v fr' w' hs hr hq hv ec' hw'
      obtain ⟨hv₁, _⟩ := takeAll_vals (q :: outsOf L.params m) Rc (List.nodup_cons.2 ⟨hq, houts.1⟩)
      obtain ⟨R₃, ρ', h₁, h₂, hsame, hleave, e'⟩ := back (look Rc q) w' ec'
      have hret : Star P (K'.at pc' Rc wd') (K.at (pc + 1) R₃ wd') := .one hr (by
        simp only [exec, hv₁]
        change (do
          let (m, rs) ← setRegs byValue K.store (takeAll R (cs ++ xs)).2 (r :: ios) _
          _) = _
        rw [List.map_cons, h₁]; rfl)
      refine ⟨_, hleave, .inr ⟨R₃, wd', hsp.trans (hs.trans hret), ?_, e',
        fun y hy hny => hsame y hy fun hm => ?_, hw'⟩⟩
      · show Rep D L.result v (look R₃ r)
        rw [h₂]; exact hv
      · obtain ⟨z, s, hz, he⟩ := hp.slots y hm
        exact hny _ (mem_of_lookup' hz) he
    generalize eval D Copy.memory n L.body (fr, w) = o at hpost
    rcases hpost with hpost | hpost
    · exact .inl (hpost.from hsp)
    match o, hpost with
    | .done v (fr', w'), ⟨Rc, wd', s, hv, ec', _, hw'⟩ =>
      obtain ⟨s', hl, h⟩ :=
        ret s hat.right.head (fun hm => by have := houts.2 _ hm; omega) hv ec' hw'
      simp only [Outcome.leaveCall, hl]; exact h
    | .jumped (.ret v) (fr', w'), ⟨pc', q, Rc, wd', s, hr, hq, hv, ec', hw'⟩ =>
      obtain ⟨s', hl, h⟩ := ret s hr hq hv ec' hw'
      simp only [Outcome.leaveCall, hl]; exact h
    | .jumped .brk _, _ | .jumped .cont _, _ | .outOfFuel, _ | .stuck, _ => exact .inr trivial
    | .panicked k (fr', w'), ⟨Rc, wd', s, ec', hw'⟩ =>
      obtain ⟨R₃, ρ', _, _, _, hleave, e'⟩ := back default w' ec'
      simp only [Outcome.leaveCall, hleave]
      exact .inr ⟨R₃, wd', s.from hsp, e', hw'⟩
    | .raised .., h | .ended .raisedAfterResume _, h | .performed .., h => exact h.elim

/-- A call of a declared function by its name. -/
theorem call_post (hsim : Sim P D n) (ht : Table P D) {f : Name} {tys : List Ty} {rows : List Row}
    {g : Nat} {d : FnDecl} (hg : fnAt D f = some (g, d))
    (hi : instr? P K.fn pc = some (.call g xs (r :: ios)))
    (hp : Passes D Γ R d.params r ps xs ios) (hn : ios.Nodup) (e : Env D R ρ Γ)
    (hb : Below F.outs Γ r)
    (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + 1) R (InReg D d.result r) (K.at pc R wd)
      (Eval.callAs D Copy.memory (eval D Copy.memory n) false (.function f tys rows) ps
        (ρ, w)) := by
  obtain ⟨k, rfl, hd, hf, htp, hrp⟩ := fnAt_inv hg
  unfold Eval.callAs
  split
  · exact .inr trivial
  have hbody : (d.body.substTys (d.typeArgs tys)).substRows (d.rowParams.zip rows) = d.body := by
    simp only [FnDecl.typeArgs, htp, hrp, List.map_nil, List.zip_nil_left, Expr.substTys_nil,
      Expr.substRows_nil]
  simp only [Eval.call, hf, hbody]
  have hk : D.codes[k]? = some (lamOf d) := by
    unfold Known.codes
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 hd).1),
      List.getElem?_map, hd]; rfl
  exact invoke_post hsim ht (L := lamOf d) (cs := []) (captured := []) hk hi hp hn List.nodup_nil
    (by simp) rfl rfl (by simp) e hb hw

end Translate

end Counts

end Stilt
