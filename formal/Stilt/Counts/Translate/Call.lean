import Stilt.Counts.Translate.Calls

/-!
# A call does what the calculus's call does

`call_post`, from what the callee's body does (`Sim`), which the proof has for less fuel.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put)

/-- What the code of every expression does, with the fuel `n`. -/
def Sim (P : Prog) (D : Decls) (n : Nat) : Prop :=
  ∀ (K : Site) (F : Fn) (l : Exits) (e : Expr) (τ : Ty) (Γ : Slots) (r pc : Nat)
    (code : List Instr) (ρ : List (Name × Value)) (w : Stilt.World) (R : List Val) (wd : World),
    comp D F e τ Γ r l pc = some code → CodeAt P K.fn pc code → Env D R ρ Γ → Below F.outs Γ r →
      w.out = text wd.out →
        Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
          (eval D Copy.memory n e (ρ, w))

/-- The program holds the code of each function of the declarations, after `main`'s. -/
def Table (P : Prog) (D : Decls) : Prop :=
  ∀ (k : Nat) d, D.fns[k]? = some d → ∃ c, compFn D d = some c ∧ P[k + 1]? = some c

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

variable {P : Prog} {D : Decls} {K : Site} {F : Fn} {l : Exits} {Γ : Slots}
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

/-- **A call**, with its arguments in registers. -/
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
  simp only [Eval.call, hf, hbody, Eval.invoke]
  cases hbd : bindArgs d.params ps with
  | none => exact .inr trivial
  | some bound =>
    -- The callee's registers are what the call passes.
    have hxs := hp.nodup hb.lt hn
    obtain ⟨ht₁, ht₂⟩ := takeAll_vals xs R hxs
    obtain ⟨fr, hen, ec, hlen⟩ := enter_env (A := (takeAll R xs).1) (k := 0) (acc := []) (Γ' := [])
      hp e hbd (fun i x hi => by
        rw [ht₁, Nat.zero_add]
        have : (xs.map (look R))[i]? = some (look R x) := by rw [List.getElem?_map, hi]; rfl
        exact look_of_get this) .nil
    have henter : Copy.memory.enter (ρ, w) [] bound = .ok (fr, w) := by
      show (·, w) <$> Copy.enter ρ [] bound = _
      rw [hen]; rfl
    simp only [henter]
    obtain ⟨c, hc, hP⟩ := ht k d hd
    simp only [compFn, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
      Option.some.injEq] at hc
    obtain ⟨code, hcode, hnames, rfl⟩ := hc
    let K' : Site :=
      ⟨k + 1, r :: ios, ⟨K.fn, pc + 1, (takeAll R xs).2, K.rets⟩ :: K.callers, K.store⟩
    have hat : CodeAt P K'.fn 0 (code ++ [.ret (d.params.length :: outsOf d.params 0)]) :=
      fun i j hj => by
        show P[k + 1]? >>= (·[0 + i]?) = _
        rw [hP, Nat.zero_add]; exact hj
    have hslots := slotsOf_below d.params 0 [] List.nodup_nil (by simp)
    have houts := outsOf_range d.params 0
    have hbc : Below (outsOf d.params 0) (slotsOf d.params 0 []) d.params.length :=
      ⟨hslots.1, fun q hq => by have := hslots.2 q hq; omega,
        fun q hq => by have := houts.2 q hq; omega⟩
    have hsp : Star P (K.at pc R wd) (K'.at 0 (takeAll R xs).1 wd) := .one hi rfl
    have hpost := hsim K' ⟨outsOf d.params 0, d.result⟩ (none, none) d.body d.result
      (slotsOf d.params 0 []) d.params.length 0
      code fr w (takeAll R xs).1 wd hcode hat.left ec hbc hw
    have hr₀ : r ∉ ios := fun hm => by
      obtain ⟨y, s, hy, he⟩ := hp.slots r hm
      exact Nat.lt_irrefl _ (he ▸ hb.lt _ (mem_of_lookup' hy))
    -- What the callee gives back, with `u` in the register for its value: the caller's variables.
    have back : ∀ {Rc : List Val} {fr' : List (Name × Value)} (u : Val) (w' : Stilt.World),
        Env D Rc fr' (slotsOf d.params 0 []) →
        ∃ R₃ ρ', setRegs byValue K.store (takeAll R xs).2 (r :: ios)
            (u :: (outsOf d.params 0).map (look Rc)) = .ok (K.store, R₃) ∧ look R₃ r = u ∧
          (∀ y, y < r → y ∉ ios → look R₃ y = look R y) ∧
          Copy.memory.leave (ρ, w) (fr', w') bound = .ok (ρ', w') ∧ Env D R₃ ρ' Γ := by
      intro Rc fr' u w' ec'
      obtain ⟨R₃, h₁, h₂, h₃⟩ := setRegs_vals K.store (r :: ios)
        (u :: (outsOf d.params 0).map (look Rc)) (takeAll R xs).2 (by simp [hlen])
        (List.nodup_cons.2 ⟨hr₀, hn⟩)
      have hsame : ∀ y, y < r → y ∉ ios → look R₃ y = look R y := fun y hy hio => by
        rw [h₂ y (by simp only [List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt hy, hio⟩)]
        exact ht₂ y fun hm => (hp.regs y hm).elim hio fun h => Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le hy h)
      obtain ⟨ρ', hl, e'⟩ := leave_env (R₃ := R₃) (k := 0) hp ec' hb.nodup hbd
        (slotsOf_lookup d.params 0 [] hnames)
        (fun i x o hx ho => h₃ (i + 1) x (look Rc o) (by simpa using hx) (by
          rw [List.getElem?_cons_succ, List.getElem?_map, ho]; rfl))
        ((EnvBut.more e (by simp)).same fun q hq hio => hsame _ (hb.lt q hq) hio)
      refine ⟨R₃, ρ', h₁, h₃ 0 r u rfl rfl, hsame, ?_, e'⟩
      show (·, w') <$> Copy.leave ρ fr' bound = _
      rw [hl]; rfl
    -- The return, from wherever it is.
    have ret : ∀ {pc' q : Nat} {Rc : List Val} {wd' : World} {v : Value}
        {fr' : List (Name × Value)} {w' : Stilt.World},
        Star P (K'.at 0 (takeAll R xs).1 wd) (K'.at pc' Rc wd') →
        instr? P K'.fn pc' = some (.ret (q :: outsOf d.params 0)) → q ∉ outsOf d.params 0 →
        Rep D d.result v (look Rc q) → Env D Rc fr' (slotsOf d.params 0 []) →
        w'.out = text wd'.out →
        ∃ s, Copy.memory.leave (ρ, w) (fr', w') bound = .ok s ∧
          Post P D K F l Γ r (pc + 1) R (InReg D d.result r) (K.at pc R wd) (.done v s) := by
      intro pc' q Rc wd' v fr' w' hs hr hq hv ec' hw'
      obtain ⟨hv₁, _⟩ := takeAll_vals (q :: outsOf d.params 0) Rc (List.nodup_cons.2 ⟨hq, houts.1⟩)
      obtain ⟨R₃, ρ', h₁, h₂, hsame, hleave, e'⟩ := back (look Rc q) w' ec'
      have hret : Star P (K'.at pc' Rc wd') (K.at (pc + 1) R₃ wd') := .one hr (by
        simp only [exec, hv₁]
        change (do let (m, rs) ← setRegs byValue K.store (takeAll R xs).2 (r :: ios) _; _) = _
        rw [List.map_cons, h₁]; rfl)
      refine ⟨_, hleave, .inr ⟨R₃, wd', hsp.trans (hs.trans hret), ?_, e',
        fun y hy hny => hsame y hy fun hm => ?_, hw'⟩⟩
      · show Rep D d.result v (look R₃ r)
        rw [h₂]; exact hv
      · obtain ⟨z, s, hz, he⟩ := hp.slots y hm
        exact hny _ (mem_of_lookup' hz) he
    generalize eval D Copy.memory n d.body (fr, w) = o at hpost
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

end Translate

end Counts

end Stilt
