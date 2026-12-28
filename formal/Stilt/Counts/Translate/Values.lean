import Stilt.Counts.Translate.Patterns
import Stilt.Counts.Translate.Sim

/-!
# Values with parts, and `match`

What the code of a list, a record and a variant does, and of the arms of a `match` on one.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Known} {n : Nat} {F : Fn} {l : Exits} {K : Site}
  {Γ : Slots} {r pc : Nat} {code : List Instr} {ρ : List (Name × Value)} {w : Stilt.World}
  {R : List Val} {wd : World} {τ : Ty}

theorem list_lit_post (h : Sim P D n) {σ : Ty} {es : List Expr}
    (hc : comp D F (.list σ es) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      ((Eval.list (eval D Copy.memory n) es (ρ, w)).bind fun vs s => .done (.list vs) s) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq] at hc
  obtain ⟨c, h₁, rfl, rfl⟩ := hc
  rw [List.length_append, ← Nat.add_assoc]
  refine (list_post h es h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
  intro vs ρ₁ w₁ R₁ wd₁ hvs e₁ _ hw₁
  have := node_post (l := l) (n := es.length) ha.right hvs.list e₁ hb hw₁
  simpa only [OpCode.instrs, clears, List.length_cons, List.length_map, List.length_range'] using
    this

/-! ## Records -/

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → l'.length = l.length ∧
      ∀ (k : Nat) a, l[k]? = some a → ∃ b, f a = some b ∧ l'[k]? = some b
  | [], _, h => by simp at h; subst h; simp
  | x :: l, l', hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
    obtain ⟨b, hb, bs, hbs, he⟩ := hm
    cases he
    obtain ⟨h₁, h₂⟩ := mapM_get hbs
    refine ⟨by simp [h₁], fun k a h => ?_⟩
    cases k with
    | zero => cases h; exact ⟨b, hb, rfl⟩
    | succ k =>
      obtain ⟨b', h₃, h₄⟩ := h₂ k a (by simpa using h)
      exact ⟨b', h₃, by simpa using h₄⟩

theorem lookup_nodup {β : Type} : ∀ {l : List (Name × β)} {i : Nat} {f : Name} {b : β},
    (l.map (·.1)).Nodup → l[i]? = some (f, b) → l.lookup f = some b
  | (g, c) :: l, 0, f, b, _, h => by cases h; simp
  | (g, c) :: l, i + 1, f, b, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have h' : l[i]? = some (f, b) := by simpa using h
    rw [lookup_cons_ne fun he => hn.1 (List.mem_map.2 ⟨_, List.mem_of_getElem? h', he⟩)]
    exact lookup_nodup hn.2 h'

/-- **A record literal**: its fields are evaluated as they are written, and kept as they are
declared. -/
theorem record_post (h : Sim P D n) {N : Name} {args : List Ty} {es : List (Name × Expr)}
    (hc : comp D F (.record N args es) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      ((Eval.fields (eval D Copy.memory n) es (ρ, w)).bind (Eval.declare D N)) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Prod.exists,
    Option.some.injEq] at hc
  obtain ⟨N', fs, hd, c, h₁, xs, hxs, ⟨rfl, hn⟩, rfl⟩ := hc
  rw [List.length_append, ← Nat.add_assoc]
  refine (fields_post h es h₁ ha.left e hb hw).bind (Nat.le_refl r) ?_
  intro vs ρ₁ w₁ R₁ wd₁ hvs e₁ _ hw₁
  have hd' := hd
  simp only [fieldsOf, Option.map_eq_some_iff, Prod.mk.injEq] at hd'
  obtain ⟨d, hdr, rfl, hfs⟩ := hd'
  unfold Eval.declare
  rw [hdr]
  dsimp only
  cases hm : d.fields.mapM fun (f, _) => (vs.lookup f).map (f, ·) with
  | none => exact .inr trivial
  | some us =>
    obtain ⟨hl₁, hg₁⟩ := mapM_get hm
    obtain ⟨hl₂, hg₂⟩ := mapM_get hxs
    have hlf : fs.length = d.fields.length := by rw [← hfs]; simp [RecordDecl.fieldsAt]
    -- The value of each declared field is where the literal's field of its name was evaluated.
    have each : ∀ i, i < fs.length → ∃ f φ v x, fs[i]? = some (f, φ) ∧ us[i]? = some (f, v) ∧
        xs[i]? = some x ∧ Rep D φ v (look R₁ x) := by
      intro i hi
      obtain ⟨⟨f, φ⟩, hf⟩ : ∃ q, fs[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨x, hx, hxi⟩ := hg₂ i _ hf
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨⟨g, γ⟩, hγ⟩ : ∃ q, d.fields[i]? = some q := ⟨_, List.getElem?_eq_getElem (hlf ▸ hi)⟩
      have hgf : g = f := by
        have : fs[i]? = some (g, Ty.substTys (d.typeArgs args) γ) := by
          rw [← hfs, RecordDecl.fieldsAt, List.getElem?_map, hγ]; rfl
        rw [hf] at this; cases this; rfl
      subst hgf
      obtain ⟨u, hu, hui⟩ := hg₁ i _ hγ
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hu
      have hj' : vs.findIdx? (·.1 == g) = some j := (findIdx_names hvs.1).trans hj
      obtain ⟨v', h₃, h₄, _⟩ := lookup_findIdx hj'
      rw [hv] at h₄; cases h₄
      obtain ⟨φ', h₅, h₆⟩ := hvs.2 j g v h₃
      rw [lookup_nodup hn hf] at h₅; cases h₅
      exact ⟨g, φ, v, _, hf, hui, hxi, h₆⟩
    have := node_post (l := l) (n := es.length) (xs := xs) (τ := .record N args)
      (v := .record N us) ha.right ?_ e₁ hb hw₁
    · simp only [clears, List.length_cons, List.length_map, List.length_range'] at this ⊢
      exact this
    · refine .record hd ?_ (by simp [hl₁, hl₂, hlf]) fun i φ v u hφ hv hu => ?_
      · refine List.ext_getElem? fun i => ?_
        by_cases hi : i < fs.length
        · obtain ⟨f, φ, v, _, h₁, h₂, _⟩ := each i hi
          rw [List.getElem?_map, List.getElem?_map, h₁, h₂]; rfl
        · rw [List.getElem?_eq_none (by simp [hl₁]; omega),
            List.getElem?_eq_none (by simp; omega)]
      · have hi : i < fs.length := by
          have := (List.getElem?_eq_some_iff.1 hφ).1
          rwa [List.length_map] at this
        obtain ⟨f, φ', v', x, h₁, h₂, h₃, h₄⟩ := each i hi
        rw [List.getElem?_map, h₁] at hφ
        rw [List.getElem?_map, h₂] at hv
        rw [List.getElem?_map, h₃] at hu
        cases hφ; cases hv; cases hu; exact h₄

/-- **A variant**, whose position in its type comes first. -/
theorem variant_post (h : Sim P D n) {T C : Name} {args : List Ty} {es : List Expr}
    (hc : comp D F (.variant T args C es) τ Γ r l pc = some code) (ha : CodeAt P K.fn pc code)
    (e : Env D R ρ Γ) (hb : Below F.outs Γ r) (hw : w.out = text wd.out) :
    Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
      ((Eval.list (eval D Copy.memory n) es (ρ, w)).bind fun vs s =>
        .done (.variant T C vs) s) := by
  simp only [comp, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Prod.exists,
    Option.some.injEq] at hc
  obtain ⟨k, τs, hk, c, h₁, rfl, rfl⟩ := hc
  have ha' : CodeAt P K.fn pc ([.num r (.ofNat k)] ++ c ++
    .node r (List.range' r (es.length + 1)) :: clears r es.length) := ha
  have hlen : pc + (Instr.num r (.ofNat k) :: c ++
      Instr.node r (List.range' r (es.length + 1)) :: clears r es.length).length =
      pc + 1 + c.length + (es.length + 1) := by
    simp only [clears, List.length_append, List.length_cons, List.length_map, List.length_range']
    omega
  rw [hlen]
  refine Post.from (r' := r) (R' := put R r (.num (.ofNat k))) ?_ (.num ha'.left.left.head)
    (.put (Nat.le_refl _) _) (Nat.le_refl _)
  refine (list_post h es h₁ ha'.left.right (e.put hb (Nat.le_refl _) _) hb.next hw).low
    (Nat.le_succ r) ?_
  intro vs ρ₂ w₂ R₂ wd₂ hvs e₂ k₂ hw₂
  refine node_post (l := l) (n := es.length) (ha'.right.cast (by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)) ?_ e₂ hb hw₂
  have hr : look R₂ r = .num (.ofNat k) := by
    rw [k₂ r (Nat.lt_succ_self r) fun q hq => Nat.ne_of_lt (hb.lt q hq), Builds.look_put_same]
  rw [List.range'_succ, List.map_cons, hr, comps_length h₁]
  exact .variant hk hvs.1 (by simp [hvs.1]) hvs.items

/-! ## `match` -/

/-- **The arms of a `match`**: the first whose pattern matches runs. -/
theorem arms_post (h : Sim P D n) : ∀ (arms : List Arm) {σ : Ty} {pc : Nat} {code : List Instr}
    {v : Value} {R : List Val}, compArms D F arms σ τ Γ r l pc = some code →
      CodeAt P K.fn pc code → Rep D σ v (look R r) → Env D R ρ Γ → Below F.outs Γ r →
        w.out = text wd.out →
          Post P D K F l Γ r (pc + code.length) R (InReg D τ r) (K.at pc R wd)
            (Eval.select Copy.memory (eval D Copy.memory n) arms v (ρ, w))
  | [], _, _, _, _, _, _, _, _, _, _, _ => .inr trivial
  | ⟨_, _, some _, _⟩ :: _, _, _, _, _, _, hc, _, _, _, _, _ => by
    simp only [compArms, reduceCtorEq] at hc
  | ⟨p, xs, none, body⟩ :: arms, σ, pc, code, v, R, hc, ha, hv, e, hb, hw => by
    simp only [compArms, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some, Prod.exists,
      Option.some.injEq] at hc
    obtain ⟨c, ts, h₁, b, h₂, rest, h₃, hts, rfl⟩ := hc
    generalize hnx : pc + 2 + c.length + 1 + b.length + 1 + xs.length + 1 = next at ha h₃ ⊢
    have hlen : pc + ([Instr.jump (pc + 2), Instr.jump next] ++ c ++ [Instr.num r 0] ++ b ++
        [Instr.move r (r + 1 + xs.length)] ++ clears r xs.length ++
        [Instr.jump (next + rest.length)] ++ rest).length = next + rest.length := by
      simp only [clears, List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range']
      omega
    rw [hlen]
    have a₁ := ha.left.left.left.left.left.left.left
    have a₂ := ha.left.left.left.left.left.left.right
    have a₃ := (ha.left.left.left.left.left.right.cast (pc' := pc + 2 + c.length) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)).head
    have a₄ := ha.left.left.left.left.right.cast (pc' := pc + 2 + c.length + 1) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have a₅ := (ha.left.left.left.right.cast (pc' := pc + 2 + c.length + 1 + b.length) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)).head
    have a₆ := ha.left.left.right.cast (pc' := pc + 2 + c.length + 1 + b.length + 1) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have a₇ := (ha.left.right.cast
      (pc' := pc + 2 + c.length + 1 + b.length + 1 + xs.length) (by
        simp only [clears, List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range']
        omega)).head
    have a₈ := ha.right.cast (pc' := next) (by
      simp only [clears, List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range']
      omega)
    have s₀ : Star P (K.at pc R wd) (K.at (pc + 2) R wd) := .jump a₁.head
    have hm := pat_star p (P := P) (D := D) (K := K) (wd := wd) (R := R) h₁ a₂ hv
      (by omega) (.inl (Nat.lt_succ_self r)) (by omega)
    simp only [Eval.select]
    match hmo : p.matchOn v, hm with
    | none, ⟨R', s, hk⟩ =>
      have low : ∀ y ≤ r, look R' y = look R y := fun y hy =>
        hk y (by omega) (.inl (Nat.lt_succ_of_le hy))
      refine Post.from (r' := r) (R' := R') ?_ ((s₀.trans s).trans (.jump a₁.tail.head))
        (fun y hy _ => low y (Nat.le_of_lt hy)) (Nat.le_refl _)
      exact arms_post h arms h₃ a₈ (by rw [low r (Nat.le_refl r)]; exact hv)
        (e.same fun q hq _ => low _ (Nat.le_of_lt (hb.lt q hq))) hb hw
    | some us, ⟨R', s, hus, hk⟩ =>
      have low : ∀ y < r, look (put R' r (.num 0)) y = look R y := fun y hy =>
        (Builds.look_put_ne _ _ (Nat.ne_of_lt hy)).trans (hk y (by omega) (.inl (by omega)))
      have hus' : Holds D (r + 1) ts us (put R' r (.num 0)) := hus.same fun y h₁ _ =>
        Builds.look_put_ne _ _ (by omega : y ≠ r)
      have e' : Env D (put R' r (.num 0)) ρ Γ := e.same fun q hq _ => low _ (hb.lt q hq)
      simp only [show xs.length = us.length from (hus.1.trans hts).symm, ite_true]
      refine Post.from (r' := r) ?_ ((s₀.trans s).trans (.num a₃)) (fun y hy _ => low y hy)
        (Nat.le_refl _)
      refine Post.finish (vars_post (r' := r + 1 + xs.length) hts hus' e' (Nat.le_succ r)
        (by omega) fun ρ' e₁ => h K F l body τ _ _ _ b ρ' w _ wd h₂ a₄ e₁
          (hb.next.binds hts) hw) ?_
      intro u ρ₁ w₁ R₁ wd₁ hu e₁ _
      obtain ⟨R₂, s₂, hR₂⟩ := Star.clears (wd := wd₁) _ _
        (R := put (put R₁ (r + 1 + xs.length) default) r (look R₁ (r + 1 + xs.length))) a₆
      have keep : ∀ y < r, look R₂ y = look R₁ y := fun y hy =>
        (hR₂ y (by omega)).trans ((Builds.look_put_ne _ _ (by omega : y ≠ r)).trans
          (Builds.look_put_ne _ _ (by omega : y ≠ r + 1 + xs.length)))
      refine ⟨R₂, ((Star.move a₅).trans s₂).trans (.jump a₇), ?_,
        e₁.same fun q hq _ => keep _ (hb.lt q hq), fun y hy _ => keep y hy⟩
      simp only [InReg, hR₂ r (Nat.lt_succ_self r), Builds.look_put_same]
      exact hu

end Translate

end Counts

end Stilt
