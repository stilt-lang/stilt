import Stilt.Counts.Translate.Exprs

/-!
# The code of a pattern

`pat_star`: the code of a pattern ends with the parts that it binds in registers when the calculus
says that it matches, and jumps to the next arm when it says that it doesn't.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put slot?)

variable {P : Prog} {D : Known} {K : Site} {wd : World} {R R₁ R₂ : List Val} {σ τ : Ty}
  {b t q i pc fin fail mid : Nat} {ts ts' : List Ty} {S : State (List Val) Val} {ws : List Val}
  {m m' : Option (List Value)} {code : List Instr} {v : Value} {vs : List Value}

/-- What the code of a pattern has done from the state `S`, whose registers are `R`, when the
calculus gives `m` for the pattern: it is at `fin` with what it binds in the registers from `b` on,
or at `fail`. Under `t`, only the registers of what it binds have changed. -/
def Matched (P : Prog) (D : Known) (K : Site) (b t fail fin : Nat) (ts : List Ty) (R : List Val)
    (wd : World) (S : State (List Val) Val) : Option (List Value) → Prop
  | some us => ∃ R', Star P S (K.at fin R' wd) ∧ Holds D b ts us R' ∧
      ∀ y < t, (y < b ∨ b + ts.length ≤ y) → look R' y = look R y
  | none => ∃ R', Star P S (K.at fail R' wd) ∧
      ∀ y < t, (y < b ∨ b + ts.length ≤ y) → look R' y = look R y

/-- Code that starts later, and that keeps what is under `t`. -/
theorem Matched.from {S' : State (List Val) Val} {t' : Nat}
    (h : Matched P D K b t' fail fin ts R₁ wd S' m) (hs : Star P S S') (ht : t ≤ t')
    (hR : ∀ y < t, (y < b ∨ b + ts.length ≤ y) → look R₁ y = look R y) :
    Matched P D K b t fail fin ts R wd S m := by
  match m, h with
  | some us, ⟨R', s, hu, hk⟩ =>
    exact ⟨R', hs.trans s, hu, fun y hy ho =>
      (hk y (Nat.lt_of_lt_of_le hy ht) ho).trans (hR y hy ho)⟩
  | none, ⟨R', s, hk⟩ =>
    exact ⟨R', hs.trans s, fun y hy ho => (hk y (Nat.lt_of_lt_of_le hy ht) ho).trans (hR y hy ho)⟩

/-- A pattern that binds nothing, whose code puts 0 in the register `t` when it matches, and 1 when
it doesn't. -/
theorem test_from {c : Prop} [Decidable c] {i : Instr}
    (hc : CodeAt P K.fn pc [i, .branch t fail])
    (hop : Star P (K.at pc R wd) (K.at (pc + 1) (put R t (.num (if c then 0 else 1))) wd))
    (hf : fin = pc + 2) :
    Matched P D K b t fail fin [] R wd (K.at pc R wd) (if c then some [] else none) := by
  subst hf
  have hbr := Star.branch (wd := wd) (R := put R t (.num (if c then 0 else 1))) hc.tail.head
    (Builds.look_put_same ..)
  have keep : ∀ u : Val, ∀ y < t, look (put R t u) y = look R y := fun u y hy =>
    Builds.look_put_ne _ _ (Nat.ne_of_lt hy)
  by_cases h : c
  · rw [ite_eq_left h] at hop hbr ⊢
    exact ⟨_, hop.trans hbr, .nil, fun y hy _ => keep _ y hy⟩
  · rw [ite_eq_right h] at hop hbr ⊢
    exact ⟨_, hop.trans hbr, fun y hy _ => keep _ y hy⟩

/-- A pattern whose code tests a number. -/
theorem test_star {k n : Int64} {c : Prop} [Decidable c]
    (hc : CodeAt P K.fn pc [.op t (differs k) [q], .branch t fail]) (hq : look R q = .num n)
    (hk : n = k ↔ c) (hf : fin = pc + 2) :
    Matched P D K b t fail fin [] R wd (K.at pc R wd) (if c then some [] else none) := by
  refine test_from hc ?_ hf
  have hop := Star.op (wd := wd) (R := R) (ns := [n]) hc.head (by simp [hq]) rfl
  by_cases h : c
  · rw [ite_eq_left (hk.2 h)] at hop
    rw [ite_eq_left h]; exact hop
  · rw [ite_eq_right fun he => h (hk.1 he)] at hop
    rw [ite_eq_right h]; exact hop

/-- A pattern whose code tests a string. -/
theorem string_star {s s' : String}
    (hc : CodeAt P K.fn pc [.compute t (another s) [q], .branch t fail])
    (hq : look R q = (Tree.node (bytes s')).val) (hf : fin = pc + 2) :
    Matched P D K b t fail fin [] R wd (K.at pc R wd) (if s = s' then some [] else none) := by
  refine test_from hc ?_ hf
  have hx : reads byValue K.store R [q] = .ok [.node (bytes s')] := by
    have : byValue.whole K.store (look R q) = .ok (.node (bytes s')) := by
      rw [hq]; exact Tree.whole_val _
    simp only [reads, this]; rfl
  have hop := Star.compute (wd := wd) hc.head hx rfl
  by_cases h : s = s'
  · rw [ite_eq_left (by rw [h])] at hop
    rw [ite_eq_left h]; exact hop
  · rw [ite_eq_right fun he => h (bytes_inj (by injection he with he; exact he.symm))] at hop
    rw [ite_eq_right h]; exact hop

theorem fits_inv {n : Int} (h : fits σ n = true) : ∃ k, σ = .int k ∧ k.Contains n := by
  cases σ <;> simp only [fits, Bool.false_eq_true, decide_eq_true_eq] at h
  exact ⟨_, rfl, h⟩

/-- A part of a node, taken to the register `t`. -/
theorem take_star {u : Val} (hc : CodeAt P K.fn pc [.num t (.ofNat i), .part t q t])
    (hq : look R q = .node ws) (hqt : q < t) (hi : i < most) (hu : ws[i]? = some u) :
    ∃ R₁, Star P (K.at pc R wd) (K.at (pc + 2) R₁ wd) ∧ look R₁ t = u ∧
      ∀ y, y ≠ t → look R₁ y = look R y := by
  refine ⟨_, (Star.num hc.head).trans (Star.part hc.tail.head
    ((Builds.look_put_ne _ _ (Nat.ne_of_lt hqt)).trans hq) (Builds.look_put_same ..)
    (slot_ofNat hi (List.getElem?_eq_some_iff.1 hu).1)), ?_, fun y hy => ?_⟩
  · rw [Builds.look_put_same, List.getD_eq_getElem?_getD, hu]; rfl
  · rw [Builds.look_put_ne _ _ hy, Builds.look_put_ne _ _ hy]

/-- What two patterns bind, when both match. -/
def joined : Option (List Value) → Option (List Value) → Option (List Value)
  | some us, some us' => some (us ++ us')
  | _, _ => none

/-- A pattern on a part, then the patterns on the parts after it. -/
theorem Matched.next {u : Val} (hc : CodeAt P K.fn pc [.num t (.ofNat i), .part t q t])
    (hq : look R q = .node ws) (hqt : q < t) (hqb : q < b ∨ b + (ts ++ ts').length ≤ q)
    (hbt : b + (ts ++ ts').length ≤ t) (hi : i < most) (hu : ws[i]? = some u)
    (h₁ : ∀ R₁, look R₁ t = u → Matched P D K b (t + 1) fail mid ts R₁ wd (K.at (pc + 2) R₁ wd) m)
    (hn : instr? P K.fn mid = some (.num t 0))
    (h₂ : ∀ R₂, look R₂ q = .node ws →
      Matched P D K (b + ts.length) t fail fin ts' R₂ wd (K.at (mid + 1) R₂ wd) m') :
    Matched P D K b t fail fin (ts ++ ts') R wd (K.at pc R wd) (joined m m') := by
  rw [List.length_append] at hqb hbt
  obtain ⟨R₁, s₁, ht, hR₁⟩ := take_star (wd := wd) hc hq hqt hi hu
  have h := h₁ R₁ ht
  match m, h with
  | none, ⟨R', s, hk⟩ =>
    refine ⟨R', s₁.trans s, fun y hy ho => ?_⟩
    rw [List.length_append] at ho
    rw [hk y (by omega) (by omega), hR₁ y (by omega)]
  | some us, ⟨R', s, hus, hk⟩ =>
    have hq' : look (put R' t (.num 0)) q = .node ws := by
      rw [Builds.look_put_ne _ _ (by omega : q ≠ t), hk q (by omega) (by omega),
        hR₁ q (by omega)]
      exact hq
    have hs := (s₁.trans s).trans (.num hn)
    match m', h₂ _ hq' with
    | none, ⟨R'', s', hk'⟩ =>
      refine ⟨R'', hs.trans s', fun y hy ho => ?_⟩
      rw [List.length_append] at ho
      rw [hk' y hy (by omega), Builds.look_put_ne _ _ (by omega : y ≠ t),
        hk y (by omega) (by omega), hR₁ y (by omega)]
    | some us', ⟨R'', s', hus', hk'⟩ =>
      refine ⟨R'', hs.trans s', .append (hus.same fun y h₁ h₂ => ?_) hus', fun y hy ho => ?_⟩
      · rw [hk' y (by omega) (by omega), Builds.look_put_ne _ _ (by omega : y ≠ t)]
      · rw [List.length_append] at ho
        rw [hk' y hy (by omega), Builds.look_put_ne _ _ (by omega : y ≠ t),
          hk y (by omega) (by omega), hR₁ y (by omega)]

/-! ## Variants by their positions -/

theorem ctorAt_inv {T C : Name} {args τs : List Ty} {k : Nat}
    (h : ctorAt D (.variant T args) C = some (k, τs)) : ∃ d, D.variant? T = some d ∧
      (d.ctorsAt args).findIdx? (·.1 == C) = some k ∧ (∃ c, (d.ctorsAt args)[k]? = some (c, τs)) ∧
        k < most := by
  simp only [ctorAt, Option.bind_eq_bind, Option.bind_eq_some_iff, ensure_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨d, h₁, k', h₂, ⟨c, τs'⟩, h₃, h₄, rfl, rfl⟩ := h
  exact ⟨d, h₁, h₂, ⟨c, h₃⟩, h₄⟩

/-- Two variants of a type have two positions. -/
theorem ctorAt_ne {T C C' : Name} {args τs τs' : List Ty} {k k' : Nat}
    (h : ctorAt D (.variant T args) C = some (k, τs))
    (h' : ctorAt D (.variant T args) C' = some (k', τs')) (hne : C ≠ C') :
    Int64.ofNat k' ≠ .ofNat k := by
  obtain ⟨d, h₁, h₂, _, h₃⟩ := ctorAt_inv h
  obtain ⟨d', h₁', h₂', _, h₃'⟩ := ctorAt_inv h'
  rw [h₁] at h₁'; cases h₁'
  intro he
  have := congrArg Int64.toInt he
  unfold most at h₃ h₃'
  rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)] at this
  have hk : k' = k := by omega
  subst hk
  obtain ⟨_, e₁, _⟩ := lookup_findIdx h₂
  obtain ⟨_, e₂, _⟩ := lookup_findIdx h₂'
  rw [e₁] at e₂; cases e₂; exact hne rfl

/-! ## Every pattern -/

mutual

/-- **The code of a pattern** says what the calculus says of the pattern and the value. -/
theorem pat_star : ∀ (p : Pattern) {σ : Ty} {q b t pc fail : Nat} {code : List Instr}
    {ts : List Ty} {v : Value} {R : List Val}, pat D p σ q b t pc fail = some (code, ts) →
      CodeAt P K.fn pc code → Rep D σ v (look R q) → q < t → (q < b ∨ b + ts.length ≤ q) →
        b + ts.length ≤ t →
          Matched P D K b t fail (pc + code.length) ts R wd (K.at pc R wd) (p.matchOn v)
  | .wild, σ, q, b, t, pc, fail, code, ts, v, R, hp, _, _, _, _, _ => by
    simp only [pat, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [Pattern.matchOn]
    exact ⟨R, .refl _, .nil, fun _ _ _ => rfl⟩
  | .bind x, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, _, _, _ => by
    simp only [pat, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [Pattern.matchOn]
    refine ⟨put R b (look R q), .copy hc.head,
      .cons (by rw [Builds.look_put_same]; exact hv) .nil, fun y _ ho => ?_⟩
    rw [List.length_singleton] at ho
    exact Builds.look_put_ne _ _ (by omega : y ≠ b)
  | .int n, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, _, _, _ => by
    simp only [pat, ensure_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨hf, rfl, rfl⟩ := hp
    obtain ⟨k, rfl, hn⟩ := fits_inv hf
    obtain ⟨m, hm, rfl, hu⟩ := hv.ints_inv
    simp only [Pattern.matchOn]
    exact test_star hc hu ((ofInt_inj hm hn).trans eq_comm) rfl
  | .bool c, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, _, _, _ => by
    simp only [pat, ensure_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨c', rfl, hm⟩ := hv.bool_inv
    simp only [Pattern.matchOn]
    exact test_star hc hm (by cases c <;> cases c' <;> decide) rfl
  | .unit, σ, q, b, t, pc, fail, code, ts, v, R, hp, _, hv, _, _, _ => by
    simp only [pat, ensure_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨rfl, _⟩ := hv.unit_inv
    simp only [Pattern.matchOn]
    exact ⟨R, .refl _, .nil, fun _ _ _ => rfl⟩
  | .str s, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, _, _, _ => by
    simp only [pat, ensure_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨s', rfl, hu⟩ := hv.str_inv
    simp only [Pattern.matchOn]
    exact string_star hc hu rfl
  | .list _ _, σ, q, b, t, pc, fail, code, ts, v, R, hp, _, _, _, _, _ => by
    simp only [pat, reduceCtorEq] at hp
  | .tuple ps, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, hq, hqb, hbt => by
    cases σ <;> simp only [pat, reduceCtorEq] at hp
    rename_i τs
    obtain ⟨fs, ws, rfl, hu, hn, hl, hs⟩ := hv.record_inv (ts := positions τs) rfl
    have hτ : (positions τs).map (·.2) = τs := map_snd_positionsFrom 0 τs
    have hlen : (fs.map (·.2)).length = τs.length := by
      have := congrArg List.length hn
      simpa [length_positions] using this
    simp only [Pattern.matchOn]
    refine pats_star ps hp hc hu hlen (fun j τ a ht ha => ?_) hq hqb hbt
    have hlt : j < ws.length := by
      have := (List.getElem?_eq_some_iff.1 ha).1
      rwa [List.length_map, hl] at this
    exact ⟨_, by rw [Nat.zero_add]; exact getD_eq hlt, hs j τ a _ (by rw [hτ]; exact ht) ha
      (getD_eq hlt)⟩
  | .record N fps, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, hq, hqb, hbt => by
    simp only [pat, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at hp
    obtain ⟨N', ts', hd, hp⟩ := hp
    obtain ⟨fs, ws, rfl, _⟩ := hv.record_inv hd
    simp only [Pattern.matchOn]
    exact fieldPats_star fps hp hc hv hq hqb hbt
  | .variant T C ps, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, hq, hqb, hbt => by
    simp only [pat, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨k, τs, hk, c, ts₁, h₁, rfl, rfl⟩ := hp
    cases σ <;> simp only [ctorAt, reduceCtorEq] at hk
    rename_i T' args
    replace hk : ctorAt D (.variant T' args) C = some (k, τs) := hk
    generalize hu : look R q = u at hv
    cases hv with
    | record hd => simp [fieldsOf] at hd
    | @variant _ C' _ τs' k' vs ws hk' hτ hl hs =>
      -- The first word says which variant the value is.
      have hc' : CodeAt P K.fn pc ([.num t (.ofNat 0), .part t q t] ++
        [.op t (differs (.ofNat k)) [t], .branch t fail] ++ c) := hc
      obtain ⟨R₁, s₁, ht, hR₁⟩ := take_star (wd := wd) (i := 0) hc'.left.left hu hq
        (by decide) rfl
      have hiff : Int64.ofNat k' = .ofNat k ↔ C = C' :=
        ⟨fun he => Decidable.byContradiction fun hne => ctorAt_ne hk hk' hne he, fun he => by
          subst he; rw [hk] at hk'; cases hk'; rfl⟩
      have h := test_star (P := P) (D := D) (K := K) (wd := wd) (R := R₁) (b := b) (t := t)
        (fail := fail) (fin := pc + 4) hc'.left.right ht hiff rfl
      simp only [Pattern.matchOn]
      by_cases he : C = C'
      · subst he
        rw [hk] at hk'; cases hk'
        simp only [ite_true] at h ⊢
        obtain ⟨R₂, s₂, _, hR₂⟩ := h
        have keep : ∀ y < t, look R₂ y = look R y := fun y hy =>
          (hR₂ y hy (by rw [List.length_nil]; omega)).trans (hR₁ y (by omega))
        have := pats_star ps (R := R₂) h₁ hc'.right
          ((keep q hq).trans hu) hτ (fun j τ a ht ha => ?_) hq hqb hbt
        · rw [List.length_append, ← Nat.add_assoc]
          exact this.from (s₁.trans s₂) (Nat.le_refl _) fun y hy _ => keep y hy
        · have hlt : j < ws.length := hl ▸ (List.getElem?_eq_some_iff.1 ha).1
          exact ⟨_, by rw [Nat.add_comm, List.getElem?_cons_succ]; exact getD_eq hlt,
            hs j τ a _ ht ha (getD_eq hlt)⟩
      · simp only [he, ite_false] at h ⊢
        obtain ⟨R₂, s₂, hR₂⟩ := h
        exact ⟨R₂, s₁.trans s₂, fun y hy _ =>
          (hR₂ y hy (by rw [List.length_nil]; omega)).trans (hR₁ y (by omega))⟩
  | .or p p', σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, hq, hqb, hbt => by
    simp only [pat, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨c, ts₁, h₁, c', ts₂, h₂, rfl, rfl, rfl⟩ := hp
    have hj := hc.left.left.left
    have hc₁ := hc.left.left.right
    have hj' := (hc.left.right.cast (pc' := pc + 2 + c.length) (by simp; omega)).head
    have hc₂ := hc.right.cast (pc' := pc + 2 + c.length + 1) (by simp; omega)
    have hfin : pc + ([Instr.jump (pc + 2), .jump (pc + 2 + c.length + 1)] ++ c ++
        [Instr.jump (pc + 2 + c.length + 1 + c'.length)] ++ c').length =
        pc + 2 + c.length + 1 + c'.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hfin]
    have ih := pat_star p h₁ hc₁ hv hq hqb hbt
    simp only [Pattern.matchOn]
    match hm : p.matchOn v, ih with
    | some us, ⟨R', s, hu, hk⟩ =>
      exact ⟨R', ((Star.jump hj.head).trans s).trans (.jump hj'), hu, hk⟩
    | none, ⟨R', s, hk⟩ =>
      have := pat_star p' (R := R') h₂ hc₂ (by rw [hk q hq hqb]; exact hv) hq hqb hbt
      exact this.from (((Star.jump hj.head).trans s).trans (.jump hj.tail.head)) (Nat.le_refl _) hk
  | .const _ p, σ, q, b, t, pc, fail, code, ts, v, R, hp, hc, hv, hq, hqb, hbt => by
    simp only [pat, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨c, ts₁, h₁, rfl, rfl, rfl⟩ := hp
    have ih := pat_star p h₁ hc hv hq hqb hbt
    simp only [Pattern.matchOn]
    match hm : p.matchOn v, ih with
    | some us, ⟨R', s, _, hk⟩ => exact ⟨R', s, .nil, hk⟩
    | none, ⟨R', s, hk⟩ => exact ⟨R', s, hk⟩

/-- The code of patterns on the parts of a node, the first at the position `i`. -/
theorem pats_star : ∀ (ps : List Pattern) {τs : List Ty} {i q b t pc fail : Nat}
    {code : List Instr} {ts : List Ty} {vs : List Value} {ws R : List Val},
    pats D ps τs i q b t pc fail = some (code, ts) → CodeAt P K.fn pc code →
      look R q = .node ws → vs.length = τs.length →
      (∀ (j : Nat) τ v, τs[j]? = some τ → vs[j]? = some v →
        ∃ w, ws[i + j]? = some w ∧ Rep D τ v w) →
      q < t → (q < b ∨ b + ts.length ≤ q) → b + ts.length ≤ t →
        Matched P D K b t fail (pc + code.length) ts R wd (K.at pc R wd) (matchOnAll ps vs)
  | [], [], i, q, b, t, pc, fail, code, ts, vs, ws, R, hp, _, _, hl, _, _, _, _ => by
    simp only [pats, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases List.eq_nil_of_length_eq_zero hl
    simp only [matchOnAll]
    exact ⟨R, .refl _, .nil, fun _ _ _ => rfl⟩
  | p :: ps, τ :: τs, i, q, b, t, pc, fail, code, ts, vs, ws, R, hp, hc, hu, hl, hs, hq, hqb,
      hbt => by
    simp only [pats, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, ensure_some,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨c, ts₁, h₁, c', ts₂, h₂, hi, rfl, rfl⟩ := hp
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      obtain ⟨u, hu₀, hv⟩ := hs 0 τ v rfl rfl
      have hc₁ := hc.left.left.right
      have hn := (hc.left.right.cast (pc' := pc + 2 + c.length) (by simp; omega)).head
      have hc₂ := hc.right.cast (pc' := pc + 2 + c.length + 1) (by simp; omega)
      have hfin : pc + ([Instr.num t (.ofNat i), .part t q t] ++ c ++ [Instr.num t 0] ++
          c').length =
          pc + 2 + c.length + 1 + c'.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [hfin]
      have hbt' := hbt
      rw [List.length_append] at hbt'
      simp only [matchOnAll]
      change Matched _ _ _ _ _ _ _ _ _ _ _ (joined _ _)
      refine Matched.next hc.left.left.left hu hq hqb hbt hi hu₀ (fun R₁ ht => ?_) hn
        fun R₂ hq₂ => ?_
      · exact pat_star p h₁ hc₁ (by rw [ht]; exact hv) (Nat.lt_succ_self t) (.inr (by omega))
          (by omega)
      · refine pats_star ps h₂ hc₂ hq₂ (by simpa using hl) (fun j τ' v' ht hv' => ?_) hq
          (by rw [List.length_append] at hqb; omega) (by omega)
        have := hs (j + 1) τ' v' (by simpa using ht) (by simpa using hv')
        rwa [show i + (j + 1) = i + 1 + j by omega] at this
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _ => by
    simp only [pats, reduceCtorEq] at hp
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hp, _, _, _, _, _, _, _ => by
    simp only [pats, reduceCtorEq] at hp

/-- The code of the field patterns of a record. -/
theorem fieldPats_star : ∀ (fps : List (Name × Pattern)) {σ : Ty} {q b t pc fail : Nat}
    {code : List Instr} {ts : List Ty} {N : Name} {fs : List (Name × Value)} {R : List Val},
    fieldPats D fps σ q b t pc fail = some (code, ts) → CodeAt P K.fn pc code →
      Rep D σ (.record N fs) (look R q) → q < t → (q < b ∨ b + ts.length ≤ q) →
        b + ts.length ≤ t →
          Matched P D K b t fail (pc + code.length) ts R wd (K.at pc R wd) (matchOnFields fps fs)
  | [], σ, q, b, t, pc, fail, code, ts, N, fs, R, hp, _, _, _, _, _ => by
    simp only [fieldPats, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [matchOnFields]
    exact ⟨R, .refl _, .nil, fun _ _ _ => rfl⟩
  | (f, p) :: fps, σ, q, b, t, pc, fail, code, ts, N, fs, R, hp, hc, hv, hq, hqb, hbt => by
    simp only [fieldPats, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨i, τ, hf, c, ts₁, h₁, c', ts₂, h₂, rfl, rfl⟩ := hp
    obtain ⟨N', ts', hd, hi, hτ, hm⟩ := fieldAt_inv hf
    obtain ⟨fs', ws, he, hu, hn, hl, hs⟩ := hv.record_inv hd
    cases he
    obtain ⟨a, ha, hlk, _⟩ := lookup_findIdx ((findIdx_names hn).trans hi)
    have hlt : i < ws.length := hl ▸ (List.getElem?_eq_some_iff.1 ha).1
    have ha' : (fs.map (·.2))[i]? = some a := by rw [List.getElem?_map, ha]; rfl
    have hc₁ := hc.left.left.right
    have hn' := (hc.left.right.cast (pc' := pc + 2 + c.length) (by simp; omega)).head
    have hc₂ := hc.right.cast (pc' := pc + 2 + c.length + 1) (by simp; omega)
    have hfin : pc + ([Instr.num t (.ofNat i), .part t q t] ++ c ++ [Instr.num t 0] ++
        c').length = pc + 2 + c.length + 1 + c'.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hfin]
    have hbt' := hbt
    rw [List.length_append] at hbt'
    simp only [matchOnFields, hlk]
    change Matched _ _ _ _ _ _ _ _ _ _ _ (joined _ _)
    refine Matched.next hc.left.left.left hu hq hqb hbt hm (getD_eq hlt) (fun R₁ ht => ?_) hn'
      fun R₂ hq₂ => ?_
    · exact pat_star p h₁ hc₁ (by rw [ht]; exact hs i τ a _ hτ ha' (getD_eq hlt))
        (Nat.lt_succ_self t) (.inr (by omega)) (by omega)
    · exact fieldPats_star fps h₂ hc₂ (by rw [hq₂, ← hu]; exact hv) hq
        (by rw [List.length_append] at hqb; omega) (by omega)

end

end Translate

end Counts

end Stilt
