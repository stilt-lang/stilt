import Stilt.Builds.Elements

/-!
# A copy in a buffer that is there

`xs = ys` may copy the elements of `ys` into the list that `xs` holds, when nothing else holds that
list. The source may be inside that list, as in `kids = kids[0].kids`: a reference more to each
element is counted before what the list held is released.
-/

namespace Stilt

namespace Builds

theorem dup_cell_ne {h : Heap} {w : Word} {a : Nat} (hw : w ≠ .ref a) :
    (dup h w).cell? a = h.cell? a := by
  cases w with
  | num n => rfl
  | ref b =>
    rcases dup_ref h b with hd | ⟨c, _, _, hd⟩
    · rw [hd]
    · rw [hd, Heap.cell?_write_ne fun he => hw (by rw [he])]

theorem dupAll_cell_ne {h : Heap} {ws : List Word} {a : Nat} (hw : .ref a ∉ ws) :
    (dupAll h ws).cell? a = h.cell? a := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.mem_cons, not_or] at hw
    exact (ih hw.2).trans (dup_cell_ne fun he => hw.1 he.symm)

theorem At.mono {h h' : Heap} {is : List Int64} {w e : Word} (ha : At h is w e)
    (hh : ∀ a c, h.cell? a = some c → ∃ c', h'.cell? a = some c' ∧ c'.items = c.items) :
    At h' is w e := by
  induction is generalizing w with
  | nil => exact ha
  | cons i is ih =>
    cases w with
    | num n =>
      obtain ⟨k, hk, _⟩ := ha
      simp only [Word.items, List.length_nil, slot?_zero] at hk
      cases hk
    | ref b =>
      obtain ⟨c, k, hc, hk, _, ha⟩ := ha.step
      obtain ⟨c', hc', hi⟩ := hh b c hc
      exact ⟨k, by simpa [Word.items, hc', hi] using hk,
        by simpa [Word.items, hc', hi] using ih ha⟩

/-- **A copy of an element of a list leaves that list, and those above it, held alone.** -/
theorem Good.dup_item {h : Heap} {w e : Word} {v : Val} {ps : List Pair} {b : Nat} {c : Cell}
    (g : Good h ((w, v) :: ps)) {js is : List Int64} (hs : Sole h w js)
    (hlen : js.length ≤ is.length) (ha : At h is w (.ref b)) (hc : h.cell? b = some c)
    (hm : e ∈ c.items) : Sole (Builds.dup h e) w js := by
  cases e with
  | num n => exact hs
  | ref a =>
    rcases dup_ref h a with hd | ⟨ca, hca, _, hd⟩
    · rw [hd]; exact hs
    · rw [hd]
      refine hs.off (b := a) (fun ho => ?_) fun a' hne => Heap.cell?_write_ne hne _
      obtain ⟨js₁, js₂, rfl, hj⟩ := ho.at
      obtain ⟨ca', hca', h1⟩ := hs.prefix.at hj
      rcases List.eq_nil_or_concat js₁ with rfl | ⟨js₁, j, rfl⟩
      · cases hj
        exact Heap.not_mem_of_refs (g.sole hca' h1).1 hc hm
      · rw [List.concat_eq_append] at hj hs hlen
        obtain ⟨b', c', hjb, hc', hm'⟩ := hj.snoc
        by_cases hne : b = b'
        · subst hne
          have hs' : Sole h w js₁ := hs.prefix.prefix
          have := g.depth _ js₁ is b rfl hs' hjb ha
          simp at hlen
          omega
        · have := Heap.two_refs hne hc hc' hm hm'
          have := g.counts a ca' hca'
          omega

/-- A reference more to each element of the list at `b`, which code reaches from what it holds at
`a`: no other word that code holds loses what it stands for or reaches alone, and `a` still reaches
alone the lists down to that one. -/
theorem Good.dupAll_at {ps : List Pair} {a b : Nat} {v : Val} {is : List Int64} (ws : List Word) :
    ∀ (vs : List Val) (h : Heap) (rs : List Pair), ws.length = vs.length →
      Good h (rs ++ (.ref a, v) :: ps) → At h is (.ref a) (.ref b) →
      (∃ c, h.cell? b = some c ∧ ∀ w ∈ ws, w ∈ c.items) →
      (∀ p ∈ ws.zip vs, Reads h p.1 p.2) →
      ∃ rs' : List Pair, rs'.Perm (ws.zip vs ++ rs) ∧
        Good (Builds.dupAll h ws) (rs' ++ (.ref a, v) :: ps) ∧ Keeps h (Builds.dupAll h ws) ps ∧
        ∀ js, js.length ≤ is.length → Sole h (.ref a) js →
          Sole (Builds.dupAll h ws) (.ref a) js := by
  induction ws with
  | nil => exact fun vs h rs _ g _ _ _ => ⟨rs, by simp, g, .refl h ps, fun _ _ => id⟩
  | cons w ws ih =>
    intro vs h rs hlen g hat ⟨c, hc, hin⟩ hall
    cases vs with
    | nil => simp at hlen
    | cons u vs =>
      have gp : Good h ((.ref a, v) :: (rs ++ ps)) := g.perm List.perm_middle
      have hclear : Clear h ps b :=
        (gp.clear_root.sub fun p hm => List.mem_append_right _ hm).at g
          (fun p hm => by simp [hm]) hat
      obtain ⟨g', hk⟩ := g.dup (ps := ps) (w := w) (v := u)
        (hall (w, u) (by simp)) fun e he => g.clear_item (fun p hm => by simp [hm]) hclear hc
          (he ▸ hin w (by simp))
      obtain ⟨c', hc', hi⟩ := dup_cell? (w := w) hc
      obtain ⟨rs', hp, g'', hk', hs'⟩ := ih vs (Builds.dup h w) ((w, u) :: rs)
        (by simpa using hlen) g' (hat.mono fun _ _ => dup_cell?)
        ⟨c', hc', fun x hx => hi ▸ hin x (List.mem_cons_of_mem _ hx)⟩
        fun p hm => (hall p (by simp [List.zip_cons_cons, hm])).mono fun _ _ => dup_cell?
      exact ⟨rs', hp.trans (by simp), g'', hk.trans hk', fun js hj hs =>
        hs' js hj (gp.dup_item hs hj hat hc (hin w (by simp)))⟩

/-- The elements `ws`, whose references are in hand, take the place of those of a list held alone,
which are released. -/
theorem Good.fill {h : Heap} {a : Nat} {ps rs : List Pair} {c : Cell} {u : Val} {ws : List Word}
    {vs : List Val} (g : Good h ((.ref a, u) :: (rs ++ ps))) (hc : h.cell? a = some c)
    (h1 : c.rc = 1) (hlen : ws.length = vs.length) (hp : rs.Perm (ws.zip vs)) :
    Good (Builds.release (h.write a (some { c with items := ws })) c.items)
        ((.ref a, .list vs) :: ps) ∧
      Keeps h (Builds.release (h.write a (some { c with items := ws })) c.items) ps ∧
      Sole (Builds.release (h.write a (some { c with items := ws })) c.items) (.ref a) [] := by
  obtain ⟨c', us, hc', rfl, hlen', hall⟩ := (g.reads _ List.mem_cons_self).items
  rw [hc] at hc'; cases hc'
  obtain ⟨hr0, hroot⟩ := g.sole hc h1
  have hoff : ∀ b, b ≠ a → (h.write a (some { c with items := ws })).cell? b = h.cell? b :=
    fun b hb => Heap.cell?_write_ne hb _
  have hkeep := g.elsewhere hc h1 hoff
  have hnew := Heap.cell?_write_same hc (some { c with items := ws })
  have hcount : ∀ b, roots rs b = ws.count (.ref b) := fun b => by
    rw [roots_perm hp, roots_zip hlen]
  have g₂ : Good (h.write a (some { c with items := ws }))
      (c.items.zip us ++ (.ref a, .list vs) :: ps) := by
    refine g.write hc (fun q hm => ?_) (fun b hb => ?_) (fun d hd => ?_) (fun d hd b hb => ?_)
    · rcases List.mem_append.1 hm with hm | hm
      · refine (zip_reads hlen' hall q hm).elsewhere (fun he => ?_) hr0 hoff
        exact Heap.not_mem_of_refs hr0 hc (he ▸ (List.of_mem_zip hm).1)
      rcases List.mem_cons.1 hm with rfl | hm
      · refine .list hnew hlen fun i hi => ?_
        have hmem : (ws.getD i default, vs.getD i default) ∈ rs := hp.mem_iff.2 (by
          have hi' : i < (ws.zip vs).length := by rw [List.length_zip]; omega
          have := List.getElem_mem hi'
          simpa [List.getD_eq_getElem?_getD, hi, hlen ▸ hi, List.getElem_zip] using this)
        exact (hkeep _ (List.mem_append_left _ hmem)).1 _
          (g.reads _ (List.mem_cons_of_mem _ (List.mem_append_left _ hmem)))
      · exact (hkeep q (List.mem_append_right _ hm)).1 _
          (g.reads q (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))
    · simp only [countIn, roots_append, roots_cons, roots_zip hlen', hcount, Word.ref.injEq,
        Ne.symm hb, ite_false]
      omega
    · cases hd
      have h₁ := Heap.refs_write hc (some { c with items := ws }) a
      have h₂ : c.items.count (.ref a) = 0 :=
        List.count_eq_zero.2 (Heap.not_mem_of_refs hr0 hc)
      have h₃ : ∀ qs : List Pair, (∀ q ∈ qs, q ∈ rs ++ ps) → roots qs a = 0 := fun qs hq =>
        List.count_eq_zero.2 fun hm => by
          obtain ⟨q, hq', he⟩ := List.mem_map.1 hm
          exact hroot q (hq q hq') he
      have h₄ := h₃ rs fun q hq => List.mem_append_left _ hq
      have h₅ := h₃ ps fun q hq => List.mem_append_right _ hq
      rw [hcount] at h₄
      simp only [countIn] at h₁
      simp only [roots_append, roots_cons, roots_zip hlen', ite_true]
      omega
    · cases hd
      obtain ⟨p, hpm, hpe⟩ : ∃ p ∈ rs, p.1 = .ref b := by
        have : Word.ref b ∈ (ws.zip vs).map (·.1) := by rw [zip_fst hlen]; exact hb
        obtain ⟨p, hpm, hpe⟩ := List.mem_map.1 this
        exact ⟨p, hp.mem_iff.2 hpm, hpe⟩
      exact g.lt (List.mem_cons_of_mem _ (List.mem_append_left _ hpm)) hpe
  obtain ⟨g₃, hk₃⟩ := g₂.release
  rw [zip_fst hlen'] at g₃ hk₃
  exact ⟨g₃, (hkeep.sub fun p hm => List.mem_append_right _ hm).trans
    (hk₃.sub fun p hm => List.mem_cons_of_mem _ hm),
    (hk₃ _ List.mem_cons_self).2 [] ⟨_, hnew, h1⟩⟩

/-- **A list copied into the buffer that a variable holds alone** gives the variable that list's
value, still held alone, and changes nothing that another variable holds or reaches alone, but the
lists that the one copied leads to. -/
theorem Rel.refill {ex : List Pair} {s : HState} {v : VState} (r : Rel [] s v ex) {d y : Var}
    {a b : Nat} {is : List Int64} {c : Cell} {vs : List Val} (hd : look s.vars d = .ref a)
    (ha : Sole s.heap (.ref a) []) (hy : At s.heap is (look s.vars y) (.ref b))
    (hc : s.heap.cell? b = some c) (hlen : c.items.length = vs.length)
    (hall : ∀ i, i < vs.length → Reads s.heap (c.items.getD i default) (vs.getD i default)) :
    let s' := { s with heap := Builds.refill s.heap a ((Word.ref b).items s.heap) }
    Rel [] s' (ByValue.set v d (.list vs)) ex ∧
      Only [d] [d, y] ex s v s' (ByValue.set v d (.list vs)) ∧
      (∀ js, Sole s.heap (look s.vars y) js → js.length < is.length → y ≠ d →
        Sole s'.heap (look s.vars y) js) ∧ Sole s'.heap (.ref a) [] := by
  have hitems : (Word.ref b).items s.heap = c.items := by simp [Word.items, hc]
  have hz := zip_reads hlen hall
  have gd := r.good.takeVar r.size d
  rw [hd] at gd
  have hsize : (Builds.put s.vars d default).length = (Builds.put v.vars d default).length :=
    size_put r.size d _ _
  -- The references to the copied elements, in hand, with what the other variables keep.
  obtain ⟨rs, hp, g₁, hs₁, hy₁, hex₁⟩ : ∃ rs : List Pair, rs.Perm (c.items.zip vs) ∧
      Good (dupAll s.heap c.items) ((.ref a, look v.vars d) :: (rs ++
        (frame (Builds.put s.vars d default) (Builds.put v.vars d default) ++ ex))) ∧
      (∀ z, z ∉ [d, y] → ∀ js, Sole s.heap (look s.vars z) js →
        Sole (dupAll s.heap c.items) (look s.vars z) js) ∧
      (y ≠ d → ∀ js, js.length ≤ is.length → Sole s.heap (look s.vars y) js →
        Sole (dupAll s.heap c.items) (look s.vars y) js) ∧
      Keeps s.heap (dupAll s.heap c.items) ex := by
    by_cases hyd : y = d
    · subst hyd
      rw [hd] at hy
      obtain ⟨rs, hp, g₁, hk, _⟩ := Good.dupAll_at c.items vs s.heap [] hlen gd hy
        ⟨c, hc, fun _ => id⟩ hz
      obtain ⟨h₁, h₂⟩ := others (q := []) r.size hk
      exact ⟨rs, by simpa using hp, g₁.perm List.perm_middle,
        fun z hz => h₁ z (by simpa using hz), fun h => absurd rfl h, h₂⟩
    · cases hw : look s.vars y with
      | num n => rw [hw] at hy; exact hy.num.elim
      | ref a' =>
        rw [hw] at hy
        have gy := Good.takeVar (q := [(.ref a, look v.vars d)]) hsize gd y
        rw [look_put_ne _ _ hyd, look_put_ne _ _ hyd, hw] at gy
        obtain ⟨rs, hp, g₁, hk, hs⟩ := Good.dupAll_at c.items vs s.heap [] hlen gy hy
          ⟨c, hc, fun _ => id⟩ hz
        have g₂ := Good.giveVar (q := rs ++ [(.ref a, look v.vars d)]) (w := .ref a')
          (v := look v.vars y) (ex := ex) hsize y (g₁.perm (by simp))
        have hput : ∀ {α : Type} [Inhabited α] (as : List α) (x : α), look as y = x →
            (Builds.put (Builds.put as d default) y x).length = (Builds.put as d default).length →
            Builds.put (Builds.put as d default) y x = Builds.put as d default := by
          intro α _ as x hx hl
          have hy : (Builds.put as d default).length > y := by
            rw [length_put (Builds.put as d default)] at hl; omega
          have := put_look (Builds.put as d default) y hy
          rw [look_put_ne _ _ hyd, hx] at this
          exact this
        have hylt : s.vars.length > y := by
          rcases Nat.lt_or_ge y s.vars.length with h | h
          · exact h
          · rw [look_out _ _ h] at hw; cases hw
        have hylt' : v.vars.length > y := r.size ▸ hylt
        rw [hput s.vars _ hw (by simp only [length_put]; omega),
          hput v.vars _ rfl (by simp only [length_put]; omega)] at g₂
        refine ⟨rs, by simpa using hp, g₂.perm (by simp), fun z hz js hs' => ?_,
          fun _ js hj hs' => hs js hj hs', hk.sub fun p hm => by simp [hm]⟩
        have hzd : z ≠ d := fun h => hz (by simp [h])
        have hzy : z ≠ y := fun h => hz (by simp [h])
        have hsize' : (Builds.put (Builds.put s.vars d default) y default).length =
            (Builds.put (Builds.put v.vars d default) y default).length := by
          simp only [length_put, r.size]
        rcases mem_frame hsize' z with hm | ⟨h₁, _⟩
        · rw [look_put_ne _ _ hzy, look_put_ne _ _ hzy, look_put_ne _ _ hzd,
            look_put_ne _ _ hzd] at hm
          exact (hk (look s.vars z, look v.vars z) (by simp [hm])).2 js hs'
        · rw [look_put_ne _ _ hzy, look_put_ne _ _ hzd] at h₁
          rw [h₁] at hs'
          exact hs'.num.elim
  -- The buffer's own cell, which nothing refers to.
  obtain ⟨ca, hca, hca1⟩ := ha
  have hr0 := (gd.sole hca hca1).1
  have hca' : (dupAll s.heap c.items).cell? a = some ca :=
    (dupAll_cell_ne (Heap.not_mem_of_refs hr0 hc)).trans hca
  obtain ⟨g₂, hk₂, hs₂⟩ := g₁.fill hca' hca1 hlen hp
  have hfill : Builds.refill s.heap a ((Word.ref b).items s.heap) =
      release ((dupAll s.heap c.items).write a (some { ca with items := c.items })) ca.items := by
    rw [hitems]; simp only [Builds.refill, hca']
  obtain ⟨h₁, h₂⟩ := others (s := { s with heap := dupAll s.heap c.items }) (q := []) r.size hk₂
  have hdlt : s.vars.length > d := by
    rcases Nat.lt_or_ge d s.vars.length with h | h
    · exact h
    · rw [look_out _ _ h] at hd; cases hd
  have g₃ := Good.giveVar (q := []) r.size d g₂
  rw [show Builds.put s.vars d (.ref a) = s.vars from by rw [← hd]; exact put_look _ _ hdlt] at g₃
  simp only [hfill]
  refine ⟨⟨?_, g₃, r.world⟩, ⟨fun _ _ => rfl, fun z hz => look_put_ne _ _ (by simpa using hz),
    fun z hz js hs => h₁ z (fun h => hz (by simp at h; simp [h])) js (hs₁ z hz js hs),
    hex₁.trans h₂⟩, fun js hs hj hyd => h₁ y (by simpa using hyd) js (hy₁ hyd js (by omega) hs),
    hs₂⟩
  have hdlt' : v.vars.length > d := r.size ▸ hdlt
  change s.vars.length = (Builds.put v.vars d _).length
  rw [length_put, r.size]
  omega

end Builds

end Stilt
