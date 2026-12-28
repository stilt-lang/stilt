import Stilt.Builds.Statements

/-!
# Calls agree

A callee's frame takes the words that the call hands it, and gives back those of its `inout`
parameters when it returns. The callee changes nothing that the caller's other variables hold or
reach alone.
-/

namespace Stilt

namespace Builds

/-- The variables that a call sets, or moves out of. -/
def callDefs (refs : List Var) (args : List Opd) : List Var := args.flatMap Opd.taken ++ refs

/-- Whether a call leaves a fact true. -/
def callKeeps (refs : List Var) (args : List Opd) (f : Fact) : Bool :=
  (pathVars f.path).all (· ∉ callDefs refs args) && f.x ∉ callDefs refs args &&
    (f.claim = .list || f.x ∉ args.flatMap Opd.touched)

theorem Rel.perm {q q' ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex)
    (hp : q.Perm q') : Rel q' s v ex := ⟨r.size, r.good.perm (hp.append_right _), r.world⟩

theorem operands_length (s : HState) (v : VState) (as : List Opd) :
    (Counted.operands s as).1.length = as.length ∧
      (ByValue.operands v as).1.length = as.length := by
  induction as generalizing s v with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    have := ih (Counted.operand s a).2 (ByValue.operand v a).2
    simp only [Counted.operands, ByValue.operands, List.length_cons, this.1, this.2, and_self]

/-- The words of operands stand for their values. -/
theorem Rel.operands {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex)
    (as : List Opd) :
    Rel (frame (Counted.operands s as).1 (ByValue.operands v as).1 ++ q) (Counted.operands s as).2
        (ByValue.operands v as).2 ex ∧
      Only (as.flatMap Opd.taken) (as.flatMap Opd.touched) ex s v (Counted.operands s as).2
        (ByValue.operands v as).2 := by
  induction as generalizing s v q with
  | nil => exact ⟨r, .refl ex s v⟩
  | cons a as ih =>
    obtain ⟨r₁, o₁⟩ := r.operand a
    obtain ⟨r₂, o₂⟩ := ih r₁
    refine ⟨r₂.perm List.perm_middle, (o₁.trans o₂).weaken (fun y hy => by simpa using hy)
      fun y hy => ?_⟩
    simp only [List.mem_append, List.flatMap_cons] at hy ⊢
    rcases hy with (hy | hy) | hy
    · exact .inl (a.taken_touched y hy)
    · exact .inl hy
    · exact .inr hy

/-- Words in hand, given to variables. -/
theorem Rel.putAll {q ex : List Pair} {s : HState} {v : VState} (xs : List Var) (ws : List Word)
    (vs : List Val) (r : Rel (frame ws vs ++ q) s v ex) (hlen : ws.length = vs.length)
    (hx : ws.length ≤ xs.length) :
    Rel q (Counted.putAll s xs ws) (ByValue.putAll v xs vs) ex ∧
      Only xs xs ex s v (Counted.putAll s xs ws) (ByValue.putAll v xs vs) := by
  induction xs generalizing s v ws vs with
  | nil =>
    match ws, vs, hlen, hx with
    | [], [], _, _ => exact ⟨r, .refl ex s v⟩
  | cons x xs ih =>
    match ws, vs, hlen, hx with
    | [], [], _, _ => exact ⟨r, (Only.refl ex s v).weaken (by simp) (by simp)⟩
    | w :: ws, u :: vs, hlen, hx =>
      obtain ⟨r₁, o₁, _⟩ := r.put x
      obtain ⟨r₂, o₂⟩ := ih ws vs r₁ (by simpa using hlen) (by simpa using hx)
      exact ⟨r₂, (o₁.trans o₂).weaken (by simp) (by simp)⟩

theorem isList_agrees {h : Heap} {w : Word} {v : Val} (hr : Reads h w v) :
    Counted.isList w = v.isList := by cases hr <;> rfl

theorem flatMap_take (g : Opd → List Var) (hg : ∀ x, g (.take x) = [x]) (xs : List Var) :
    (xs.map Opd.take).flatMap g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.flatMap_cons, hg, ih]; rfl

/-- The start of a call agrees: both are a fault, or the callee's frame agrees, with the caller's
among those that wait. -/
theorem enter_agrees {ex : List Pair} {s : HState} {v : VState} (r : Rel [] s v ex) (g : Fn)
    (refs : List Var) (args : List Opd) :
    match ByValue.enter g refs args v with
    | .ok (vc, ve) => ∃ sc se, Counted.enter g refs args s = .ok (sc, se) ∧
        sc.vars.length = vc.vars.length ∧ Rel [] se ve (frame sc.vars vc.vars ++ ex) ∧
        Only (callDefs refs args) (args.flatMap Opd.touched ++ refs) ex s v sc vc ∧
        se.heap = sc.heap ∧ ∀ x ∈ g.lists, (Fact.mk .list x []).Holds se ve
    | .error e => Counted.enter g refs args s = .error e := by
  obtain ⟨r₁, o₁⟩ := r.operands args
  obtain ⟨r₂, o₂⟩ := r₁.operands (refs.map .take)
  have l₁ := operands_length s v args
  have l₂ := operands_length (Counted.operands s args).2 (ByValue.operands v args).2
    (refs.map .take)
  rw [flatMap_take _ (fun _ => rfl) refs, flatMap_take _ (fun _ => rfl) refs] at o₂
  have o := o₁.trans o₂
  generalize hq : Counted.operands (Counted.operands s args).2 (refs.map .take) = q at *
  generalize hu : ByValue.operands (ByValue.operands v args).2 (refs.map .take) = u at *
  generalize hr : Counted.operands s args = p at *
  generalize ht : ByValue.operands v args = t at *
  have hlen : q.1.length = u.1.length := by rw [l₂.1, l₂.2]
  have hlen' : p.1.length = t.1.length := by rw [l₁.1, l₁.2]
  have re : Rel [] { q.2 with vars := q.1 ++ p.1 } ⟨u.1 ++ t.1, u.2.world⟩
      (frame q.2.vars u.2.vars ++ ex) := by
    refine ⟨by simp [hlen, hlen'], ?_, r₂.world⟩
    have := r₂.good
    simp only [List.append_nil, List.append_assoc, List.nil_append, frame] at this ⊢
    rw [List.zip_append hlen, List.append_assoc]
    exact this
  have hall : g.lists.all (fun x => Counted.isList (look (q.1 ++ p.1) x)) =
      ByValue.areLists (u.1 ++ t.1) g.lists := by
    unfold ByValue.areLists
    congr 1
    funext x
    exact isList_agrees (re.reads x)
  have hw : u.2.world = v.world := by
    have h₁ : ∀ (as : List Opd) (v : VState), (ByValue.operands v as).2.world = v.world := by
      intro as
      induction as with
      | nil => exact fun _ => rfl
      | cons a as ih => intro v; simp only [ByValue.operands]; rw [ih]; cases a <;> rfl
    rw [← hu, h₁, ← ht, h₁]
  simp only [ByValue.enter, Counted.enter, hr, ht, hq, hu, hall]
  by_cases hl : ByValue.areLists (u.1 ++ t.1) g.lists = true
  · rw [ite_eq_left hl, ite_eq_left hl]
    refine ⟨_, _, rfl, r₂.size, hw ▸ re, o.weaken (by simp [callDefs]) fun y hy => ?_, rfl,
      fun x hx => ?_⟩
    · simp only [List.mem_append] at hy ⊢
      rcases hy with (hy | hy) | hy
      · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
        exact .inl (List.mem_flatMap.2 ⟨a, ha, a.taken_touched y hy⟩)
      · exact .inl hy
      · exact .inr hy
    · have := List.all_eq_true.1 hl x hx
      simp only [Fact.Holds, ByValue.nums, List.map_nil, Val.look]
      cases hv : look (u.1 ++ t.1) x with
      | num n => rw [hv] at this; cases this
      | list vs => exact ⟨vs, rfl⟩
  · rw [ite_eq_right hl, ite_eq_right hl]

/-- The end of a call agrees, and only the `inout` places of the caller change. -/
theorem leave_agrees {ex : List Pair} {sc se : HState} {vc ve : VState} (g : Fn) (refs : List Var)
    (hsize : sc.vars.length = vc.vars.length) (r : Rel [] se ve (frame sc.vars vc.vars ++ ex))
    (hk : Keeps sc.heap se.heap (frame sc.vars vc.vars ++ ex)) :
    ∃ s' v', Counted.leave g refs sc se = .ok s' ∧ ByValue.leave g refs vc ve = .ok v' ∧
      Rel [] s' v' ex ∧ Only refs refs ex sc vc s' v' := by
  have hsplit : (frame se.vars ve.vars).Perm
      (frame (se.vars.drop refs.length) (ve.vars.drop refs.length) ++
        frame (se.vars.take refs.length) (ve.vars.take refs.length)) := by
    refine (List.Perm.of_eq ?_).trans List.perm_append_comm
    rw [← List.zip_append (by simp [r.size]), List.take_append_drop, List.take_append_drop]
  have g₁ := r.good.perm (qs := frame (se.vars.drop refs.length) (ve.vars.drop refs.length) ++
    (frame (se.vars.take refs.length) (ve.vars.take refs.length) ++
      (frame sc.vars vc.vars ++ ex))) (by
    have := hsplit.append_right (frame sc.vars vc.vars ++ ex)
    rw [List.append_assoc] at this
    exact this)
  obtain ⟨g₂, hk₂⟩ := g₁.release
  rw [zip_fst (by simp [r.size])] at g₂ hk₂
  have hk₃ := hk.trans (hk₂.sub fun p hm => List.mem_append_right _ hm)
  have hfirsts : frame (firsts se.vars refs.length) (firsts ve.vars refs.length) =
      frame (se.vars.take refs.length) (ve.vars.take refs.length) ++
        List.replicate (refs.length - se.vars.length) zero := by
    rw [firsts_eq, firsts_eq, frame, List.zip_append (by simp [r.size]), r.size,
      List.zip_replicate']
    rfl
  have r₃ : Rel (frame (firsts se.vars refs.length) (firsts ve.vars refs.length) ++ [])
      ⟨sc.vars, release se.heap (se.vars.drop refs.length), se.world⟩
      { vc with world := ve.world } ex := by
    refine ⟨hsize, ?_, r.world⟩
    rw [List.append_nil, hfirsts]
    refine (g₂.addZeros (refs.length - se.vars.length)).perm ?_
    rw [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  obtain ⟨r₄, o₄⟩ := r₃.putAll refs _ _ (by simp [firsts_length]) (by simp [firsts_length])
  have o₃ : Only [] [] ex sc vc
      ⟨sc.vars, release se.heap (se.vars.drop refs.length), se.world⟩
      { vc with world := ve.world } := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun y _ is h => ?_, hk₃.sub fun p hm => by simp [hm]⟩
    rcases mem_frame hsize y with hm | ⟨h₁, _⟩
    · exact (hk₃ (look sc.vars y, look vc.vars y) (by simp [hm])).2 is h
    · rw [h₁] at h; exact h.num.elim
  exact ⟨_, _, rfl, rfl, r₄, (o₃.trans o₄).weaken (by simp) (by simp)⟩

end Builds

end Stilt
