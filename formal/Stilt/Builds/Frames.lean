import Stilt.Builds.Counted

/-!
# States that agree

A state over the heap agrees with a state over values when each variable's word stands for its
value and the counts are right. `Only` says what a step may touch: which variables it sets, and
which lose a list that they reached alone.
-/

namespace Stilt

namespace Builds

/-- The state over the heap holds what the state over values does, with the words `q` in hand and
those of `ex` in the frames of the callers. -/
structure Rel (q : List Pair) (s : HState) (v : VState) (ex : List Pair) : Prop where
  size : s.vars.length = v.vars.length
  good : Good s.heap (q ++ (frame s.vars v.vars ++ ex))
  world : s.world = v.world

theorem Rel.reads {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex) (y : Var) :
    Reads s.heap (look s.vars y) (look v.vars y) := by
  rcases mem_frame r.size y with hm | ⟨h₁, h₂⟩
  · exact r.good.reads (look s.vars y, look v.vars y) (by simp [hm])
  · rw [h₁, h₂]; exact .num 0

theorem Rel.num_eq {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex) (y : Var) :
    Counted.num s y = ByValue.num v y := (r.reads y).toNum_eq

theorem Rel.eval_eq {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex) (a : Atom) :
    a.eval (Counted.num s) = a.eval (ByValue.num v) := by
  cases a with
  | num n => rfl
  | var x => exact r.num_eq x

theorem Rel.nums_eq {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex)
    (as : List Atom) : Counted.nums s as = ByValue.nums v as :=
  List.map_congr_left fun a _ => r.eval_eq a

/-- A step sets only the variables `ds`, and only those of `ss` may lose a list that they reached
alone. -/
structure Only (ds ss : List Var) (ex : List Pair) (s : HState) (v : VState) (s' : HState)
    (v' : VState) : Prop where
  word : ∀ y, y ∉ ds → look s'.vars y = look s.vars y
  value : ∀ y, y ∉ ds → look v'.vars y = look v.vars y
  sole : ∀ y, y ∉ ss → ∀ is, Sole s.heap (look s.vars y) is → Sole s'.heap (look s.vars y) is
  keeps : Keeps s.heap s'.heap ex

theorem Only.refl (ex : List Pair) (s : HState) (v : VState) : Only [] [] ex s v s v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => id, .refl _ _⟩

theorem Only.trans {ds ds' ss ss' : List Var} {ex : List Pair} {s s₁ s₂ : HState}
    {v v₁ v₂ : VState} (o₁ : Only ds ss ex s v s₁ v₁) (o₂ : Only ds' ss' ex s₁ v₁ s₂ v₂) :
    Only (ds ++ ds') (ds ++ ss ++ ss') ex s v s₂ v₂ where
  word y hy := by
    simp only [List.mem_append, not_or] at hy
    rw [o₂.word y hy.2, o₁.word y hy.1]
  value y hy := by
    simp only [List.mem_append, not_or] at hy
    rw [o₂.value y hy.2, o₁.value y hy.1]
  sole y hy is hs := by
    simp only [List.mem_append, not_or] at hy
    have := o₂.sole y hy.2 is
    rw [o₁.word y hy.1.1] at this
    exact this (o₁.sole y hy.1.2 is hs)
  keeps := o₁.keeps.trans o₂.keeps

theorem Only.weaken {ds ds' ss ss' : List Var} {ex : List Pair} {s s' : HState}
    {v v' : VState} (o : Only ds ss ex s v s' v') (hd : ∀ y ∈ ds, y ∈ ds')
    (hs : ∀ y ∈ ss, y ∈ ss') : Only ds' ss' ex s v s' v' :=
  ⟨fun y hy => o.word y fun h => hy (hd y h), fun y hy => o.value y fun h => hy (hd y h),
    fun y hy => o.sole y fun h => hy (hs y h), o.keeps⟩

theorem Only.nums {ds ss : List Var} {ex : List Pair} {s s' : HState} {v v' : VState}
    (o : Only ds ss ex s v s' v') (as : List Atom) (h : ∀ y ∈ pathVars as, y ∉ ds) :
    Counted.nums s' as = Counted.nums s as ∧ ByValue.nums v' as = ByValue.nums v as := by
  have key : ∀ a ∈ as, ∀ y, a = .var y → y ∉ ds := fun a ha y he =>
    h y (List.mem_filterMap.2 ⟨a, ha, by rw [he]⟩)
  constructor <;> refine List.map_congr_left fun a ha => ?_ <;> cases a with
  | num n => rfl
  | var y => ?_
  · simp only [Atom.eval, Counted.num]; rw [o.word y (key _ ha y rfl)]
  · simp only [Atom.eval, ByValue.num]; rw [o.value y (key _ ha y rfl)]

/-- What a heap step keeps for the other pairs of a frame it keeps for its other variables. -/
theorem others {q ex : List Pair} {s : HState} {v : VState} {h' : Heap} {x : Var}
    (h : s.vars.length = v.vars.length)
    (k : Keeps s.heap h' (q ++ (frame (put s.vars x default) (put v.vars x default) ++ ex))) :
    (∀ y, y ∉ [x] → ∀ is, Sole s.heap (look s.vars y) is → Sole h' (look s.vars y) is) ∧
      Keeps s.heap h' ex := by
  refine ⟨fun y hy is hs => ?_, k.sub fun p hm => by simp [hm]⟩
  have hy : y ≠ x := by simpa using hy
  have hlen : (put s.vars x default).length = (put v.vars x default).length := by
    rw [length_put, length_put, h]
  rcases mem_frame hlen y with hm | ⟨h₁, _⟩
  · rw [look_put_ne _ _ hy, look_put_ne _ _ hy] at hm
    exact (k (look s.vars y, look v.vars y) (by simp [hm])).2 is hs
  · rw [look_put_ne _ _ hy] at h₁
    rw [h₁] at hs
    exact hs.num.elim

theorem size_put {s : HState} {v : VState} (h : s.vars.length = v.vars.length) (x : Var)
    (w : Word) (u : Val) : (put s.vars x w).length = (put v.vars x u).length := by
  rw [length_put, length_put, h]

/-- A variable's word, in hand. -/
theorem Rel.take {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex) (x : Var) :
    Rel ((look s.vars x, look v.vars x) :: q) (Counted.moved s x) (ByValue.set v x default) ex ∧
      Only [x] [] ex s v (Counted.moved s x) (ByValue.set v x default) where
  left := ⟨size_put r.size x _ _, r.good.takeVar r.size x, r.world⟩
  right := ⟨fun _ hy => look_put_ne _ _ (by simpa using hy),
    fun _ hy => look_put_ne _ _ (by simpa using hy), fun _ _ _ => id, .refl _ _⟩

/-- A word in hand, given to a variable, which releases what it held. -/
theorem Rel.put {q ex : List Pair} {s : HState} {v : VState} {w : Word} {u : Val}
    (r : Rel ((w, u) :: q) s v ex) (x : Var) :
    Rel q (Counted.set s x w) (ByValue.set v x u) ex ∧
      Only [x] [x] ex s v (Counted.set s x w) (ByValue.set v x u) ∧
      ∀ is, Sole s.heap w is → Sole (Counted.set s x w).heap w is := by
  obtain ⟨g, hk⟩ := Good.release (rs := [(look s.vars x, look v.vars x)])
    (r.good.takeVar r.size x)
  obtain ⟨hs, hex⟩ := others (q := (w, u) :: q) r.size hk
  exact ⟨⟨size_put r.size x _ _, g.giveVar r.size x, r.world⟩,
    ⟨fun _ hy => look_put_ne _ _ (by simpa using hy),
      fun _ hy => look_put_ne _ _ (by simpa using hy), hs, hex⟩, (hk (w, u) (by simp)).2⟩

/-- One reference more to a list that a variable leads to, in hand. -/
theorem Rel.share {q ex : List Pair} {s : HState} {v : VState} {w : Word} {u : Val}
    (r : Rel q s v ex) (x : Var) (hr : Reads s.heap w u)
    (hc : ∀ a b, look s.vars x = .ref b → w = .ref a → ∀ ps : List Pair, Clear s.heap ps b →
      (∀ p ∈ ps, p ∈ (look s.vars x, look v.vars x) ::
        (q ++ (frame (Builds.put s.vars x default) (Builds.put v.vars x default) ++ ex))) →
      Clear s.heap ps a)
    (hn : ∀ n a, look s.vars x = .num n → w ≠ .ref a) :
    Rel ((w, u) :: q) (Counted.share s w) v ex ∧ Only [] [x] ex s v (Counted.share s w) v := by
  have g := r.good.takeVar r.size x
  obtain ⟨g', hk⟩ := r.good.dup (ps := q ++
    (frame (Builds.put s.vars x default) (Builds.put v.vars x default) ++ ex)) hr fun a ha => by
      cases hw : look s.vars x with
      | num n => exact absurd ha (hn n a hw)
      | ref b =>
        have hroot := (hw ▸ g : Good s.heap ((Word.ref b, look v.vars x) :: _)).clear_root
        exact hc a b hw ha _ hroot fun p hm => List.mem_cons_of_mem _ hm
  obtain ⟨hs, hex⟩ := others r.size hk
  exact ⟨⟨r.size, g', r.world⟩, ⟨fun _ _ => rfl, fun _ _ => rfl, hs, hex⟩⟩

/-- The variables that an operand moves out of. -/
def Opd.taken : Opd → List Var
  | .take x => [x]
  | _ => []

/-- The variables whose words an operand hands on. -/
def Opd.touched : Opd → List Var
  | .num _ => []
  | .copy x | .take x => [x]

theorem Opd.taken_touched (a : Opd) : ∀ y ∈ a.taken, y ∈ a.touched := by
  cases a <;> simp [Opd.taken, Opd.touched]

/-- An operand's word stands for its value. -/
theorem Rel.operand {q ex : List Pair} {s : HState} {v : VState} (r : Rel q s v ex) (a : Opd) :
    Rel (((Counted.operand s a).1, (ByValue.operand v a).1) :: q) (Counted.operand s a).2
        (ByValue.operand v a).2 ex ∧
      Only a.taken a.touched ex s v (Counted.operand s a).2 (ByValue.operand v a).2 := by
  cases a with
  | num n => exact ⟨⟨r.size, r.good.addNum n, r.world⟩, .refl ex s v⟩
  | copy x =>
    exact r.share x (r.reads x) (fun a b hb ha ps hc _ => by
      cases hb.symm.trans ha; exact hc) fun n a hn ha => by cases hn.symm.trans ha
  | take x =>
    obtain ⟨h₁, h₂⟩ := r.take x
    exact ⟨h₁, h₂.weaken (fun _ => id) (by simp)⟩

/-- A write at a path of a variable agrees with the write to its value. -/
theorem Rel.change {q ex : List Pair} {s : HState} {v : VState} {keep : Prop}
    {leafV : Val → Except Stop Val} {leaf : Leaf} {chk : Check} (r : Rel q s v ex) (x : Var)
    (is : List Int64) (skip : Nat) (hl : LeafOk q keep leafV leaf)
    (hskip : ∀ skip h w v ps, Good h ((w, v) :: ps) → Skips h w skip [] →
      leaf skip h w = leaf 0 h w)
    (hs : Skips s.heap (look s.vars x) skip is) :
    match ByValue.change v x is chk leafV with
    | .ok v' => ∃ s', Counted.change s x is chk skip leaf = .ok s' ∧ Rel [] s' v' ex ∧
        Only [x] [x] ex s v s' v' ∧
        (∀ m, m < is.length → Sole s'.heap (look s'.vars x) (is.take m)) ∧
        (keep → Sole s'.heap (look s'.vars x) is) ∧
        ∀ js, keep ∨ js.length < is.length → Sole s.heap (look s.vars x) js →
          Sole s'.heap (look s'.vars x) js
    | .error e => Counted.change s x is chk skip leaf = .error e := by
  have g := r.good.takeVar r.size x
  have := modify_agrees hl is s.heap (look s.vars x) (look v.vars x) (chk := chk) _ g
  rw [← modify_skip hskip is skip _ _ _ _ g hs] at this
  simp only [ByValue.change, Counted.change]
  cases hv : Val.modify chk leafV is (look v.vars x) with
  | error e => rw [hv] at this; simp only [this]
  | ok u =>
    rw [hv] at this
    obtain ⟨h', w', hm, g', hk, hpre, hall, hkept⟩ := this
    have hk' := others (q := []) r.size hk
    simp only [hm]
    refine ⟨_, rfl, ⟨size_put r.size x _ _, Good.giveVar (q := []) r.size x g', r.world⟩,
      ⟨fun _ hy => look_put_ne _ _ (by simpa using hy),
        fun _ hy => look_put_ne _ _ (by simpa using hy), hk'.1, hk'.2⟩, ?_, ?_, ?_⟩ <;>
      simp only [look_put_same] <;> assumption

end Builds

end Stilt
