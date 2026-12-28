import Stilt.Builds.Flat
import Stilt.Builds.Mono

/-!
# Two loops in step

The first loop, the **producer**, appends to a list; the second, the **consumer**, runs its body on
each element. Fused, the producer runs that body where it would have appended. `iter_joined` says
what this keeps: as long as the consumer goes on, both loops hold what they held; and once the
consumer stops, by a jump, a panic or a fault, so does the fused loop, where the consumer did.
-/

namespace Stilt

namespace Builds

/-- The element that a statement appends to the list `l`, if it does. -/
def Stmt.pushed (l : Var) : Stmt → Option Opd
  | .push x [] a _ _ => if x = l then some a else none
  | _ => none

/-- Code whose appends to `l` are `turn` instead, on what they append. -/
def Code.fused (l : Var) (turn : Opd → Code) : Code → Code
  | .stmt st => match st.pushed l with
    | some a => turn a
    | none => .stmt st
  | .seq a b => .seq (a.fused l turn) (b.fused l turn)
  | .ite c a b => .ite c (a.fused l turn) (b.fused l turn)
  | .block k c => .block k (c.fused l turn)
  | c => c

/-- What the producer reads, the words that it appends among them, but for the list `l`. -/
def Code.reads (l : Var) : Code → List Var
  | .stmt st => match st.pushed l with
    | some a => a.touched
    | none => st.uses
  | .seq a b => a.reads l ++ b.reads l
  | .ite c a b => pathVars [c] ++ (a.reads l ++ b.reads l)
  | .block _ c | .loop c => c.reads l
  | _ => []

/-- What the producer sets, but for the list `l`. -/
def Code.sets (l : Var) : Code → List Var
  | .stmt st => match st.pushed l with
    | some a => a.taken
    | none => st.defs
  | .seq a b | .ite _ a b => a.sets l ++ b.sets l
  | .block _ c | .loop c => c.sets l
  | _ => []

/-- The consumer: `turn`, its body, on each element, which it finds in `y`. -/
def turns (y : Var) (turn : Code) : List Val → VState → Out VState
  | [], s => ⟨.next, s⟩
  | v :: vs, s => (flat turn (ByValue.set s y v)).andThen (turns y turn vs)

theorem Out.andThen_assoc {σ : Type} (o : Out σ) (f g : σ → Out σ) :
    (o.andThen f).andThen g = o.andThen fun s => (f s).andThen g := by
  by_cases h : o.how = .next
  · rw [andThen_next h, andThen_next h]
  · rw [andThen_stop h, andThen_stop h, andThen_stop h]

theorem leaving_state {σ : Type} (o : Out σ) (k : Label) : (o.leaving k).state = o.state := by
  unfold Out.leaving
  split
  · split <;> rfl
  · rfl

theorem leaving_how {σ τ : Type} {o : Out σ} {o' : Out τ} (k : Label) (h : o.how = o'.how) :
    (o.leaving k).how = (o'.leaving k).how := by
  unfold Out.leaving
  rw [h]
  split
  · split
    · rfl
    · exact h
  · exact h

theorem turns_append (y : Var) (turn : Code) (vs ws : List Val) (s : VState) :
    turns y turn (vs ++ ws) s = (turns y turn vs s).andThen (turns y turn ws) := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.cons_append, turns, Out.andThen_assoc]
    congr 1
    funext s
    exact ih s

/-- Whether a stop is one that code can make, which `fails` when it can panic and `trusts` when it
goes without a check. -/
def Stop.Of (fails trusts : Bool) : Stop → Prop
  | .panic .. => fails = true
  | .fault => trusts = true

theorem Check.stop_of (k : Kind) (chk : Check) : (chk.stop k).Of chk.fails (!chk.fails) := by
  cases chk <;> rfl

theorem Stop.Of.of_and {b f t : Bool} {e : Stop} (hb : b = true) (h : e.Of f t) :
    e.Of (b && f) (b && t) := by subst hb; simpa using h

theorem look_stop {chk : Check} {is : List Int64} {v : Val} {e : Stop}
    (h : Val.look chk is v = .error e) : is ≠ [] ∧ e = chk.stop .index := by
  induction is generalizing v with
  | nil => cases h
  | cons i is ih =>
    simp only [Val.look] at h
    split at h
    · exact ⟨by simp, (ih h).2⟩
    · cases h; exact ⟨by simp, rfl⟩

theorem modify_stop {chk : Check} {leaf : Val → Except Stop Val} (hl : ∀ v e, leaf v ≠ .error e)
    {is : List Int64} {v : Val} {e : Stop} (h : Val.modify chk leaf is v = .error e) :
    is ≠ [] ∧ e = chk.stop .index := by
  induction is generalizing v with
  | nil => exact absurd h (hl _ _)
  | cons i is ih =>
    simp only [Val.modify] at h
    split at h
    · split at h
      · cases h
      · rename_i h'
        cases h
        exact ⟨by simp, (ih h').2⟩
    · cases h; exact ⟨by simp, rfl⟩

theorem same_stop {is : List Int64} {v : Val} {e : Stop}
    (h : Val.modify .proved Val.same is v = .error e) : e = .fault := by
  induction is generalizing v with
  | nil => cases v <;> cases h; rfl
  | cons i is ih =>
    simp only [Val.modify] at h
    split at h
    · split at h
      · cases h
      · rename_i h'
        cases h
        exact ih h'
    · cases h; rfl

/-- What an error of a statement is: a panic when it can panic, a fault when it trusts a proof. -/
theorem step_stop {st : Stmt} (he : st.effect = false) {v : VState} {e : Stop}
    (h : ByValue.step st v = .error e) : e.Of st.fails st.trusts := by
  have hpath : ∀ (path : List Atom) (chk : Check),
      ByValue.nums v path ≠ [] ∧ e = chk.stop .index →
      e.Of (decide (path ≠ []) && chk.fails) (decide (path ≠ []) && !chk.fails) := by
    rintro path chk ⟨hp, rfl⟩
    exact (chk.stop_of .index).of_and (decide_eq_true fun h => hp (by rw [h]; rfl))
  cases st with
  | set d a => cases h
  | new d => cases h
  | prim d p args chk =>
    simp only [ByValue.step] at h
    split at h
    · cases h
    · rename_i k hk
      cases h
      refine (chk.stop_of k).of_and ?_
      cases ht : p.total with
      | false => rfl
      | true => obtain ⟨n, hn⟩ := p.sound ht (ByValue.nums v args); rw [hn] at hk; cases hk
  | len d x path chk | read d x path chk | get d x path chk =>
    simp only [ByValue.step] at h
    split at h
    · cases h
    · rename_i h'
      cases h
      exact hpath path chk (look_stop h')
  | store x path a chk skip | push x path a chk skip =>
    simp only [ByValue.step, ByValue.change] at h
    split at h
    · cases h
    · rename_i h'
      cases h
      exact hpath path chk (modify_stop (fun v e h => by cases h) h')
  | unique x path =>
    simp only [ByValue.step, ByValue.change] at h
    split at h
    · cases h
    · rename_i h'
      cases h
      rw [same_stop h']
      rfl
  | input d => cases he
  | print a => cases he
  | extent d x => cases he
  | refill d x path chk => cases he
  | panic loc => cases h; rfl

/-- Whether an end is one that code can come to, which leaves blocks of `js`, `fails` when it can
panic and `trusts` when it goes without a check. -/
def End.Of (js : List Label) (fails trusts : Bool) : End → Prop
  | .next => True
  | .leave j => j ∈ js
  | .panic .. => fails = true
  | .fault => trusts = true
  | .more => False

theorem End.Of.mono {js js' : List Label} {f f' t t' : Bool} {e : End} (h : e.Of js f t)
    (hj : ∀ j ∈ js, j ∈ js') (hf : f = true → f' = true) (ht : t = true → t' = true) :
    e.Of js' f' t' := by
  cases e with
  | next => trivial
  | leave j => exact hj j h
  | panic => exact hf h
  | fault => exact ht h
  | more => exact h

/-- How flat code can end. -/
theorem flat_how {c : Code} (hc : c.Flat) (v : VState) :
    (flat c v).how.Of c.jumps c.fails c.trusts := by
  induction c generalizing v with
  | skip => trivial
  | br k => exact List.mem_singleton.2 rfl
  | loop | call => exact hc.elim
  | stmt st =>
    change (settle v (ByValue.step st v)).how.Of _ _ _
    cases h : ByValue.step st v with
    | ok u => trivial
    | error e =>
      have := step_stop hc h
      cases e <;> exact this
  | seq a b iha ihb =>
    rw [flat_seq]
    by_cases hn : (flat a v).how = .next
    · rw [Out.andThen_next hn]
      exact (ihb hc.2 _).mono (by simp +contextual [Code.jumps]) (by simp +contextual [Code.fails])
        (by simp +contextual [Code.trusts])
    · rw [Out.andThen_stop hn]
      exact (iha hc.1 v).mono (by simp +contextual [Code.jumps]) (by simp +contextual [Code.fails])
        (by simp +contextual [Code.trusts])
  | ite c a b iha ihb =>
    simp only [flat, Machine.exec]
    split
    · exact (iha hc.1 v).mono (by simp +contextual [Code.jumps]) (by simp +contextual [Code.fails])
        (by simp +contextual [Code.trusts])
    · exact (ihb hc.2 v).mono (by simp +contextual [Code.jumps]) (by simp +contextual [Code.fails])
        (by simp +contextual [Code.trusts])
  | block k c ih =>
    have h₁ := ih hc v
    rw [flat_block]
    unfold Out.leaving
    split
    · rename_i j hj
      split
      · trivial
      · rw [hj] at h₁ ⊢
        exact List.mem_filter.2 ⟨h₁, by simpa using ‹¬ j = k›⟩
    · rename_i hj
      revert hj
      generalize (flat c v).how = e at h₁
      intro hj
      cases e with
      | leave j => exact absurd rfl (hj j)
      | _ => exact h₁

/-- Where the consumer ends: past every element, or where a turn stopped. -/
theorem turns_how {y : Var} {turn : Code} (hc : turn.Flat) (vs : List Val) (s : VState) :
    (turns y turn vs s).how.Of turn.jumps turn.fails turn.trusts := by
  induction vs generalizing s with
  | nil => trivial
  | cons v vs ih =>
    simp only [turns]
    by_cases hn : (flat turn (ByValue.set s y v)).how = .next
    · rw [Out.andThen_next hn]; exact ih _
    · rw [Out.andThen_stop hn]; exact flat_how hc _

/-- What an append to `l` does. -/
theorem step_pushed {st : Stmt} {l : Var} {a : Opd} (h : st.pushed l = some a) (v : VState) :
    ByValue.step st v = .ok (ByValue.set (ByValue.operand v a).2 l
      (.list ((look (ByValue.operand v a).2.vars l).items ++ [(ByValue.operand v a).1]))) := by
  unfold Stmt.pushed at h
  split at h
  · split at h
    · rename_i hx
      cases h
      subst hx
      rfl
    · cases h
  · cases h

/-! ## The two loops together -/

/-- The variables that the consumer may set, `D₁`, and that the producer may set, `D₂`, both with
the list `l`: each loop reads what the other doesn't set (builds.fusion). -/
structure Apart (l y : Var) (turn : Code) (D₁ D₂ : List Var) (A : Code) : Prop where
  flat : A.Flat
  reads : ∀ x ∈ A.reads l, x ∉ D₁
  sets : ∀ x ∈ A.sets l, x ∈ D₂ ∧ x ∉ D₁
  labels : ∀ k ∈ A.blocks, k ∉ turn.jumps
  list : l ∈ D₁ ∧ l ∈ D₂
  turnFlat : turn.Flat
  turnReads : ∀ x ∈ turn.uses, x ∉ D₂
  turnSets : ∀ x ∈ y :: turn.defs, x ∈ D₁

/-- The producer alone, `P`, the fused loop, `F`, and the consumer on what `P` appended, `Q`. -/
def Joined (D₁ D₂ : List Var) (P F Q : Out VState) : Prop :=
  (Q.how = .next → F.how = P.how ∧ Same D₁ P.state F.state ∧ Same D₂ F.state Q.state) ∧
    (Q.how ≠ .next → F.how = Q.how ∧ Same D₂ F.state Q.state)

/-- What a producer's code `gp` must do beside its fused form `gf`. -/
def Steady (l y : Var) (turn : Code) (D₁ D₂ : List Var) (gp gf : VState → Out VState) : Prop :=
  ∀ p vs, look p.vars l = .list vs →
    (∃ es, look (gp p).state.vars l = .list (vs ++ es)) ∧
    ∀ f q, Same D₁ p f → Same D₂ f q → ∃ es, look (gp p).state.vars l = .list (vs ++ es) ∧
      Joined D₁ D₂ (gp p) (gf f) (turns y turn es q)

variable {l y : Var} {turn : Code} {D₁ D₂ : List Var}

theorem Steady.andThen {gp gf hp hf : VState → Out VState} (hg : Steady l y turn D₁ D₂ gp gf)
    (hh : Steady l y turn D₁ D₂ hp hf) :
    Steady l y turn D₁ D₂ (fun s => (gp s).andThen hp) (fun s => (gf s).andThen hf) := by
  intro p vs hl
  dsimp only
  obtain ⟨⟨es₀, he₀⟩, hj⟩ := hg p vs hl
  refine ⟨?_, fun f q h₁ h₂ => ?_⟩
  · by_cases hn : (gp p).how = .next
    · obtain ⟨es, he⟩ := (hh _ _ he₀).1
      exact ⟨es₀ ++ es, by rw [Out.andThen_next hn, he, List.append_assoc]⟩
    · exact ⟨es₀, by rw [Out.andThen_stop hn, he₀]⟩
  · obtain ⟨es, he, hgo, hstop⟩ := hj f q h₁ h₂
    by_cases hq : (turns y turn es q).how = .next
    · obtain ⟨hF, hs₁, hs₂⟩ := hgo hq
      by_cases hn : (gp p).how = .next
      · obtain ⟨es', he', hj'⟩ := (hh _ _ he).2 _ _ hs₁ hs₂
        refine ⟨es ++ es', by rw [Out.andThen_next hn, he', List.append_assoc], ?_⟩
        rw [turns_append, Out.andThen_next hq, Out.andThen_next hn,
          Out.andThen_next (hF.trans hn)]
        exact hj'
      · refine ⟨es, by rw [Out.andThen_stop hn, he], ?_⟩
        rw [Out.andThen_stop hn, Out.andThen_stop (by rw [hF]; exact hn)]
        exact ⟨hgo, hstop⟩
    · obtain ⟨hF, hs⟩ := hstop hq
      have hFn : (gf f).how ≠ .next := by rw [hF]; exact hq
      by_cases hn : (gp p).how = .next
      · obtain ⟨es', he'⟩ := (hh _ _ he).1
        refine ⟨es ++ es', by rw [Out.andThen_next hn, he', List.append_assoc], ?_⟩
        rw [turns_append, Out.andThen_stop hq, Out.andThen_stop hFn]
        exact ⟨fun h => absurd h hq, fun _ => ⟨hF, hs⟩⟩
      · refine ⟨es, by rw [Out.andThen_stop hn, he], ?_⟩
        rw [Out.andThen_stop hFn]
        exact ⟨fun h => absurd h hq, fun _ => ⟨hF, hs⟩⟩

theorem Steady.iter {gp gf : VState → Out VState} (hg : Steady l y turn D₁ D₂ gp gf) (n : Nat) :
    Steady l y turn D₁ D₂ (Builds.iter gp n) (Builds.iter gf n) := by
  induction n with
  | zero =>
    exact fun p vs hl => ⟨⟨[], by simpa [Builds.iter] using hl⟩, fun f q h₁ h₂ =>
      ⟨[], by simpa [Builds.iter] using hl, fun _ => ⟨rfl, h₁, h₂⟩, fun h => absurd rfl h⟩⟩
  | succ n ih => exact hg.andThen ih

theorem Steady.leaving {gp gf : VState → Out VState} (hg : Steady l y turn D₁ D₂ gp gf)
    (ht : turn.Flat) {k : Label} (hk : k ∉ turn.jumps) :
    Steady l y turn D₁ D₂ (fun s => (gp s).leaving k) (fun s => (gf s).leaving k) := by
  unfold Steady
  dsimp only
  have hst : ∀ o : Out VState, (o.leaving k).state = o.state := fun o => leaving_state o k
  have hhow : ∀ o o' : Out VState, o.how = o'.how → (o.leaving k).how = (o'.leaving k).how :=
    fun o o' h => leaving_how k h
  intro p vs hl
  obtain ⟨hem, hj⟩ := hg p vs hl
  refine ⟨by simpa only [hst] using hem, fun f q h₁ h₂ => ?_⟩
  obtain ⟨es, he, hgo, hstop⟩ := hj f q h₁ h₂
  refine ⟨es, by rw [hst]; exact he, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨hF, hs⟩ := hgo hq
    exact ⟨hhow _ _ hF, by simpa only [hst] using hs⟩
  · obtain ⟨hF, hs⟩ := hstop hq
    refine ⟨?_, by simpa only [hst] using hs⟩
    have := turns_how (y := y) ht es q
    unfold Out.leaving
    split
    · rename_i j hj'
      rw [← hF, hj'] at this
      have hne : j ≠ k := fun h => hk (by rw [← h]; exact this)
      rw [ite_eq_right hne]
      exact hF
    · exact hF

/-- **The producer's code and its fused form go in step.** -/
theorem steady {A : Code} (h : Apart l y turn D₁ D₂ A) {R : Opd → Code}
    (hR : ∀ a, R a = (.stmt (.set y a) ;; turn)) :
    Steady l y turn D₁ D₂ (flat A) (flat (A.fused l R)) := by
  obtain ⟨hf, hr, hs, hk, hl, ht, htr, hts⟩ := h
  induction A with
  | loop | call => exact hf.elim
  | skip | br =>
    exact fun p vs hv => ⟨⟨[], by simpa [flat, Machine.exec] using hv⟩, fun f q h₁ h₂ =>
      ⟨[], by simpa [flat, Machine.exec] using hv, fun _ => ⟨rfl, h₁, h₂⟩, fun h => absurd rfl h⟩⟩
  | seq a b iha ihb =>
    simp only [Code.reads, Code.sets, Code.blocks, List.mem_append] at hr hs hk
    exact (iha hf.1 (fun x hx => hr x (.inl hx)) (fun x hx => hs x (.inl hx))
      fun k h => hk k (.inl h)).andThen (ihb hf.2 (fun x hx => hr x (.inr hx))
      (fun x hx => hs x (.inr hx)) fun k h => hk k (.inr h))
  | block k c ih =>
    simp only [Code.reads, Code.sets, Code.blocks, List.mem_cons] at hr hs hk
    exact (ih hf hr hs fun k h => hk k (.inr h)).leaving ht (hk k (.inl rfl))
  | ite c a b iha ihb =>
    simp only [Code.reads, Code.sets, Code.blocks, List.mem_append] at hr hs hk
    have ha := iha hf.1 (fun x hx => hr x (.inr (.inl hx))) (fun x hx => hs x (.inl hx))
      fun k h => hk k (.inl h)
    have hb := ihb hf.2 (fun x hx => hr x (.inr (.inr hx))) (fun x hx => hs x (.inr hx))
      fun k h => hk k (.inr h)
    intro p vs hv
    simp only [Code.fused]
    refine ⟨?_, fun f q h₁ h₂ => ?_⟩
    · simp only [flat, Machine.exec]
      split
      · exact (ha p vs hv).1
      · exact (hb p vs hv).1
    · have htest : ByValue.machine.test c p = ByValue.machine.test c f := by
        change (c.eval (ByValue.num p) != 0) = (c.eval (ByValue.num f) != 0)
        rw [h₁.eval fun x hx => hr x (.inl hx)]
      simp only [flat, Machine.exec, htest]
      cases ByValue.machine.test c f with
      | true => exact (ha p vs hv).2 f q h₁ h₂
      | false => exact (hb p vs hv).2 f q h₁ h₂
  | stmt st =>
    intro p vs hv
    simp only [Code.reads, Code.sets, Code.fused] at hr hs ⊢
    cases hp : st.pushed l with
    | none =>
      simp only [hp] at hr hs ⊢
      have hkeep : look (flat (.stmt st) p).state.vars l = .list vs := by
        rw [← (flat_defs (c := .stmt st) hf p).2 l fun h => (hs l h).2 hl.1]; exact hv
      refine ⟨⟨[], by rw [List.append_nil]; exact hkeep⟩, fun f q h₁ h₂ =>
        ⟨[], by rw [List.append_nil]; exact hkeep, fun _ => ?_, fun h => absurd rfl h⟩⟩
      obtain ⟨hh, hsame⟩ := flat_same (c := .stmt st) hf hr h₁
      exact ⟨hh.symm, hsame, ((flat_defs (c := .stmt st) hf f).symm.mono
        fun x hx => (hs x hx).1).trans h₂⟩
    | some a =>
      simp only [hp] at hr hs ⊢
      have hstep : flat (.stmt st) p = settle p (ByValue.step st p) := rfl
      have hdef : ∀ v : VState, Same a.taken v (ByValue.operand v a).2 := fun v => by
        cases a with
        | num | copy => exact .refl _ v
        | take x => exact (Same.refl _ v).set_right (by simp [Opd.taken]) _
      have hlist : look (ByValue.operand p a).2.vars l = .list vs := by
        rw [← (hdef p).2 l fun h => (hs l h).2 hl.1]; exact hv
      rw [hstep, step_pushed hp, hlist]
      have hem : look (settle p (.ok (ByValue.set (ByValue.operand p a).2 l
          (.list ((Val.list vs).items ++ [(ByValue.operand p a).1]))))).state.vars l =
          .list (vs ++ [(ByValue.operand p a).1]) := by
        simp only [settle, ByValue.set, look_put_same, Val.items]
      refine ⟨⟨_, hem⟩, fun f q h₁ h₂ => ⟨_, hem, ?_⟩⟩
      obtain ⟨hv₁, hop⟩ := h₁.operand hr
      have hF : flat (R a) f =
          flat turn (ByValue.set (ByValue.operand f a).2 y (ByValue.operand f a).1) := by
        rw [hR]; rfl
      have hQ : turns y turn [(ByValue.operand p a).1] q =
          (flat turn (ByValue.set q y (ByValue.operand p a).1)).andThen fun s => ⟨.next, s⟩ := rfl
      have hQ' : (turns y turn [(ByValue.operand p a).1] q) =
          flat turn (ByValue.set q y (ByValue.operand p a).1) := by
        rw [hQ]
        by_cases hn : (flat turn (ByValue.set q y (ByValue.operand p a).1)).how = .next
        · rw [Out.andThen_next hn, ← hn]
        · rw [Out.andThen_stop hn]
      rw [hF, hQ', hv₁]
      have h₂' : Same D₂ (ByValue.set (ByValue.operand f a).2 y (ByValue.operand f a).1)
          (ByValue.set q y (ByValue.operand f a).1) :=
        (((hdef f).symm.mono fun x hx => (hs x hx).1).trans h₂).set _ _
      obtain ⟨hh, hsame⟩ := flat_same ht htr h₂'
      have h₁' : Same D₁ (ByValue.set (ByValue.operand p a).2 l
          (.list ((Val.list vs).items ++ [(ByValue.operand f a).1])))
          (flat turn (ByValue.set (ByValue.operand f a).2 y (ByValue.operand f a).1)).state :=
        ((hop.set_left hl.1 _).set_right (hts y (by simp)) _).trans
          ((flat_defs ht _).mono fun x hx => hts x (List.mem_cons_of_mem _ hx))
      exact ⟨fun hn => ⟨hh.trans hn, h₁', hsame⟩, fun _ => ⟨hh, hsame⟩⟩

end Builds

end Stilt
