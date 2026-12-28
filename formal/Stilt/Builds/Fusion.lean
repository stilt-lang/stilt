import Stilt.Builds.Counting

/-!
# Fusion

Two loops, one after the other, of which the first appends to a new list and the second reads it,
run as one (builds.fusion). `Loops.Legal` is the paragraph's conditions, as `stilt-mir` tests them,
and `fusion_sound` proves that where they hold the one loop ends where the two did, with the same
panic or the same values, and ends only if they did. No operation that goes without its check meets
operands that the check would have rejected, unless one did before (`fusion_never_faults`).
-/

namespace Stilt

namespace Builds

/-- Two loops that a build may run as one: the producer's turn `make`, which appends to `l`, the
code between the two, `setup`, and the consumer's body, `body`, on the element `y`. A `break` in the
producer leaves to `kp`, a `continue` in the consumer to `kn` and a `break` to `kc`. The consumer
counts `i` up to `n`, the length of the list. -/
structure Loops where
  l : Var
  y : Var
  i : Var
  n : Var
  t : Var
  kp : Label
  kn : Label
  kc : Label
  make : Code
  setup : Code
  body : Code

namespace Loops

/-- The consumer's turn on the element in `y`. -/
def turn (p : Loops) : Code := .block p.kn p.body

/-- The first loop. -/
def producer (p : Loops) : Code := .block p.kp (.loop p.make)

/-- The second. -/
def consumer (p : Loops) : Code := each p.l p.y p.i p.n p.t p.kc p.turn

/-- The two loops, one after the other. -/
def before (p : Loops) : Code := .stmt (.new p.l) ;; p.producer ;; p.setup ;; p.consumer

/-- The two as one, which makes no list. -/
def after (p : Loops) : Code :=
  p.setup ;; .block p.kc (.block p.kp (.loop
    (p.make.fused p.l fun a => .stmt (.set p.y a) ;; p.turn)))

/-- What the producer sets, but for the list. -/
abbrev makes (p : Loops) : List Var := p.make.sets p.l

/-- What the consumer sets. -/
abbrev takes (p : Loops) : List Var := p.y :: p.body.defs

/-- Whether the consumer can stop before the end of the list. -/
def Early (p : Loops) : Prop := p.turn.jumps ≠ []

instance (p : Loops) : Decidable p.Early := inferInstanceAs (Decidable (_ ≠ _))

/-- The variables that serve the list alone, or that may differ after the loops: what the producer
computed too, when the consumer can stop early. -/
def Lost (p : Loops) (x : Var) : Prop := x ∈ [p.l, p.i, p.n, p.t] ∨ p.Early ∧ x ∈ p.makes

/-- When two loops may run as one (builds.fusion). -/
structure Legal (p : Loops) : Prop where
  /-- Neither loop's code performs an effect, calls a function or holds an inner loop. -/
  plain : p.make.Flat ∧ p.setup.Flat ∧ p.body.Flat
  /-- The producer has one exit, and the code between has none but its end. -/
  exits : (∀ k ∈ p.make.jumps, k = p.kp) ∧ p.setup.jumps = []
  /-- Blocks have names of their own. -/
  labels : p.kp ∉ p.turn.jumps ∧ ∀ k ∈ p.make.blocks, k ∉ p.turn.jumps
  /-- Only the producer's appends and the consumer's reads touch the list, its index and length. -/
  own : Private p.l p.y p.i p.n p.t p.turn
  list : p.l ∉ p.make.reads p.l ∧ p.l ∉ p.makes ∧ p.l ∉ p.setup.uses ∧ p.l ∉ p.setup.defs
  /-- Neither loop reads what the other writes, nor writes it. -/
  apart : (∀ x ∈ p.make.reads p.l, x ∉ p.takes) ∧ (∀ x ∈ p.makes, x ∉ p.turn.uses) ∧
    ∀ x ∈ p.makes, x ∉ p.takes
  /-- The code between reads nothing that the producer writes, and writes nothing that it reads or
  writes. -/
  between : (∀ x ∈ p.makes, x ∉ p.setup.uses) ∧ (∀ x ∈ p.make.reads p.l, x ∉ p.setup.defs) ∧
    ∀ x ∈ p.makes, x ∉ p.setup.defs
  /-- The code between can't panic. -/
  setup : p.setup.fails = false
  /-- At most one of the two can panic, and the producer can't when the consumer can stop early. -/
  once : p.make.fails = true → p.body.fails = false ∧ ¬ p.Early
  /-- The producer ends when the consumer can panic or stop early. -/
  ends : p.body.fails = true ∨ p.Early → Halts (flat p.make)
  /-- It ends, and can't panic, when code after it goes without a check. -/
  trusts : p.body.trusts = true ∨ p.setup.trusts = true →
    Halts (flat p.make) ∧ p.make.fails = false

end Loops

/-- What flat code sets is the list or what `Code.sets` gives. -/
theorem defs_sets (l : Var) (A : Code) : ∀ x ∈ A.defs, x ∈ l :: A.sets l := by
  induction A with
  | stmt st =>
    intro x hx
    simp only [Code.defs, Code.sets] at hx ⊢
    cases hp : st.pushed l with
    | none => exact List.mem_cons_of_mem _ hx
    | some a =>
      unfold Stmt.pushed at hp
      split at hp
      · split at hp
        · rename_i hl
          cases hp
          subst hl
          simp only [Stmt.defs, List.mem_append, List.mem_singleton] at hx
          simp only [List.mem_cons]
          exact hx.symm
        · cases hp
      · cases hp
  | seq a b iha ihb | ite _ a b iha ihb =>
    intro x hx
    simp only [Code.defs, Code.sets, List.mem_append, List.mem_cons] at hx iha ihb ⊢
    rcases hx with hx | hx
    · exact (iha x hx).imp id .inl
    · exact (ihb x hx).imp id .inr
  | block _ c ih | loop c ih => exact ih
  | skip | br | call => intro x hx; cases hx

/-- A loop of flat code changes only what the code sets. -/
theorem iter_defs {A : Code} (hf : A.Flat) (n : Nat) (s : VState) :
    Same A.defs s (iter (flat A) n s).state := by
  induction n generalizing s with
  | zero => exact .refl _ s
  | succ n ih =>
    simp only [iter]
    by_cases h : (flat A s).how = .next
    · rw [Out.andThen_next h]; exact (flat_defs hf s).trans (ih _)
    · rw [Out.andThen_stop h]; exact flat_defs hf s

/-- How a loop of flat code can end, unless its turns are out. -/
theorem iter_how {A : Code} (hf : A.Flat) (n : Nat) (s : VState)
    (h : (iter (flat A) n s).how ≠ .more) :
    (iter (flat A) n s).how ≠ .next ∧ (iter (flat A) n s).how.Of A.jumps A.fails A.trusts := by
  induction n generalizing s with
  | zero => exact absurd rfl h
  | succ n ih =>
    simp only [iter] at h ⊢
    by_cases hn : (flat A s).how = .next
    · rw [Out.andThen_next hn] at h ⊢; exact ih _ h
    · rw [Out.andThen_stop hn]; exact ⟨hn, flat_how hf s⟩

theorem turns_defs {y : Var} {turn : Code} (hf : turn.Flat) (vs : List Val) (s : VState) :
    Same (y :: turn.defs) s (turns y turn vs s).state := by
  induction vs generalizing s with
  | nil => exact .refl _ s
  | cons v vs ih =>
    have h₁ : Same (y :: turn.defs) s (flat turn (ByValue.set s y v)).state :=
      ((Same.refl _ s).set_right (by simp) v).trans ((flat_defs hf _).mono (by simp +contextual))
    simp only [turns]
    by_cases h : (flat turn (ByValue.set s y v)).how = .next
    · rw [Out.andThen_next h]; exact h₁.trans (ih _)
    · rw [Out.andThen_stop h]; exact h₁

namespace Loops

variable {p : Loops}

/-- A run of the two loops with `n` turns for each. -/
def runBefore (p : Loops) (n : Nat) (s : VState) : Out VState :=
  ((iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp).andThen fun s =>
    (flat p.setup s).andThen fun s =>
      if (look s.vars p.l).items.length < 2 ^ 63 then
        (iter (flat (counted p.i p.n p.t p.kc
          (.stmt (.get p.y p.l [.var p.i] .proved) ;; p.turn))) n
          (ByValue.set (ByValue.set s p.n (.num (.ofNat (look s.vars p.l).items.length))) p.i
            (.num 0))).leaving p.kc
      else ⟨.fault, s⟩

/-- A run of the one loop with `n` turns. -/
def runAfter (p : Loops) (n : Nat) (s : VState) : Out VState :=
  (flat p.setup s).andThen fun s =>
    ((iter (flat (p.make.fused p.l fun a => .stmt (.set p.y a) ;; p.turn)) n s).leaving
      p.kp).leaving p.kc

/-- What both runs show alike: how they end, and what they hold there but for what is lost. -/
def Alike (p : Loops) (O F : Out VState) : Prop :=
  F.how = O.how ∧ F.state.world = O.state.world ∧
    ((O.how = .next ∨ ∃ k, O.how = .leave k) →
      ∀ x, ¬ p.Lost x → look F.state.vars x = look O.state.vars x)

theorem Legal.turnFlat (h : p.Legal) : p.turn.Flat := h.plain.2.2

/-- The code between the loops runs to its end before them too, unless it met a fault after the
first. -/
theorem Legal.setup_next (h : p.Legal) {s u : VState} (hs : Same (p.l :: p.makes) s u)
    (hf : p.setup.trusts = true → (flat p.setup u).how ≠ .fault) :
    (flat p.setup s).how = .next := by
  obtain ⟨hh, _⟩ := flat_same h.plain.2.1 (D := p.l :: p.makes) (fun x hx hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.list.2.2.1 hx
    · exact h.between.1 x hm hx) hs
  have hw := flat_how h.plain.2.1 s
  cases hc : (flat p.setup s).how with
  | next => rfl
  | leave j => rw [hc, h.exits.2] at hw; cases hw
  | panic => rw [hc] at hw; exact absurd (h.setup.symm.trans hw) (by simp)
  | more => rw [hc] at hw; exact hw.elim
  | fault =>
    rw [hc] at hw hh
    exact absurd hh.symm (hf hw)

/-- The producer and the fused loop go in step, from the states that each starts in. -/
theorem Legal.joined (h : p.Legal) (n : Nat) (s q : VState)
    (hq : Same (p.l :: p.makes) (flat p.setup s).state q) : ∃ es,
      look ((iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp).state.vars p.l =
        .list es ∧
      Joined (p.l :: p.y :: (p.turn.defs ++ p.setup.defs)) (p.l :: p.makes)
        ((iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp)
        ((iter (flat (p.make.fused p.l fun a => .stmt (.set p.y a) ;; p.turn)) n
          (flat p.setup s).state).leaving p.kp)
        (turns p.y p.turn es q) := by
  have hap : Apart p.l p.y p.turn (p.l :: p.y :: (p.turn.defs ++ p.setup.defs))
      (p.l :: p.makes) p.make := by
    have hdef : ∀ x, x ∈ p.l :: p.y :: (p.turn.defs ++ p.setup.defs) →
        x = p.l ∨ x ∈ p.takes ∨ x ∈ p.setup.defs := fun x hx => by
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl (.inl hx))
      · exact .inr (.inl (.inr hx))
      · exact .inr (.inr hx)
    refine ⟨h.plain.1, fun x hx hm => ?_, fun x hx => ⟨List.mem_cons_of_mem _ hx, fun hm => ?_⟩,
      h.labels.2, by simp, h.turnFlat, fun x hx hm => ?_, by simp +contextual⟩
    · rcases hdef x hm with rfl | hm | hm
      · exact h.list.1 hx
      · exact h.apart.1 x hx hm
      · exact h.between.2.1 x hx hm
    · rcases hdef x hm with rfl | hm | hm
      · exact h.list.2.1 hx
      · exact h.apart.2.2 x hx hm
      · exact h.between.2.2 x hx hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact h.own.reads _ (by simp) hx
      · exact h.apart.2.1 x hm hx
  have hst := ((steady hap (R := fun a => .stmt (.set p.y a) ;; p.turn)
    fun a => rfl).iter n).leaving
    h.turnFlat h.labels.1
  obtain ⟨es, he, hj⟩ := (hst (ByValue.set s p.l (.list [])) []
    (by simp only [ByValue.set, look_put_same])).2 _ q
    (((Same.refl _ s).set_left (by simp) _).trans
      ((flat_defs h.plain.2.1 s).mono (by simp +contextual))) hq
  exact ⟨es, he, hj⟩

/-- The state after the producer differs from the one before it by what the producer sets. -/
theorem Legal.made (h : p.Legal) (n : Nat) (s : VState) : Same (p.l :: p.makes) s
    ((iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp).state := by
  rw [leaving_state]
  exact ((Same.refl _ s).set_right (by simp) _).trans
    ((iter_defs h.plain.1 n _).mono (defs_sets p.l p.make))

/-- The consumer's loop, from where the code between leaves off. -/
theorem Legal.consumes (h : p.Legal) (n : Nat) {q : VState} {es : List Val}
    (hl : look q.vars p.l = .list es) (hfit : es.length < 2 ^ 63) :
    let O := iter (flat (counted p.i p.n p.t p.kc
      (.stmt (.get p.y p.l [.var p.i] .proved) ;; p.turn))) n
      (ByValue.set (ByValue.set q p.n (.num (.ofNat (look q.vars p.l).items.length))) p.i (.num 0))
    Ran p.kc [p.i, p.n, p.t] O (turns p.y p.turn es q) ∧ (es.length < n → O.how ≠ .more) := by
  have hd := h.own.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, hli, hln, _⟩, _, ⟨hin, _⟩, _⟩ := hd
  refine each_loop h.turnFlat h.own hfit es [] _ q n rfl ?_ ?_ ?_ ?_
  · simp only [ByValue.set, look_put_ne _ _ hli, look_put_ne _ _ hln]; exact hl
  · simp only [ByValue.num, ByValue.set, look_put_same]; rfl
  · simp only [ByValue.num, ByValue.set, look_put_ne _ _ (Ne.symm hin), look_put_same, hl]; rfl
  · exact ((Same.refl _ q).set_left (by simp) _).set_left (by simp) _

/-- When the producer can panic, or may never end, the consumer goes past every element. -/
theorem Legal.quiet (h : p.Legal) (hq : p.body.fails = false) (hq' : ¬ p.Early)
    (ht : p.body.trusts = false) (es : List Val) (q : VState) :
    (turns p.y p.turn es q).how = .next := by
  have := turns_how (y := p.y) h.turnFlat es q
  rw [show p.turn.jumps = [] from Classical.not_not.1 hq',
    show p.turn.fails = false from hq, show p.turn.trusts = false from ht] at this
  cases hh : (turns p.y p.turn es q).how with
  | next => rfl
  | leave j => rw [hh] at this; cases this
  | panic => rw [hh] at this; cases this
  | fault => rw [hh] at this; cases this
  | more => rw [hh] at this; exact this.elim

/-- The producer's run ended elsewhere than at its exit: it panicked, unless it met a fault. -/
theorem Legal.panicked (h : p.Legal) {n : Nat} {s : VState}
    (hm : ((iter (flat p.make) n s).leaving p.kp).how ≠ .more)
    (hn : ((iter (flat p.make) n s).leaving p.kp).how ≠ .next)
    (hf : ((iter (flat p.make) n s).leaving p.kp).how ≠ .fault) :
    (∃ loc kind, ((iter (flat p.make) n s).leaving p.kp).how = .panic loc kind) ∧
      p.make.fails = true := by
  obtain ⟨h₁, h₂⟩ := iter_how h.plain.1 n s fun h => hm (leaving_more.2 h)
  revert hm hn hf
  unfold Out.leaving
  generalize hI : iter (flat p.make) n s = I at h₁ h₂
  obtain ⟨how, st⟩ := I
  intro hm hn hf
  cases how with
  | next => exact absurd rfl h₁
  | leave j =>
    have : j = p.kp := h.exits.1 j h₂
    simp [this] at hn
  | panic loc kind => exact ⟨⟨loc, kind, rfl⟩, h₂⟩
  | fault => exact absurd rfl hf
  | more => exact absurd rfl hm

/-- **Where the two loops end, the one ends alike**, unless a proof on which code relied was
wrong. -/
theorem Legal.alike (h : p.Legal) (n : Nat) (s : VState)
    (hm : (p.runBefore n s).how ≠ .more) (hf : (p.runBefore n s).how ≠ .fault) :
    p.Alike (p.runBefore n s) (p.runAfter n s) := by
  have hP := h.made n s
  unfold runBefore at hm hf ⊢
  generalize hPd : (iter (flat p.make) n (ByValue.set s p.l (.list []))).leaving p.kp = P at *
  by_cases hn : P.how = .next
  · rw [Out.andThen_next hn] at hm hf ⊢
    have hS : (flat p.setup s).how = .next := h.setup_next hP fun _ he => hf (by
      rw [Out.andThen_stop (by rw [he]; simp)]; exact he)
    obtain ⟨hh, hq⟩ := flat_same h.plain.2.1 (D := p.l :: p.makes) (fun x hx hm => by
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h.list.2.2.1 hx
      · exact h.between.1 x hm hx) hP
    have hdef := flat_defs h.plain.2.1 P.state
    rw [Out.andThen_next (hh.symm.trans hS)] at hm hf ⊢
    obtain ⟨es, he, hj⟩ := h.joined n s _ hq
    rw [hPd] at he hj
    generalize (flat p.setup P.state).state = q at *
    have hl : look q.vars p.l = .list es := by rw [← hdef.2 _ h.list.2.2.2]; exact he
    have hlen : es.length < 2 ^ 63 := by
      by_cases hlen : es.length < 2 ^ 63
      · exact hlen
      · rw [hl, Val.items, ite_eq_right hlen] at hf; exact absurd rfl hf
    have hc := (h.consumes n hl hlen).1
    have hif : (look q.vars p.l).items.length < 2 ^ 63 := by rw [hl]; exact hlen
    rw [ite_eq_left hif] at hm hf ⊢
    generalize iter (flat (counted p.i p.n p.t p.kc _)) n _ = O at *
    obtain ⟨hgo, hstop, hsame⟩ := hc fun h => hm (leaving_more.2 h)
    unfold runAfter
    rw [Out.andThen_next hS]
    generalize (iter (flat (p.make.fused p.l fun a => .stmt (.set p.y a) ;; p.turn)) n
      (flat p.setup s).state).leaving p.kp = F at *
    have hlost : ∀ x, ¬ p.Lost x → x ∉ p.l :: p.makes ∨ x ∈ p.makes ∧ ¬ p.Early := fun x hx => by
      simp only [Lost, not_or, not_and] at hx
      by_cases hmk : x ∈ p.makes
      · exact .inr ⟨hmk, fun he => hx.2 he hmk⟩
      · refine .inl fun h => ?_
        rcases List.mem_cons.1 h with rfl | h
        · exact hx.1 (by simp)
        · exact hmk h
    have hpriv : ∀ x, ¬ p.Lost x → x ∉ [p.i, p.n, p.t] := fun x hx h =>
      hx (.inl (List.mem_cons_of_mem _ h))
    by_cases hQ : (turns p.y p.turn es q).how = .next
    · obtain ⟨hF, hs₁, hs₂⟩ := hj.1 hQ
      refine ⟨?_, ?_, fun _ x hx => ?_⟩
      · unfold Out.leaving
        rw [hF, hn, hgo hQ]
        simp [hF, hn]
      · rw [leaving_state, leaving_state, hs₂.1, hsame.1]
      · rw [leaving_state, leaving_state, hsame.2 x (hpriv x hx)]
        rcases hlost x hx with hx' | ⟨hmk, _⟩
        · exact hs₂.2 x hx'
        · have h₁ : x ∉ p.l :: p.y :: (p.turn.defs ++ p.setup.defs) := by
            simp only [List.mem_cons, List.mem_append, not_or]
            have := h.apart.2.2 x hmk
            simp only [takes, List.mem_cons, not_or] at this
            exact ⟨fun he => h.list.2.1 (he ▸ hmk), this.1, this.2, h.between.2.2 x hmk⟩
          rw [← hs₁.2 x h₁, hdef.2 x (h.between.2.2 x hmk)]
          exact (turns_defs h.turnFlat es q).2 x (h.apart.2.2 x hmk)
    · obtain ⟨hF, hs₂⟩ := hj.2 hQ
      have hOQ := hstop hQ
      refine ⟨leaving_how _ (hF.trans hOQ.symm), ?_, fun ho x hx => ?_⟩
      · rw [leaving_state, leaving_state, hs₂.1, hsame.1]
      · rw [leaving_state, leaving_state, hsame.2 x (hpriv x hx)]
        refine hs₂.2 x ((hlost x hx).resolve_right fun ⟨_, he⟩ => ?_)
        have hw := turns_how (y := p.y) h.turnFlat es q
        rw [show p.turn.jumps = [] from Classical.not_not.1 he] at hw
        unfold Out.leaving at ho
        rw [hOQ] at ho
        cases hh : (turns p.y p.turn es q).how with
        | next => exact hQ hh
        | leave j => rw [hh] at hw; cases hw
        | panic => rw [hh] at ho; simp [hOQ, hh] at ho
        | fault => rw [hh] at ho; simp [hOQ, hh] at ho
        | more => rw [hh] at ho; simp [hOQ, hh] at ho
  · rw [Out.andThen_stop hn] at hm hf ⊢
    obtain ⟨⟨loc, kind, hpan⟩, hfails⟩ := h.panicked (hPd ▸ hm) (hPd ▸ hn) (hPd ▸ hf)
    rw [hPd] at hpan
    obtain ⟨hb, he⟩ := h.once hfails
    have ht : ∀ b, (b = true → p.body.trusts = true ∨ p.setup.trusts = true) → b = false :=
      fun b hb => by
        cases b with
        | false => rfl
        | true => have := (h.trusts (hb rfl)).2; rw [hfails] at this; cases this
    have hS : (flat p.setup s).how = .next := h.setup_next (.refl _ s) fun h' => by
      rw [ht _ .inr] at h'; cases h'
    obtain ⟨es, _, hj⟩ := h.joined n s _ (.refl _ _)
    rw [hPd] at hj
    obtain ⟨hF, hs₁, _⟩ := hj.1 (h.quiet hb he (ht _ .inl) es _)
    unfold runAfter
    rw [Out.andThen_next hS]
    refine ⟨?_, by rw [leaving_state]; exact hs₁.1.symm, fun ho => ?_⟩
    · unfold Out.leaving at hF ⊢
      rw [hF, hpan]
      simp [hF, hpan]
    · rw [hpan] at ho
      rcases ho with ho | ⟨_, ho⟩ <;> cases ho

/-- **Where the one loop ends, so do the two.** -/
theorem Legal.halts (h : p.Legal) (n : Nat) (s : VState)
    (hF : (p.runAfter n s).how ≠ .more) : ∃ m, (p.runBefore m s).how ≠ .more := by
  -- The producer ends: by the conditions, or since the fused loop ended and never stopped early.
  have hN : ∃ N, (iter (flat p.make) N (ByValue.set s p.l (.list []))).how ≠ .more := by
    by_cases hH : Halts (flat p.make)
    · exact hH _
    have hb : p.body.fails = false ∧ ¬ p.Early := by
      constructor
      · cases hb : p.body.fails with
        | false => rfl
        | true => exact absurd (h.ends (.inl hb)) hH
      · exact fun he => hH (h.ends (.inr he))
    have ht : ∀ b, (b = true → p.body.trusts = true ∨ p.setup.trusts = true) → b = false :=
      fun b hb => by
        cases b with
        | false => rfl
        | true => exact absurd (h.trusts (hb rfl)).1 hH
    have hS : (flat p.setup s).how = .next := h.setup_next (.refl _ s) fun h' => by
      rw [ht _ .inr] at h'; cases h'
    obtain ⟨es, _, hj⟩ := h.joined n s _ (.refl _ _)
    obtain ⟨hF', _⟩ := hj.1 (h.quiet hb.1 hb.2 (ht _ .inl) es _)
    unfold runAfter at hF
    rw [Out.andThen_next hS, Ne, leaving_more, hF', leaving_more] at hF
    exact ⟨n, hF⟩
  obtain ⟨N, hN⟩ := hN
  obtain ⟨es, he, _⟩ := h.joined N s _ (.refl _ _)
  refine ⟨max N (es.length + 1), ?_⟩
  unfold runBefore
  rw [(Longer.refl _).iter (Nat.le_max_left N (es.length + 1)) _ hN]
  generalize hPd : (iter (flat p.make) N (ByValue.set s p.l (.list []))).leaving p.kp = P at *
  by_cases hn : P.how = .next
  · rw [Out.andThen_next hn]
    by_cases hs : (flat p.setup P.state).how = .next
    · rw [Out.andThen_next hs]
      have hl : look (flat p.setup P.state).state.vars p.l = .list es := by
        rw [← (flat_defs h.plain.2.1 P.state).2 _ h.list.2.2.2]; exact he
      by_cases hlen : es.length < 2 ^ 63
      · rw [ite_eq_left (by rw [hl]; exact hlen), Ne, leaving_more]
        exact (h.consumes _ hl hlen).2 (by omega)
      · rw [ite_eq_right (by rw [hl]; exact hlen)]
        simp
    · rw [Out.andThen_stop hs]
      intro hm
      have := flat_how h.plain.2.1 P.state
      rw [hm] at this
      exact this
  · rw [Out.andThen_stop hn, ← hPd, Ne, leaving_more]
    exact hN

end Loops

end Builds

end Stilt
