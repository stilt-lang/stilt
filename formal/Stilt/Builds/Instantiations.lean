import Stilt.Builds.Specialize

/-!
# A release build makes finitely many instantiations

A function may call itself at a type built from its own parameters, as `depth(inner)` passes
`List<T>` for `T`, and then each instantiation needs another, without end
(`Stilt.Builds.InstantiationExamples`). So every function of such a recursive group keeps its
dictionaries. `finite_table`: then a program needs finitely many, although its calls may pass a
function's parameters in any order, or types that hold none. `release_build`: so every program has a
release build, which gives what the debug build gives.
-/

namespace Stilt

namespace Builds

namespace Special

/-! ## What a body calls -/

/-- What a body names that may need an instantiation: a function, or a method of a type. -/
inductive Use where
  | fn (f : Nat) (tys : List Arg)
  | method (m : Nat) (t : Arg)

def Exp.uses : Exp → List Use
  | .arg | .lit _ | .panic | .number _ => []
  | .add a b | .isCon _ _ a b => a.uses ++ b.uses
  | .ite c a b => c.uses ++ a.uses ++ b.uses
  | .call f tys e => .fn f tys :: e.uses
  | .method m t e => .method m t :: e.uses
  | .poly f _ e => f.uses ++ e.uses

/-- The functions that a use may call. A method of a parameter may be that of any type. -/
def Use.Target (p : Prog) (g : Nat) : Use → Prop
  | .fn f _ => g = f
  | .method m (.con c _) => p.impl c m = some g
  | .method m (.param _) => ∃ c, p.impl c m = some g
  | .method _ (.num _) => False

/-- The arguments that a use passes, as they are written: a method takes its type's. -/
def Use.passed : Use → List Arg
  | .fn _ tys => tys
  | .method _ (.con _ args) => args
  | .method _ _ => []

/-- The instantiation that a use calls, in a body whose parameters are `σ`. -/
def Use.at (p : Prog) (σ : List Arg) : Use → Option Inst
  | .fn f tys => some (f, substs σ tys)
  | .method m t => match t.subst σ with
      | .con c args => (p.impl c m).map fun f => (f, args)
      | _ => none

theorem Use.target_of_at {p : Prog} {σ : List Arg} {u : Use} {j : Inst} (h : u.at p σ = some j) :
    u.Target p j.1 := by
  cases u with
  | fn f tys => cases h; rfl
  | method m t =>
    rw [Use.at] at h
    split at h
    · rename_i c args ht
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      cases t with
      | param i => exact ⟨c, hf⟩
      | num n => simp [Arg.subst] at ht
      | con c' args' => rw [Arg.subst] at ht; cases ht; exact hf
    · cases h

theorem Code.calls_of {keep : Nat → Bool} {f : Nat} {tys : List Arg} {e : Code} {j : Inst}
    (h : j ∈ (Code.of keep f tys e).calls) : (keep f = false ∧ j = (f, tys)) ∨ j ∈ e.calls := by
  unfold Code.of at h
  split at h
  · exact .inr h
  · rename_i hk
    rcases List.mem_cons.1 h with h | h
    · exact .inl ⟨by simpa using hk, h⟩
    · exact .inr h

/-- An instantiation calls what the uses of its function's body give, but the functions that keep
their dictionaries. -/
theorem Exp.calls_spec {p : Prog} {keep : Nat → Bool} {σ : List Arg} {e : Exp} {j : Inst}
    (h : j ∈ (e.spec p keep σ).calls) : keep j.1 = false ∧ ∃ u ∈ e.uses, u.at p σ = some j := by
  induction e with
  | arg | lit | panic => cases h
  | number t =>
    rw [Exp.spec] at h
    split at h <;> cases h
  | add a b iha ihb =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨hk, u, hu, he⟩ := iha h; exact ⟨hk, u, List.mem_append_left _ hu, he⟩
    · obtain ⟨hk, u, hu, he⟩ := ihb h; exact ⟨hk, u, List.mem_append_right _ hu, he⟩
  | ite c a b ihc iha ihb =>
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨hk, u, hu, he⟩ := ihc h
        exact ⟨hk, u, List.mem_append_left _ (List.mem_append_left _ hu), he⟩
      · obtain ⟨hk, u, hu, he⟩ := iha h
        exact ⟨hk, u, List.mem_append_left _ (List.mem_append_right _ hu), he⟩
    · obtain ⟨hk, u, hu, he⟩ := ihb h; exact ⟨hk, u, List.mem_append_right _ hu, he⟩
  | isCon t c a b iha ihb =>
    have ha : j ∈ (a.spec p keep σ).calls → keep j.1 = false ∧
        ∃ u ∈ (Exp.isCon t c a b).uses, u.at p σ = some j := fun h => by
      obtain ⟨hk, u, hu, he⟩ := iha h; exact ⟨hk, u, List.mem_append_left _ hu, he⟩
    have hb : j ∈ (b.spec p keep σ).calls → keep j.1 = false ∧
        ∃ u ∈ (Exp.isCon t c a b).uses, u.at p σ = some j := fun h => by
      obtain ⟨hk, u, hu, he⟩ := ihb h; exact ⟨hk, u, List.mem_append_right _ hu, he⟩
    rw [Exp.spec] at h
    split at h
    · split at h
      · exact ha h
      · exact hb h
    · exact hb h
  | poly f tys e ihf ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨hk, u, hu, he⟩ := ihf h; exact ⟨hk, u, List.mem_append_left _ hu, he⟩
    · obtain ⟨hk, u, hu, he⟩ := ih h; exact ⟨hk, u, List.mem_append_right _ hu, he⟩
  | call f tys e ih =>
    rcases Code.calls_of h with ⟨hk, rfl⟩ | h
    · exact ⟨hk, _, List.mem_cons_self, rfl⟩
    · obtain ⟨hk, u, hu, he⟩ := ih h; exact ⟨hk, u, List.mem_cons_of_mem _ hu, he⟩
  | method m t e ih =>
    have he : j ∈ (e.spec p keep σ).calls → keep j.1 = false ∧
        ∃ u ∈ (Exp.method m t e).uses, u.at p σ = some j := fun h => by
      obtain ⟨hk, u, hu, he⟩ := ih h; exact ⟨hk, u, List.mem_cons_of_mem _ hu, he⟩
    have hs : j ∈ (Code.add (e.spec p keep σ) .stuck).calls → keep j.1 = false ∧
        ∃ u ∈ (Exp.method m t e).uses, u.at p σ = some j := fun h => by
      rcases List.mem_append.1 h with h | h
      · exact he h
      · cases h
    rw [Exp.spec] at h
    split at h
    · rename_i c args ht
      split at h
      · rename_i f hf
        rcases Code.calls_of h with ⟨hk, rfl⟩ | h
        · exact ⟨hk, _, List.mem_cons_self, by simp [Use.at, ht, hf]⟩
        · exact he h
      · exact hs h
    · exact hs h

/-! ## Recursive groups -/

/-- `g` is `f`, or a function that `f` calls, or that such a function calls, and so on. -/
inductive Reach (p : Prog) (f : Nat) : Nat → Prop where
  | refl : Reach p f f
  | step {g h : Nat} {u : Use} : Reach p f g → u ∈ (p.body g).uses → u.Target p h → Reach p f h

theorem Reach.trans {p : Prog} {f g h : Nat} (hfg : Reach p f g) (hgh : Reach p g h) :
    Reach p f h := by
  induction hgh with
  | refl => exact hfg
  | step _ hu ht ih => exact .step ih hu ht

/-- A type argument that a call may pass inside its recursive group: one of the caller's
parameters, or an argument that names none. -/
def Arg.Own (a : Arg) : Prop := (∃ i, a = .param i) ∨ a.closed = true

/-- **The functions that keep their dictionaries**: every function of a recursive group in which a
call passes an argument built from the caller's parameters that isn't one of them
(builds.what-stays-generic). Functions are in one group when each calls the other, by way of others
or not.

Missing from builds.what-stays-generic: that the performance report lists every such call. -/
def Keeps (p : Prog) (keep : Nat → Bool) : Prop :=
  ∀ f g h : Nat, Reach p f g → Reach p g f → ∀ u ∈ (p.body g).uses, u.Target p h → Reach p h g →
    (∃ a ∈ u.passed, ¬ a.Own) → keep f = true

/-- The functions of a program: finitely many, which call no other. -/
def Holds (p : Prog) (F : List Nat) : Prop :=
  ∀ f ∈ F, ∀ u ∈ (p.body f).uses, ∀ g, u.Target p g → g ∈ F

open Classical in
/-- How many functions a function calls, by way of others or not. -/
noncomputable def rank (p : Prog) (F : List Nat) (f : Nat) : Nat :=
  F.countP fun g => decide (Reach p f g)

theorem countP_lt {α : Type} {P Q : α → Bool} {l : List α} (h : ∀ a ∈ l, P a = true → Q a = true)
    {b : α} (hb : b ∈ l) (hP : P b = false) (hQ : Q b = true) : l.countP P < l.countP Q := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    have hle := List.countP_mono_left (l := l) fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [hP, hQ]; simp; omega
    · have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) hb
      have ha := h a List.mem_cons_self
      cases hp : P a <;> cases hq : Q a <;> simp_all <;> omega

/-- A call that leaves its group goes to a function that calls fewer. -/
theorem rank_lt {p : Prog} {F : List Nat} {f g : Nat} (hf : f ∈ F) (h : Reach p f g)
    (hn : ¬ Reach p g f) : rank p F g < rank p F f :=
  countP_lt (fun _ _ ha => by simpa using h.trans (by simpa using ha)) hf (by simpa using hn)
    (by simpa using Reach.refl)

/-- The functions of a group call as many. -/
theorem rank_eq {p : Prog} {F : List Nat} {f g : Nat} (h : Reach p f g) (h' : Reach p g f) :
    rank p F g = rank p F f := by
  unfold rank
  congr 1
  funext a
  exact decide_eq_decide.2 ⟨h.trans, h'.trans⟩

/-! ## The arguments of a group -/

mutual

/-- An argument, and all those that it is built of. -/
def Arg.parts : Arg → List Arg
  | .param i => [.param i]
  | .num n => [.num n]
  | .con c args => .con c args :: allParts args

def allParts : List Arg → List Arg
  | [] => []
  | a :: as => a.parts ++ allParts as

end

theorem Arg.self_parts (a : Arg) : a ∈ a.parts := by cases a <;> simp [Arg.parts]

theorem mem_allParts {a : Arg} {as : List Arg} (h : a ∈ as) : a ∈ allParts as := by
  induction as with
  | nil => cases h
  | cons b as ih =>
    rw [allParts]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ a.self_parts
    · exact List.mem_append_right _ (ih h)

mutual

theorem Arg.parts_closed {c : Nat} {args : List Arg} :
    (b : Arg) → .con c args ∈ b.parts → ∀ a ∈ args, a ∈ b.parts
  | .param i, h => by simp [Arg.parts] at h
  | .num n, h => by simp [Arg.parts] at h
  | .con c' bs, h => fun a ha => by
    rw [Arg.parts] at h ⊢
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_cons_of_mem _ (mem_allParts ha)
    · exact List.mem_cons_of_mem _ (allParts_closed bs h a ha)

theorem allParts_closed {c : Nat} {args : List Arg} :
    (bs : List Arg) → .con c args ∈ allParts bs → ∀ a ∈ args, a ∈ allParts bs
  | [], h => by simp [allParts] at h
  | b :: bs, h => fun a ha => by
    rw [allParts] at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (b.parts_closed h a ha)
    · exact List.mem_append_right _ (allParts_closed bs h a ha)

end

mutual

theorem Arg.subst_closed (σ : List Arg) : (a : Arg) → a.closed = true → a.subst σ = a
  | .param i, h => by simp [Arg.closed] at h
  | .num n, _ => by rw [Arg.subst]
  | .con c args, h => by rw [Arg.closed] at h; rw [Arg.subst, substs_closed σ args h]

theorem substs_closed (σ : List Arg) : (as : List Arg) → closedAll as = true → substs σ as = as
  | [], _ => rfl
  | a :: as, h => by
    rw [closedAll, Bool.and_eq_true] at h
    rw [substs, a.subst_closed σ h.1, substs_closed σ as h.2]

end

/-- Every list of at most `k` of the arguments `U`. -/
def lists (U : List Arg) : Nat → List (List Arg)
  | 0 => [[]]
  | k + 1 => [] :: U.flatMap fun a => (lists U k).map (a :: ·)

theorem mem_lists {U : List Arg} {as : List Arg} {k : Nat} (hk : as.length ≤ k)
    (h : ∀ a ∈ as, a ∈ U) : as ∈ lists U k := by
  induction as generalizing k with
  | nil => cases k <;> simp [lists]
  | cons a as ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, h a List.mem_cons_self, ?_⟩)
      exact List.mem_map_of_mem (ih (by simpa using hk) fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem of_mem_lists {U : List Arg} {as : List Arg} {k : Nat} (h : as ∈ lists U k) :
    ∀ a ∈ as, a ∈ U := by
  induction k generalizing as with
  | zero => simp only [lists, List.mem_singleton] at h; subst h; simp
  | succ k ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact ih hbs a ha

theorem le_sum {α : Type} (w : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    w a ≤ (l.map w).sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- How many arguments a constructor takes, in an argument that applies one. -/
def Arg.width : Arg → Nat
  | .con _ args => args.length
  | _ => 0

/-- What the bodies of a program's functions pass. -/
def written (p : Prog) (F : List Nat) : List (List Arg) :=
  F.flatMap fun f => (p.body f).uses.map Use.passed

/-- The arguments that a group may pass, when it starts at the arguments `σ`: those, the ones that
the program writes, and what all of them are built of. -/
def world (p : Prog) (F : List Nat) (σ : List Arg) : List Arg :=
  .absent :: (allParts σ ++ allParts (written p F).flatten)

/-- The most arguments that a call of the group passes. -/
def widest (p : Prog) (F : List Nat) (σ : List Arg) : Nat :=
  σ.length + ((world p F σ).map Arg.width).sum + ((written p F).map List.length).sum

theorem world_closed {p : Prog} {F : List Nat} {σ args : List Arg} {c : Nat}
    (h : .con c args ∈ world p F σ) : ∀ a ∈ args, a ∈ world p F σ := fun a ha => by
  rcases List.mem_cons.1 h with h | h
  · cases h
  · rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (allParts_closed _ h a ha))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (allParts_closed _ h a ha))

/-- A call inside its group passes arguments of the group's world. -/
theorem at_world {p : Prog} {F : List Nat} {σ τ : List Arg} {f : Nat} (hf : f ∈ F)
    (hτ : ∀ a ∈ τ, a ∈ world p F σ) {u : Use} (hu : u ∈ (p.body f).uses)
    (hown : ∀ a ∈ u.passed, a.Own) {j : Inst} (hj : u.at p τ = some j) :
    j.2 ∈ lists (world p F σ) (widest p F σ) := by
  have hget (i : Nat) : (τ.getD i .absent) ∈ world p F σ := by
    rw [List.getD_eq_getElem?_getD]
    cases h : τ[i]? with
    | none => exact List.mem_cons_self
    | some a => exact hτ a (List.mem_of_getElem? h)
  have hw : u.passed ∈ written p F := List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hu⟩
  have hlen : u.passed.length ≤ widest p F σ := by
    have := le_sum List.length hw; unfold widest; omega
  have hsub : substs τ u.passed ∈ lists (world p F σ) (widest p F σ) := by
    refine mem_lists (by rw [substs_eq_map, List.length_map]; exact hlen) fun b hb => ?_
    rw [substs_eq_map] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    rcases hown a ha with ⟨i, rfl⟩ | hc
    · rw [Arg.subst]; exact hget i
    · rw [a.subst_closed τ hc]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (mem_allParts (List.mem_flatten.2 ⟨_, hw, ha⟩)))
  cases u with
  | fn g tys => cases hj; exact hsub
  | method m t =>
    rw [Use.at] at hj
    split at hj
    · rename_i c args ht
      obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.1 hj
      cases t with
      | num n => simp [Arg.subst] at ht
      | con c' args' => rw [Arg.subst] at ht; cases ht; exact hsub
      | param i =>
        rw [Arg.subst] at ht
        have hm := hget i
        rw [ht] at hm
        refine mem_lists ?_ (world_closed hm)
        have := le_sum Arg.width hm
        simp only [Arg.width] at this
        show args.length ≤ widest p F σ
        unfold widest
        omega
    · cases hj

/-! ## Finitely many -/

theorem Reached.append {code : Inst → Code} {S T : List Inst} (hS : Reached code S)
    (hT : Reached code T) : Reached code (S ++ T) := fun i hi j hj =>
  (List.mem_append.1 hi).elim (fun h => List.mem_append_left _ (hS i h j hj))
    fun h => List.mem_append_right _ (hT i h j hj)

theorem finite_of_rank {p : Prog} {F : List Nat} {keep : Nat → Bool} (hF : Holds p F)
    (hk : Keeps p keep) (r : Nat) (i : Inst) (hi : i.1 ∈ F) (hr : rank p F i.1 < r)
    (hn : keep i.1 = false) : ∃ T, i ∈ T ∧ Reached (p.inst keep) T := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    -- The instantiations of the group, at every list of the arguments that it may pass.
    let B : List Inst := (F.filter fun g => decide (rank p F g = rank p F i.1) && !keep g).flatMap
      fun g => (lists (world p F i.2) (widest p F i.2)).map fun as => (g, as)
    have hB {j : Inst} (h : j ∈ B) : j.1 ∈ F ∧ rank p F j.1 = rank p F i.1 ∧ keep j.1 = false ∧
        j.2 ∈ lists (world p F i.2) (widest p F i.2) := by
      obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
      obtain ⟨as, has, rfl⟩ := List.mem_map.1 h
      obtain ⟨hgF, hg⟩ := List.mem_filter.1 hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
      exact ⟨hgF, hg.1, hg.2, has⟩
    have toB {j : Inst} (hF : j.1 ∈ F) (hr : rank p F j.1 = rank p F i.1) (hn : keep j.1 = false)
        (h : j.2 ∈ lists (world p F i.2) (widest p F i.2)) : j ∈ B :=
      List.mem_flatMap.2 ⟨j.1, List.mem_filter.2 ⟨hF, by simp [hr, hn]⟩, List.mem_map_of_mem h⟩
    -- What it calls outside the group, each with all that it needs.
    have hex (j : Inst) : ∃ T, (j.1 ∈ F → rank p F j.1 < r → keep j.1 = false → j ∈ T) ∧
        Reached (p.inst keep) T := by
      by_cases h : j.1 ∈ F ∧ rank p F j.1 < r ∧ keep j.1 = false
      · obtain ⟨T, hj, hT⟩ := ih j h.1 h.2.1 h.2.2
        exact ⟨T, fun _ _ _ => hj, hT⟩
      · exact ⟨[], fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h, fun _ h => by cases h⟩
    let N (j : Inst) : List Inst := (hex j).choose
    let O : List Inst := B.flatMap fun j => (p.inst keep j).calls.flatMap N
    refine ⟨B ++ O, List.mem_append_left _ (toB hi rfl hn (mem_lists ?_ fun a ha => ?_)), ?_⟩
    · unfold widest; omega
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_allParts ha))
    · intro j hj k hc
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨hjF, hjr, hjn, hjs⟩ := hB hj
        obtain ⟨hkn, u, hu, hat⟩ := Exp.calls_spec hc
        have ht := Use.target_of_at hat
        have hkF := hF j.1 hjF u hu k.1 ht
        have hjk : Reach p j.1 k.1 := .step .refl hu ht
        by_cases hkj : Reach p k.1 j.1
        · refine List.mem_append_left _ (toB hkF ((rank_eq hjk hkj).trans hjr) hkn
            (at_world hjF (of_mem_lists hjs) hu (fun a ha => ?_) hat))
          exact Classical.not_not.1 fun hna => by
            rw [hk j.1 j.1 k.1 .refl .refl u hu ht hkj ⟨a, ha, hna⟩] at hjn
            cases hjn
        · have hlt := rank_lt hjF hjk hkj
          exact List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, List.mem_flatMap.2 ⟨k, hc,
            (hex k).choose_spec.1 hkF (by omega) hkn⟩⟩)
      · obtain ⟨b, hb, hj⟩ := List.mem_flatMap.1 hj
        obtain ⟨c, hcb, hj⟩ := List.mem_flatMap.1 hj
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨c, hcb,
          (hex c).choose_spec.2 j hj k hc⟩⟩)

/-- **The instantiations that a program reaches from its roots are finitely many**, when the groups
that could grow without end keep their dictionaries (builds.specialization,
builds.what-stays-generic). -/
theorem finite_table {p : Prog} {F : List Nat} {keep : Nat → Bool} (hF : Holds p F)
    (hk : Keeps p keep) (roots : List Inst) (hr : ∀ i ∈ roots, i.1 ∈ F ∧ keep i.1 = false) :
    ∃ T, (∀ i ∈ roots, i ∈ T) ∧ Reached (p.inst keep) T := by
  induction roots with
  | nil => exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons i roots ih =>
    obtain ⟨S, hS, hS'⟩ := ih fun j hj => hr j (List.mem_cons_of_mem _ hj)
    obtain ⟨hiF, hin⟩ := hr i List.mem_cons_self
    obtain ⟨T, hT, hT'⟩ := finite_of_rank hF hk _ i hiF (Nat.lt_succ_self _) hin
    refine ⟨T ++ S, fun j hj => ?_, hT'.append hS'⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact List.mem_append_left _ hT
    · exact List.mem_append_right _ (hS j hj)

/-- **Every program has a release build, and it gives what the debug build gives**: its table is
finite, holds what the roots reach, and may fold the instantiations whose code is the same. -/
theorem release_build [DecidableEq Inst] {p : Prog} {F : List Nat} {keep : Nat → Bool}
    (hF : Holds p F) (hk : Keeps p keep) (roots : List Inst)
    (hr : ∀ i ∈ roots, i.1 ∈ F ∧ keep i.1 = false ∧ closedAll i.2 = true) :
    ∃ T, (∀ i ∈ roots, i ∈ T) ∧ Reached (p.inst keep) T ∧
      ∀ ρ, Folds (p.inst keep) T ρ → ∀ n, ∀ i ∈ roots, ∀ x,
        runCode p (table (p.inst keep) T ρ) n (ρ i) x = run p n i.1 (dicts p [] i.2) x := by
  obtain ⟨T, hT, hT'⟩ := finite_table hF hk roots fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩
  exact ⟨T, hT, hT', fun ρ hρ n i hi x =>
    run_table p keep hT' hρ n (hr i hi).2.2 (hT i hi) x⟩

end Special

end Builds

end Stilt
