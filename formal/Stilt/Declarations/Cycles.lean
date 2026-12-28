import Stilt.Declarations.Groups
import Stilt.Generics

/-!
# Constants in a cycle

Constants must not refer to one another in a cycle, nor a constant to itself: each cycle is E0327,
at the last of the declarations of its constants (declarations.constant-cycles). A trait's constant
has one value for each impl, so it is a constant for each impl here, and those that refer to one
another in a cycle are the same error (traits.trait-constants).

The calculus lists a program's constants in an order where each names only those before it
(`Decls.ConstsTyped`). `cycles_nil` proves that a program has such an order exactly when it has no
cycle, so the calculus leaves out none that is right.
-/

namespace Stilt

/-- The constants of a program in the order of their declarations, a trait's once for each impl,
each with the constants that its value names. -/
abbrev ConstRefs := List (Name × List Name)

/-- `Refers cs a b`: the value of the constant `a` names `b`, or a constant that refers to `b`. -/
inductive Refers (cs : ConstRefs) : Name → Name → Prop
  | names {a b : Name} {ns : List Name} : cs.lookup a = some ns → b ∈ ns → Refers cs a b
  | through {a b c : Name} {ns : List Name} : cs.lookup a = some ns → c ∈ ns → Refers cs c b → Refers cs a b

variable {cs : ConstRefs}

theorem Refers.trans {a b c : Name} (h : Refers cs a b) (h' : Refers cs b c) : Refers cs a c := by
  induction h with
  | names hl hm => exact .through hl hm h'
  | through hl hm _ ih => exact .through hl hm (ih h')

/-- What each constant refers to, found by rounds. -/
def ConstRefs.found (cs : ConstRefs) : List (Name × Name) :=
  leastFacts (cs.flatMap fun c => (cs.flatMap (·.2)).map (c.1, ·)) fun known x => match cs.lookup x.1 with
    | some ns => ns.any fun n => decide (n = x.2) || decide ((n, x.2) ∈ known)
    | none => false

/-- Whether the constant `a` refers to `b`. -/
def ConstRefs.refers (cs : ConstRefs) (a b : Name) : Bool := decide ((a, b) ∈ cs.found)

theorem refers_iff {a b : Name} : cs.refers a b = true ↔ Refers cs a b := by
  rw [ConstRefs.refers, decide_eq_true_eq]
  constructor
  · refine leastFacts_sound (P := fun x => Refers cs x.1 x.2) (fun known hk x hx => ?_) (a, b)
    split at hx
    · rename_i ns hl
      obtain ⟨n, hn, h⟩ := List.any_eq_true.1 hx
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact .names hl hn
      · exact .through hl hn (hk _ h)
    · cases hx
  · have last : ∀ {a b : Name}, Refers cs a b → b ∈ cs.flatMap (·.2) := by
      intro a b h
      induction h with
      | names hl hm => exact List.mem_flatMap.2 ⟨_, mem_of_lookup hl, hm⟩
      | through _ _ _ ih => exact ih
    have fact : ∀ {a b : Name} {ns : List Name}, cs.lookup a = some ns → Refers cs a b →
        (a, b) ∈ cs.flatMap fun c => (cs.flatMap (·.2)).map (c.1, ·) := fun hl h =>
      List.mem_flatMap.2 ⟨_, mem_of_lookup hl, List.mem_map.2 ⟨_, last h, rfl⟩⟩
    intro h
    induction h with
    | names hl hm =>
      refine leastFacts_closed (fact hl (.names hl hm)) ?_
      simp only [hl]
      exact List.any_eq_true.2 ⟨_, hm, by simp⟩
    | through hl hm h ih =>
      refine leastFacts_closed (fact hl (.through hl hm h)) ?_
      simp only [hl]
      exact List.any_eq_true.2 ⟨_, hm, by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact .inr ih⟩

theorem refers_trans (a b c : Name) (h : cs.refers a b = true) (h' : cs.refers b c = true) :
    cs.refers a c = true := refers_iff.2 ((refers_iff.1 h).trans (refers_iff.1 h'))

/-- **The constants in a cycle** (E0327, declarations.constant-cycles and traits.trait-constants):
one error for each group of constants that refer to one another, at the last of their
declarations (`lastOfGroups_last`). A cycle that refers to another is a cycle of its own. -/
def ConstRefs.cycles (cs : ConstRefs) : List Name := lastOfGroups cs.refers (cs.map Prod.fst)

/-- Each cycle is one error (declarations.constant-cycles): a constant that refers to itself has
exactly one in its group. -/
theorem cycles_group {c : Name} (hc : c ∈ cs.map Prod.fst) (h : Refers cs c c) :
    ∃ d ∈ cs.cycles, (Refers cs c d ∧ Refers cs d c) ∧
      ∀ d' ∈ cs.cycles, Refers cs c d' → Refers cs d' c → d' = d := by
  have := group_reported (leads := cs.refers) refers_trans hc (refers_iff.2 h)
  unfold ConstRefs.cycles
  simpa only [refers_iff] using this

/-- **A program without a cycle is one whose constants have an order** (declarations.constant-cycles):
there is no E0327 exactly when the constants can be listed so that each names only those before
it, which is the order they are evaluated in and the list that the calculus has. -/
theorem cycles_nil (hd : (cs.map Prod.fst).Nodup) : cs.cycles = [] ↔
    ∃ order : List Name, order.Perm (cs.map Prod.fst) ∧ ∀ pre c post, order = pre ++ c :: post →
      ∀ ns, cs.lookup c = some ns → ∀ n ∈ ns, n ∈ cs.map Prod.fst → n ∈ pre := by
  rw [ConstRefs.cycles, lastOfGroups_nil refers_trans]
  constructor
  · intro h
    obtain ⟨order, hp, ho⟩ := ordered refers_trans hd h
    exact ⟨order, hp, fun pre c post e ns hl n hn hc => ho pre c post e n hc (refers_iff.2 (.names hl hn))⟩
  · rintro ⟨order, hp, ho⟩ c hc
    cases hcc : cs.refers c c with
    | false => rfl
    | true =>
      exfalso
      have hd' := hp.nodup_iff.2 hd
      -- What a constant of the program refers to comes before it.
      have before : ∀ {a b : Name}, Refers cs a b → b ∈ cs.map Prod.fst → ∀ pre post, order = pre ++ a :: post →
          (∀ {x y : Name} {ns : List Name}, cs.lookup x = some ns → y ∈ ns → Refers cs y b → y ∈ cs.map Prod.fst) →
          b ∈ pre := by
        intro a b h
        induction h with
        | names hl hm => exact fun hb pre post e _ => ho pre _ post e _ hl _ hm hb
        | @through a b c ns hl hm h ih =>
          intro hb pre post e hin
          have hcin := hin hl hm h
          have hcp := ho pre _ post e _ hl _ hm hcin
          obtain ⟨u, v, rfl⟩ := List.append_of_mem hcp
          have := ih hb u (v ++ a :: post) (by rw [e]; simp) hin
          exact List.mem_append_left _ this
      have start : ∀ {y b : Name}, Refers cs y b → y ∈ cs.map Prod.fst := by
        intro y b h
        cases h with
        | names hl _ => exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hl)
        | through hl _ _ => exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hl)
      obtain ⟨pre, post, e⟩ := List.append_of_mem (hp.mem_iff.2 hc)
      have := before (refers_iff.1 hcc) hc pre post e fun _ _ h => start h
      rw [e] at hd'
      exact (List.nodup_append.1 hd').2.2 c this c (.head _) rfl

/-! ## Examples -/

/-- `const A = B`, `const B = A` and `const AFTER = A`, which refers to the cycle and isn't in it. -/
example : ConstRefs.cycles [("A", ["B"]), ("B", ["A"]), ("AFTER", ["A"]), ("ALONE", ["ALONE"])] = ["B", "ALONE"] := by
  decide +kernel

/-- A cycle through the constant of a trait's impl: `const MAX = TOP` in `impl Limits for Gauge`, and
`const TOP = Gauge.MAX` (traits.trait-constants). -/
example : ConstRefs.cycles [("Limits.MAX for Gauge", ["TOP"]), ("TOP", ["Limits.MAX for Gauge"])] = ["TOP"] := by
  decide +kernel

/-- A cycle that refers to another is a cycle of its own: `FIRST` and `SECOND`, then `OUTER`, which
names `INNER` and `FIRST`, and `INNER`, which names `OUTER`. -/
example : ConstRefs.cycles
    [("FIRST", ["SECOND"]), ("SECOND", ["FIRST"]), ("OUTER", ["INNER", "FIRST"]), ("INNER", ["OUTER"])] =
      ["SECOND", "INNER"] := by decide +kernel

example : ConstRefs.cycles [("SIZE", ["DEFAULT"]), ("DEFAULT", []), ("TWICE", ["SIZE", "SIZE"])] = [] := by
  decide +kernel

end Stilt
