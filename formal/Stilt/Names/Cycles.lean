/-!
# Import cycles, and the order in which modules are checked

A module is compiled against the interfaces of the modules it depends on, and
program.no-cycles makes these dependencies acyclic. This file proves what that rule gives,
for any check that reads of the other modules only the results of those it depends on:

- the modules can be checked one after another exactly when no module depends on itself
  (`order_exists_iff`), so the rule rejects no more than it must;
- every such order gives each module one result (`orders_agree`), so an implementation may
  check modules in any order, or at once;
- modules in cycles fall into groups that share no module, each with a `use` or a path
  inside it to report its one E0206 at (`together_unique`, `cycle_has_place`);
- when no package depends on itself, which is assumed here, a cycle of modules lies in
  one package (`acyclic_of_packages`), so a dependency never causes an E0206 in the program
  that uses it.

`dep m d` says that `m` depends on `d`: it imports `d`, or a path in it names an item of `d`
and `d` isn't `m`. A result stands for all that checking a module gives, its interface and
its diagnostics.
-/

namespace Stilt.Names.Cycles

open Relation (TransGen)

section Orders

variable {M I : Type}

/-- A path of dependencies starts with one. -/
theorem first_step {dep : M → M → Prop} {m n : M} (h : TransGen dep m n) :
    ∃ d, dep m d ∧ (d = n ∨ TransGen dep d n) := by
  induction h with
  | single e => exact ⟨_, e, .inl rfl⟩
  | tail _ e ih =>
      obtain ⟨d, hd, rfl | h⟩ := ih
      · exact ⟨d, hd, .inr (.single e)⟩
      · exact ⟨d, hd, .inr (h.tail e)⟩

/-- Modules in an order in which they can be checked, the last one checked first: each
comes once, after every module it depends on. -/
inductive Ordered (dep : M → M → Prop) : List M → Prop
  | nil : Ordered dep []
  | cons {m : M} {l : List M} : Ordered dep l → m ∉ l → (∀ d, dep m d → d ∈ l) →
      Ordered dep (m :: l)

theorem Ordered.closed {dep : M → M → Prop} {l : List M} (h : Ordered dep l) :
    ∀ m ∈ l, ∀ d, dep m d → d ∈ l := by
  induction h with
  | nil => simp
  | cons _ _ hd ih =>
      intro x hx d hxd
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ (hd d hxd)
      · exact List.mem_cons_of_mem _ (ih x hx d hxd)

/-- Some module of a list that isn't empty depends on none of it, through any number of
steps, when none depends on itself. -/
theorem exists_first {dep : M → M → Prop} :
    ∀ {l : List M}, l ≠ [] → (∀ m ∈ l, ¬TransGen dep m m) →
      ∃ m ∈ l, ∀ d ∈ l, ¬TransGen dep m d
  | [], h, _ => absurd rfl h
  | [a], _, ha => ⟨a, by simp, by simpa using ha a (by simp)⟩
  | a :: b :: l, _, ha => by
      obtain ⟨m, hm, hmin⟩ := exists_first (l := b :: l) (by simp)
        (fun m hm => ha m (List.mem_cons_of_mem _ hm))
      by_cases hma : TransGen dep m a
      · refine ⟨a, by simp, fun d hd h => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ha d (by simp) h
        · exact hmin d hd (hma.trans h)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun d hd h => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hma h
        · exact hmin d hd h

/-- What an ordered list holds, a path of dependencies never leaves. -/
theorem Ordered.reaches {dep : M → M → Prop} {l : List M} (h : Ordered dep l) {m d : M}
    (hm : m ∈ l) (hd : TransGen dep m d) : d ∈ l := by
  induction hd with
  | single e => exact h.closed _ hm _ e
  | tail _ e ih => exact h.closed _ ih _ e

variable [DecidableEq M]

/-- The results of checking modules in an order, each from the results before it. -/
def run (check : M → (M → Option I) → I) : List M → M → Option I
  | [] => fun _ => none
  | m :: l => fun x => if x = m then some (check m (run check l)) else run check l x

/-- A check reads the results of the modules that a module depends on, and no other. -/
def ReadsOnly (dep : M → M → Prop) (check : M → (M → Option I) → I) : Prop :=
  ∀ m e e', (∀ d, dep m d → e d = e' d) → check m e = check m e'

/-- The result of a module is its check on all the results, those that came after it too. -/
theorem run_eq {dep : M → M → Prop} {check : M → (M → Option I) → I}
    (hc : ReadsOnly dep check) {l : List M} (h : Ordered dep l) :
    ∀ m ∈ l, run check l m = some (check m (run check l)) := by
  induction h with
  | nil => simp
  | @cons m l hl hm hd ih =>
      have keep : ∀ d ∈ l, run check (m :: l) d = run check l d := by
        intro d hdl
        have : d ≠ m := fun e => hm (e ▸ hdl)
        simp [run, this]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [show run check (x :: l) x = some (check x (run check l)) by simp [run]]
        rw [hc x _ _ fun d hxd => (keep d (hd d hxd)).symm]
      · rw [keep x hx, ih x hx]
        rw [hc x _ _ fun d hxd => (keep d (hl.closed x hx d hxd)).symm]

/-- The order in which modules are checked never changes a result: two orders give a module
that both check the same one (program.no-cycles). -/
theorem orders_agree {dep : M → M → Prop} {check : M → (M → Option I) → I}
    (hc : ReadsOnly dep check) {l l' : List M} (h : Ordered dep l) (h' : Ordered dep l') :
    ∀ m ∈ l, m ∈ l' → run check l m = run check l' m := by
  induction h with
  | nil => simp
  | @cons m l hl hm hd ih =>
      intro x hx hx'
      by_cases e : x = m
      · subst e
        rw [run_eq hc h' x hx']
        simp only [run, ite_true]
        rw [hc x _ _ fun d hxd => ih d (hd d hxd) (h'.closed x hx' d hxd)]
      · simp only [run, e, ite_false]
        exact ih x ((List.mem_cons.mp hx).resolve_left e) hx'

/-- A program's modules can be checked one after another exactly when none depends on
itself, so program.no-cycles rejects only programs that no order can check. `ms` is the
program's modules, which hold every module that one of them depends on. -/
theorem order_exists_iff {dep : M → M → Prop} {ms : List M}
    (closed : ∀ m ∈ ms, ∀ d, dep m d → d ∈ ms) :
    (∃ l, Ordered dep l ∧ ∀ m, m ∈ l ↔ m ∈ ms) ↔ ∀ m ∈ ms, ¬TransGen dep m m := by
  constructor
  · rintro ⟨l, hl, hms⟩ m hm
    have hml := (hms m).mpr hm
    clear hms hm closed
    induction hl with
    | nil => simp at hml
    | @cons a l hl ha hd ih =>
        intro hc
        rcases List.mem_cons.mp hml with rfl | hml
        · have : m ∈ l := by
            obtain ⟨d, e, rfl | h⟩ := first_step hc
            · exact hd _ e
            · exact hl.reaches (hd _ e) h
          exact ha this
        · exact ih hml hc
  · intro hac
    have grow : ∀ n (l : List M), Ordered dep l → (∀ m ∈ l, m ∈ ms) →
        (ms.filter (· ∉ l)).length ≤ n → ∃ l, Ordered dep l ∧ ∀ m, m ∈ l ↔ m ∈ ms := by
      intro n
      induction n with
      | zero =>
          intro l hl hsub hn
          refine ⟨l, hl, fun m => ⟨hsub m, fun hm => ?_⟩⟩
          have := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
          simpa using List.filter_eq_nil_iff.mp this m hm
      | succ n ih =>
          intro l hl hsub hn
          by_cases he : ms.filter (· ∉ l) = []
          · exact ih l hl hsub (by rw [he]; simp)
          · obtain ⟨m, hm, hmin⟩ := exists_first he
              (fun m hm => hac m (List.mem_filter.mp hm).1)
            obtain ⟨hmms, hml⟩ := List.mem_filter.mp hm
            have hml : m ∉ l := by simpa using hml
            refine ih (m :: l) (.cons hl hml fun d hd => ?_) ?_ ?_
            · refine Classical.byContradiction fun hdl => hmin d ?_ (.single hd)
              exact List.mem_filter.mpr ⟨closed m hmms d hd, by simpa using hdl⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hmms
              · exact hsub x hx
            · have : (ms.filter (· ∉ m :: l)).length < (ms.filter (· ∉ l)).length := by
                have e : ms.filter (· ∉ m :: l) = (ms.filter (· ∉ l)).filter (· ≠ m) := by
                  rw [List.filter_filter]
                  congr 1
                  funext x
                  simp [not_or]
                rw [e]
                exact List.length_filter_lt_length_iff_exists.mpr ⟨m, hm, by simp⟩
              omega
    exact grow _ [] .nil (by simp) (Nat.le_refl _)

end Orders

/-! ## Groups -/

section Groups

variable {M : Type} {dep : M → M → Prop}

/-- Two modules depend on one another (program.no-cycles): each is in the cycle of the
other. -/
def Together (dep : M → M → Prop) (m n : M) : Prop := TransGen dep m n ∧ TransGen dep n m

theorem Together.symm {m n : M} (h : Together dep m n) : Together dep n m := ⟨h.2, h.1⟩

theorem Together.trans {m n k : M} (h : Together dep m n) (h' : Together dep n k) :
    Together dep m k := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Two groups that share a module are one, so each module in a cycle is in one group, and
a program has one E0206 for each (program.no-cycles). -/
theorem together_unique {m n k : M} (hm : Together dep k m) (hn : Together dep k n) :
    ∀ x, Together dep m x ↔ Together dep n x :=
  fun _ => ⟨fun h => hn.symm.trans (hm.trans h), fun h => hm.symm.trans (hn.trans h)⟩

/-- Each group of modules in a cycle has a `use` or a path of one of them that names
another, or itself: the error always has a place (program.no-cycles).

Missing from program.no-cycles: which of these places E0206 is at, the last one. -/
theorem cycle_has_place {m : M} (h : TransGen dep m m) :
    ∃ d, dep m d ∧ Together dep m d := by
  obtain ⟨d, e, rfl | h⟩ := first_step h
  · exact ⟨d, e, .single e, .single e⟩
  · exact ⟨d, e, .single e, h⟩

end Groups

/-! ## Packages -/

section Packages

variable {M P : Type} {dep : M → M → Prop}

/-- Modules in no cycle within their packages are in no cycle at all, when a module names
only modules of its own package and of those its package depends on, and no package depends
on itself: both are assumed here. So a package without an import cycle has none in any
program that uses it (program.no-cycles). -/
theorem acyclic_of_packages (package : M → P) {needs : P → P → Prop}
    (imports : ∀ m d, dep m d → package m = package d ∨ needs (package m) (package d))
    (packages : ∀ p, ¬TransGen needs p p)
    (own : ∀ m, ¬TransGen (fun a b => dep a b ∧ package a = package b) m m) :
    ∀ m, ¬TransGen dep m m := by
  have key : ∀ m n, TransGen dep m n →
      (TransGen (fun a b => dep a b ∧ package a = package b) m n ∧ package m = package n) ∨
        TransGen needs (package m) (package n) := by
    intro m n h
    induction h with
    | single e =>
        rcases imports _ _ e with h | h
        · exact .inl ⟨.single ⟨e, h⟩, h⟩
        · exact .inr (.single h)
    | tail _ e ih =>
        rcases ih with ⟨h, hp⟩ | h <;> rcases imports _ _ e with h' | h'
        · exact .inl ⟨h.tail ⟨e, h'⟩, hp.trans h'⟩
        · exact .inr (.single (hp ▸ h'))
        · exact .inr (h' ▸ h)
        · exact .inr (h.tail h')
  intro m h
  rcases key m m h with ⟨h, _⟩ | h
  · exact own m h
  · exact packages _ h

end Packages

/-! ## Examples -/

/-- Three modules: `main` imports `shapes` and `text`, and `shapes` imports `text`. -/
def imports : String → String → Prop := fun m d =>
  (m, d) ∈ [("main", "shapes"), ("main", "text"), ("shapes", "text")]

/-- Checking a module here counts the modules that it reaches. -/
def count (m : String) (e : String → Option Nat) : Nat :=
  if m = "main" then 1 + (e "shapes").getD 0 + (e "text").getD 0
  else if m = "shapes" then 1 + (e "text").getD 0 else 1

example : run count ["main", "shapes", "text"] "main" = some 4 := by decide
example : Ordered imports ["main", "shapes", "text"] :=
  .cons (.cons (.cons .nil (by simp) (by simp [imports])) (by simp)
    (by simp [imports])) (by simp) (by simp [imports])

/-- With `text` importing `shapes` too, the two are in a cycle, and no order checks them:
one checked first would read no result of the other. -/
example (dep : String → String → Prop) (h : dep "shapes" "text") (h' : dep "text" "shapes") :
    ¬∃ l, Ordered dep l ∧ "text" ∈ l := by
  rintro ⟨l, hl, ht⟩
  induction hl with
  | nil => simp at ht
  | @cons a l hl ha hd ih =>
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha (hl.closed _ (hd _ h') _ h)
      · exact ih ht

end Stilt.Names.Cycles
