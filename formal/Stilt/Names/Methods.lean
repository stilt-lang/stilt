import Stilt.Names.Cycles
import Stilt.Names.Scope

/-!
# What a method call names

`x.m(…)`, on a value of a type of the program, names an inherent function of the type, a method
of a trait in scope that the type has an impl of, or a field, in this order, and what other
modules keep private only when it finds none of these (traits.method-resolution). This file
proves what a reader relies on:

- what another module keeps private changes no call that has a meaning without it
  (`private_unseen`), and a call that relied on a private trait is an error once the trait
  goes, never another call (`relied`);
- the order of the first two steps never decides: no module sees both an inherent function
  and a trait's method of one name for a type (`apart`), so a call has one candidate and there
  is no overloading (`one_callee`). This rests on E0308, on the orphan rule and on modules that
  depend on one another in no circle: `needs_clash`, `needs_placed` and `needs_acyclic` break it
  without each.

Left out: the bounds of an impl, a receiver whose type is a type parameter, and the functions
that a release adds to `std`, which `Stilt.Names.Added` has.
-/

namespace Stilt.Names.Methods

open Relation (TransGen)

/-- A module's name. -/
abbrev Mod := String

/-- An inherent function of the type, private to its module or not. -/
structure Fn where
  name : String
  home : Mod
  isPub : Bool
  deriving DecidableEq, Repr

structure Trait where
  name : String
  home : Mod
  isPub : Bool
  members : List String
  deriving DecidableEq, Repr

/-- An impl of a trait for the type, and the module that holds it. -/
structure Given where
  trait : Trait
  home : Mod
  deriving DecidableEq, Repr

/-- A type constructor: its module, its inherent functions, its impls and its fields. -/
structure Ty where
  home : Mod
  own : List Fn
  impls : List Given
  fields : List String := []
  deriving DecidableEq, Repr

/-- What a call names. -/
inductive Callee where
  | inherent (f : Fn)
  | trait (g : Given)
  | field
  /-- E0213: a private function of the type. -/
  | hidden
  /-- E0319: methods of several traits. -/
  | ambiguous
  /-- E0314: nothing. -/
  | nothing
  deriving DecidableEq, Repr

/-- Whether the module `me` sees what `home` declares (program.visibility). -/
def sees (me home : Mod) (isPub : Bool) : Bool := isPub || home == me

def Fn.seen (me : Mod) (f : Fn) : Bool := sees me f.home f.isPub

def Given.seen (me : Mod) (g : Given) : Bool := sees me g.trait.home g.trait.isPub

/-- The one trait of a list, or E0319 for several (traits.ambiguous-methods). -/
def among : List Given → Option Callee
  | [] => none
  | [g] => some (.trait g)
  | _ => some .ambiguous

/-- Whether an impl gives a method `m`, by a trait in scope. -/
def Given.gives (scope : Trait → Bool) (m : String) (g : Given) : Bool :=
  scope g.trait && g.trait.members.contains m

/-- What the call finds among what the module `me` sees: steps 1, 2 and 4 of
traits.method-resolution. -/
def visible (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) : Option Callee :=
  ((ty.own.find? fun f => f.seen me && f.name == m).map .inherent).or <|
    (among (ty.impls.filter fun g => g.seen me && g.gives scope m)).or <|
      if ty.fields.contains m then some .field else none

/-- What it finds among what other modules keep private, when it finds nothing else. -/
def kept (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) : Option Callee :=
  if ty.own.any fun f => !f.seen me && f.name == m then some .hidden
  else among (ty.impls.filter fun g => !g.seen me && g.gives scope m)

/-- What `x.m(…)` names in the module `me`, where `scope` says which traits are in scope
(traits.method-resolution). -/
def resolve (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) : Callee :=
  ((visible me scope ty m).or (kept me scope ty m)).getD .nothing

/-! ## What other modules keep private -/

/-- The type as it would be if nothing that other modules keep private were declared. -/
def Ty.hide (me : Mod) (ty : Ty) : Ty :=
  { ty with own := ty.own.filter (·.seen me), impls := ty.impls.filter (·.seen me) }

theorem find?_filter_and {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).find? (fun a => p a && q a) = l.find? fun a => p a && q a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases hp : p a with
      | true => simp [hp, ih, List.find?_cons]
      | false => simp [hp, ih]

theorem visible_hide (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) :
    visible me scope (ty.hide me) m = visible me scope ty m := by
  unfold visible Ty.hide
  simp only [find?_filter_and, List.filter_filter]
  have same : (fun g : Given => (g.seen me && g.gives scope m) && g.seen me) =
      fun g => g.seen me && g.gives scope m := by
    funext g
    cases g.seen me <;> simp
  rw [same]

theorem kept_hide (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) :
    kept me scope (ty.hide me) m = none := by
  have a : (ty.own.filter (·.seen me)).any (fun f => !f.seen me && f.name == m) = false := by
    simp only [List.any_eq_false, List.mem_filter]
    rintro f ⟨_, h⟩
    simp [h]
  have b : (ty.impls.filter (·.seen me)).filter (fun g => !g.seen me && g.gives scope m) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_filter]
    rintro g ⟨_, h⟩
    simp [h]
  simp [kept, Ty.hide, a, b, among]

/-- A call that has a meaning when nothing that other modules keep private is there has the same
meaning when it is: a private trait, or a private function, takes no call from another module
(traits.private-traits, program.visibility).

Paths past a private item are in `Stilt.Names.Unseen`.

Missing from program.visibility: the fields of a type, which have its visibility. -/
theorem private_unseen {me : Mod} {scope : Trait → Bool} {ty : Ty} {m : String}
    (h : resolve me scope (ty.hide me) m ≠ .nothing) :
    resolve me scope ty m = resolve me scope (ty.hide me) m := by
  unfold resolve at *
  rw [kept_hide, visible_hide] at *
  cases hv : visible me scope ty m with
  | some c => simp
  | none => simp [hv] at h

/-- So two versions of a type that differ in what another module keeps private agree on every
call that has a meaning in what is seen: the module may change or remove a private trait in any
version (traits.private-traits). -/
theorem versions_agree {me : Mod} {scope : Trait → Bool} {old new : Ty} {m : String}
    (same : old.hide me = new.hide me) (h : resolve me scope (old.hide me) m ≠ .nothing) :
    resolve me scope new m = resolve me scope old m := by
  rw [private_unseen h, private_unseen (same ▸ h), same]

theorem among_trait {l : List Given} {g : Given} (h : among l = some (.trait g)) : l = [g] := by
  match l, h with
  | [_], h => simpa [among] using h

theorem visible_seen {me : Mod} {scope : Trait → Bool} {ty : Ty} {m : String} {g : Given}
    (h : visible me scope ty m = some (.trait g)) : g.seen me = true := by
  unfold visible at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · simp at h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · have : g ∈ ty.impls.filter fun g => g.seen me && g.gives scope m := by
        rw [among_trait h]; exact .head _
      simp only [List.mem_filter, Bool.and_eq_true] at this
      exact this.2.1
    · split at h <;> simp at h

/-- A call that names a method of a trait that another module keeps private is an error once
that trait goes: it never becomes a call of something else (traits.private-traits). -/
theorem relied {me : Mod} {scope : Trait → Bool} {ty : Ty} {m : String} {g : Given}
    (hidden : g.seen me = false) (h : resolve me scope ty m = .trait g) :
    resolve me scope { ty with impls := ty.impls.filter (· ≠ g) } m = .nothing := by
  unfold resolve at h
  cases hv : visible me scope ty m with
  | some c =>
      simp only [hv, Option.some_or, Option.getD_some] at h
      rw [visible_seen (hv.trans (congrArg some h))] at hidden
      simp at hidden
  | none =>
      simp only [hv, Option.none_or] at h
      have hk : kept me scope ty m = some (.trait g) := by
        cases hk : kept me scope ty m with
        | none => simp [hk] at h
        | some c => simpa [hk] using h
      -- Nothing seen, no private function, and `g` alone among the private traits.
      unfold kept at hk
      split at hk
      · simp at hk
      · next hf =>
          have one := among_trait hk
          have swap : ∀ q : Given → Bool, (ty.impls.filter (· ≠ g)).filter q =
              (ty.impls.filter q).filter (· ≠ g) := fun q => by
            rw [List.filter_filter, List.filter_filter]
            congr 1
            funext a
            exact Bool.and_comm _ _
          have gone : (ty.impls.filter (· ≠ g)).filter
              (fun g => !g.seen me && g.gives scope m) = [] := by
            rw [swap, one]
            simp
          have seenGone : (ty.impls.filter (· ≠ g)).filter
              (fun g => g.seen me && g.gives scope m) = [] := by
            have none : ty.impls.filter (fun g => g.seen me && g.gives scope m) = [] := by
              unfold visible at hv
              simp only [Option.or_eq_none_iff] at hv
              cases hl : ty.impls.filter (fun g => g.seen me && g.gives scope m) with
              | nil => rfl
              | cons a l =>
                  rw [hl] at hv
                  cases l <;> simp [among] at hv
            rw [swap, none]; rfl
          have hv' : visible me scope { ty with impls := ty.impls.filter (· ≠ g) } m = none := by
            unfold visible at hv ⊢
            simp only [Option.or_eq_none_iff] at hv ⊢
            exact ⟨hv.1, by rw [seenGone]; rfl, hv.2.2⟩
          have hk' : kept me scope { ty with impls := ty.impls.filter (· ≠ g) } m = none := by
            unfold kept
            simp only [hf, gone, among]
            rfl
          unfold resolve
          rw [hv', hk']
          rfl

/-! ## One candidate -/

/-- A checked type: its inherent functions are in its module (E0301), with one name each
(E0208), and no impl's trait has a member of the name of one that the impl's module sees
(E0308, traits.name-clashes). -/
structure Ty.Ok (ty : Ty) : Prop where
  own : ∀ f ∈ ty.own, f.home = ty.home
  names : ty.own.Pairwise fun f f' => f.name ≠ f'.name
  clash : ∀ g ∈ ty.impls, ∀ f ∈ ty.own, f.name ∈ g.trait.members → f.seen g.home = false

/-- What a program's modules give: an impl is in its trait's module or its type's (E0303), and
its module depends on its type's. -/
structure Ty.Placed (ty : Ty) (dep : Mod → Mod → Prop) : Prop where
  home : ∀ g ∈ ty.impls, g.home = g.trait.home ∨ g.home = ty.home
  named : ∀ g ∈ ty.impls, ty.home ≠ g.home → dep g.home ty.home

/-- No module that has a trait in scope sees both an inherent function and the trait's method of
one name for a type (traits.no-overloading, traits.name-clashes). E0308 spares a function that
the impl's module doesn't see, and the module that does see it can't have the trait in scope. -/
theorem apart {ty : Ty} {dep : Mod → Mod → Prop} (ok : ty.Ok) (placed : ty.Placed dep)
    (acyclic : ∀ m, ¬TransGen dep m m) {me : Mod} {f : Fn} {g : Given} (hf : f ∈ ty.own)
    (hg : g ∈ ty.impls) (scope : g.trait.home = me ∨ dep me g.trait.home)
    (sf : f.seen me = true) (hm : f.name ∈ g.trait.members) : False := by
  have unseen := ok.clash g hg f hf hm
  have home := ok.own f hf
  simp only [Fn.seen, sees, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at unseen
  have hme : ty.home = me := by
    simp only [Fn.seen, sees, unseen.1, Bool.false_or, beq_iff_eq] at sf
    exact home.symm.trans sf
  have away : ty.home ≠ g.home := by rw [← home]; exact unseen.2
  have at_ : g.home = g.trait.home := (placed.home g hg).resolve_right (Ne.symm away)
  have back := placed.named g hg away
  rcases scope with h | h
  · exact away (hme.trans (h.symm.trans at_.symm))
  · rw [hme, at_] at back
    exact acyclic me ((TransGen.single h).tail back)

/-- What a call could mean, in no order: a function that the module sees, or a method of a trait
in scope that it sees. -/
inductive Candidate (me : Mod) (scope : Trait → Bool) (ty : Ty) (m : String) : Callee → Prop
  | inherent {f} : f ∈ ty.own → f.seen me = true → f.name = m →
      Candidate me scope ty m (.inherent f)
  | trait {g} : g ∈ ty.impls → g.seen me = true → g.gives scope m = true →
      Candidate me scope ty m (.trait g)

/-- A list with two different members gives E0319. -/
theorem among_two {l : List Given} {g g' : Given} (h : g ∈ l) (h' : g' ∈ l) (hne : g ≠ g') :
    among l = some .ambiguous := by
  match l, h, h' with
  | [a], h, h' => simp at h h'; exact absurd (h.trans h'.symm) hne
  | _ :: _ :: _, _, _ => rfl

/-- Two traits in scope that give a type a member of one name are E0319 for every use of it,
since no inherent function that the module sees has the name
(traits.shared-member-names, traits.ambiguous-methods).

Missing from traits.shared-member-names: a type parameter whose bounds both have the member,
and that no form names it through one trait. -/
theorem shared {ty : Ty} {dep : Mod → Mod → Prop} (ok : ty.Ok) (placed : ty.Placed dep)
    (acyclic : ∀ m, ¬TransGen dep m m) {me : Mod} {scope : Trait → Bool} {m : String}
    (inScope : ∀ t, scope t = true → t.home = me ∨ dep me t.home) {g g' : Given}
    (hg : Candidate me scope ty m (.trait g)) (hg' : Candidate me scope ty m (.trait g'))
    (hne : g ≠ g') : resolve me scope ty m = .ambiguous := by
  cases hg with
  | trait hg sg eg =>
  cases hg' with
  | trait hg' sg' eg' =>
  have e := eg
  simp only [Given.gives, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at e
  have noOwn : (ty.own.find? fun f => f.seen me && f.name == m) = none := by
    rw [List.find?_eq_none]
    intro f hf h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact apart ok placed acyclic hf hg (inScope _ e.1) h.1 (h.2 ▸ e.2)
  have two := among_two (l := ty.impls.filter fun g => g.seen me && g.gives scope m)
    (List.mem_filter.mpr ⟨hg, by simp [sg, eg]⟩)
    (List.mem_filter.mpr ⟨hg', by simp [sg', eg']⟩) hne
  simp [resolve, visible, noOwn, two]

/-- A call that isn't ambiguous names its one candidate, when it has one: whatever the order in
which the steps are taken, and with no look at the arguments (traits.no-overloading). -/
theorem one_callee {ty : Ty} {dep : Mod → Mod → Prop} (ok : ty.Ok) (placed : ty.Placed dep)
    (acyclic : ∀ m, ¬TransGen dep m m) {me : Mod} {scope : Trait → Bool} {m : String}
    (inScope : ∀ t, scope t = true → t.home = me ∨ dep me t.home)
    (clear : resolve me scope ty m ≠ .ambiguous) {c : Callee}
    (h : Candidate me scope ty m c) : resolve me scope ty m = c := by
  cases h with
  | @inherent f hf sf hn =>
      have : (ty.own.find? fun f => f.seen me && f.name == m) = some f := by
        cases hx : ty.own.find? fun f => f.seen me && f.name == m with
        | none => exact absurd (List.find?_eq_none.mp hx f hf) (by simp [sf, hn])
        | some f' =>
            have hs := List.find?_some hx
            simp only [Bool.and_eq_true, beq_iff_eq] at hs
            have mem := List.mem_of_find?_eq_some hx
            exact congrArg some (eq_of_pairwise (R := fun a b : Fn => a.name = b.name)
              (fun _ _ e => e.symm) ok.names mem hf (hs.2.trans hn.symm))
      simp [resolve, visible, this]
  | @trait g hg sg eg =>
      have e := eg
      simp only [Given.gives, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at e
      have noOwn : (ty.own.find? fun f => f.seen me && f.name == m) = none := by
        rw [List.find?_eq_none]
        intro f hf h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact apart ok placed acyclic hf hg (inScope _ e.1) h.1 (h.2 ▸ e.2)
      have mem : g ∈ ty.impls.filter fun g => g.seen me && g.gives scope m :=
        List.mem_filter.mpr ⟨hg, by simp [sg, eg]⟩
      cases hl : ty.impls.filter fun g => g.seen me && g.gives scope m with
      | nil => rw [hl] at mem; simp at mem
      | cons a l =>
          cases l with
          | nil =>
              rw [hl] at mem
              simp only [List.mem_singleton] at mem
              simp [resolve, visible, noOwn, hl, among, mem]
          | cons b l => simp [resolve, visible, noOwn, hl, among] at clear

/-! ## Each condition is needed

`main` and `shapes` declare a function `area` of a type, and `solids` a trait with a method
`area`. Two candidates stand side by side when one condition goes. -/

def area (home : Mod) (isPub : Bool) : Fn := ⟨"area", home, isPub⟩

def solid : Trait := ⟨"Solid", "solids", true, ["area"]⟩

/-- Without E0308, a `pub` function and a trait's method are both seen. -/
theorem needs_clash :
    let ty : Ty := { home := "shapes", own := [area "shapes" true], impls := [⟨solid, "solids"⟩] }
    ty.Placed (fun a b => a = "solids" ∧ b = "shapes") ∧
      Candidate "main" (fun _ => true) ty "area" (.inherent (area "shapes" true)) ∧
      Candidate "main" (fun _ => true) ty "area" (.trait ⟨solid, "solids"⟩) :=
  ⟨⟨by simp [solid], by simp⟩, .inherent (.head _) rfl rfl, .trait (.head _) rfl rfl⟩

/-- Without the orphan rule, the impl can stand in a module that depends on both, which doesn't
see the private function of `main`. `main` sees it, and has the trait in scope. -/
theorem needs_placed :
    let ty : Ty := { home := "main", own := [area "main" false], impls := [⟨solid, "other"⟩] }
    ty.Ok ∧
      Candidate "main" (fun _ => true) ty "area" (.inherent (area "main" false)) ∧
      Candidate "main" (fun _ => true) ty "area" (.trait ⟨solid, "other"⟩) :=
  ⟨⟨by simp [area], by simp, by simp [area, Fn.seen, sees]⟩,
    .inherent (.head _) rfl rfl, .trait (.head _) rfl rfl⟩

/-- With modules that depend on each other, the impl can stand in the trait's module, whose
trait `main` has in scope. -/
theorem needs_acyclic :
    let ty : Ty := { home := "main", own := [area "main" false], impls := [⟨solid, "solids"⟩] }
    ty.Ok ∧ ty.Placed (fun _ _ => True) ∧
      Candidate "main" (fun _ => true) ty "area" (.inherent (area "main" false)) ∧
      Candidate "main" (fun _ => true) ty "area" (.trait ⟨solid, "solids"⟩) :=
  ⟨⟨by simp [area], by simp, by simp [area, Fn.seen, sees]⟩, ⟨by simp [solid], by simp⟩,
    .inherent (.head _) rfl rfl, .trait (.head _) rfl rfl⟩

/-! ## Examples -/

/-- A private `area` hides no trait's method and no field from another module, and is E0213 when
there is nothing else (program.visibility). -/
example :
    let ty : Ty := ⟨"shapes", [area "shapes" false], [], []⟩
    resolve "main" (fun _ => true) ty "area" = .hidden ∧
      resolve "main" (fun _ => true) { ty with fields := ["area"] } "area" = .field ∧
      resolve "main" (fun _ => true) { ty with impls := [⟨solid, "solids"⟩] } "area" =
        .trait ⟨solid, "solids"⟩ ∧
      resolve "shapes" (fun _ => true) ty "area" = .inherent (area "shapes" false) := by
  decide

/-- A private trait gives a call that finds nothing else, and nothing once it goes. -/
example :
    let g : Given := ⟨{ solid with isPub := false }, "solids"⟩
    let ty : Ty := ⟨"shapes", [], [g], []⟩
    resolve "main" (fun _ => true) ty "area" = .trait g ∧
      resolve "main" (fun _ => true) { ty with impls := [] } "area" = .nothing := by decide

end Stilt.Names.Methods
