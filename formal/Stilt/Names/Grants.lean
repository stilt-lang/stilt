/-!
# What a manifest grants

A dependency's entry grants it what its `may` lists: `io`, capabilities, or `unsafe`
(packages.grants, facts.capability-grants). An E0608 stands for each thing that the
dependency's own code has and its entry doesn't grant (packages.ungranted-effects), and
offers the narrowest grant (facts.ungranted-capabilities). This file proves that the grant
offered is a valid `may`, that it clears every E0608, and that it is the least one: any
grant that clears them allows all that it allows (`narrowest_least`).

What a package's own code has is `Stilt.Names.Effects`' subject. How strings read as grants
is outside the model.
-/

namespace Stilt.Names

/-- The capabilities below `io`, in the order that messages give them
(facts.capabilities). -/
inductive Capability where
  | fs | net | clock | env | console | rand | spawn | exec
  deriving DecidableEq, Repr

/-- Every capability, in order. -/
def Capability.all : List Capability := [.fs, .net, .clock, .env, .console, .rand, .spawn, .exec]

theorem Capability.mem_all (c : Capability) : c ∈ Capability.all := by cases c <;> decide

/-- What a package's own code can have that needs a grant: a capability, `io` without a
capability, or an `unsafe` block (packages.own-effects, facts.own-capabilities,
c.unsafe-in-api). -/
inductive Own where
  | cap (c : Capability)
  | io
  | unsafeBlock
  deriving DecidableEq, Repr

/-- One string of a `may` (packages.grants). -/
inductive Grant where
  | io
  | cap (c : Capability)
  | unsafeCode
  deriving DecidableEq, Repr

/-- Whether a grant allows what own code has: `io` every capability and `io` without one, a
capability itself, and `unsafe` C code alone (facts.capability-grants,
c.granting-unsafe). -/
def Grant.allows : Grant → Own → Bool
  | .io, .cap _ | .io, .io | .unsafeCode, .unsafeBlock => true
  | .cap c, .cap d => c = d
  | _, _ => false

/-- A valid `may`: no string twice, and no capability beside `io`. Any other is E0600
(packages.grants). -/
def mayOk (may : List Grant) : Bool :=
  decide may.Nodup && !(may.contains .io && may.any (fun g => match g with
    | .cap _ => true
    | _ => false))

/-- Whether a `may` allows what own code has. -/
def allowed (may : List Grant) (o : Own) : Bool := may.any (·.allows o)

/-- What a dependency's own code has and its entry doesn't grant, each an E0608 at the entry
(packages.ungranted-effects). -/
def ungranted (may : List Grant) (own : List Own) : List Own :=
  own.filter fun o => !allowed may o

/-- The grant that an E0608 offers: the capabilities that the own code has, in their order,
or `io` alone when it performs `io` without a capability, and `unsafe` when it holds an
`unsafe` block (facts.ungranted-capabilities, c.granting-unsafe). -/
def narrowest (own : List Own) : List Grant :=
  (if own.contains .io then [.io]
    else (Capability.all.filter fun c => own.contains (.cap c)).map .cap) ++
  if own.contains .unsafeBlock then [.unsafeCode] else []

theorem ungranted_nil {may : List Grant} {own : List Own} :
    ungranted may own = [] ↔ ∀ o ∈ own, allowed may o = true := by
  simp [ungranted, List.filter_eq_nil_iff]

/-- What the narrowest grant allows is what the own code has, but for the capabilities that
`io` brings with it. -/
theorem narrowest_allows {own : List Own} {o : Own} :
    allowed (narrowest own) o = true ↔
      o ∈ own ∨ (.io ∈ own ∧ ∃ c, o = .cap c) := by
  unfold allowed narrowest
  rw [List.any_append, Bool.or_eq_true]
  by_cases hio : Own.io ∈ own <;> by_cases hun : Own.unsafeBlock ∈ own <;>
    cases o <;> simp [hio, hun, Grant.allows, Capability.mem_all]

/-- The grant that an E0608 offers leaves none: written in the entry, it allows all that
the dependency's own code has (packages.ungranted-effects). -/
theorem narrowest_enough (own : List Own) : ungranted (narrowest own) own = [] :=
  ungranted_nil.mpr fun _ ho => narrowest_allows.mpr (.inl ho)

/-- And it is the narrowest: every `may` that leaves no E0608 allows what it allows, and so
trusts the dependency with no less (facts.ungranted-capabilities).

Missing from facts.ungranted-capabilities: the function and the call that the message
names. -/
theorem narrowest_least {may : List Grant} {own : List Own} (h : ungranted may own = [])
    {o : Own} (ho : allowed (narrowest own) o = true) : allowed may o = true := by
  rw [ungranted_nil] at h
  rcases narrowest_allows.mp ho with ho | ⟨hio, c, rfl⟩
  · exact h o ho
  · obtain ⟨g, hg, hga⟩ := List.any_eq_true.mp (h _ hio)
    refine List.any_eq_true.mpr ⟨g, hg, ?_⟩
    cases g <;> simp_all [Grant.allows]

/-- The grant offered is one that a manifest can hold (packages.grants).

Missing from packages.grants: that a raise needs no grant, nor do the facts that `without`
limits. -/
theorem narrowest_ok (own : List Own) : mayOk (narrowest own) = true := by
  have nodup : (Capability.all.filter fun c => own.contains (.cap c)).Nodup :=
    List.Nodup.sublist List.filter_sublist (by decide)
  have caps : ((Capability.all.filter fun c => own.contains (.cap c)).map Grant.cap).Nodup :=
    List.Pairwise.map _ (fun a b h e => h (by injection e)) nodup
  simp only [List.contains_eq_mem] at caps
  unfold mayOk narrowest
  by_cases hio : Own.io ∈ own <;> by_cases hun : Own.unsafeBlock ∈ own
  · simp [hio, hun]
  · simp [hio, hun]
  · simp only [List.contains_eq_mem, hio, hun, decide_false, decide_true, ite_true,
      Bool.false_eq_true, ite_false, List.nodup_append, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨caps, by simp, ?_⟩, by simp⟩
    intro a ha b hb e
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_singleton] at hb
    rw [hb] at e
    cases e
  · simp only [List.contains_eq_mem, hio, hun, decide_false, Bool.false_eq_true, ite_false,
      List.append_nil, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨caps, by simp⟩

/-- A dependency granted a capability has an E0608 as soon as its own code has another, even
in a private function that no `pub` one names. -/
example : ungranted [.cap .fs] [.cap .fs, .cap .clock] = [.cap .clock] := by decide
/-- `io` doesn't grant `unsafe` (c.granting-unsafe). -/
example : ungranted [.io] [.cap .fs, .io, .unsafeBlock] = [.unsafeBlock] := by decide
example : narrowest [.cap .clock, .cap .fs, .unsafeBlock] =
    [.cap .fs, .cap .clock, .unsafeCode] := by decide
example : narrowest [.cap .fs, .io] = [.io] := by decide
example : mayOk [.io, .cap .fs] = false ∧ mayOk [.cap .fs, .cap .fs] = false
    ∧ mayOk [.io, .unsafeCode] = true ∧ mayOk [] = true := by decide

end Stilt.Names
