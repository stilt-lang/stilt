import Stilt.Locks.Syntax
import Stilt.Semantics
import Stilt.Cells
import Stilt.InPlace.Safe
import Stilt.Maps.Parts
import Stilt.Matching

/-!
# Values without a fact

A value is clear of a fact when every function it holds, at any depth, is one whose call holds no
site of it: a closure whose body holds none, a declared function outside the set that has the fact
(facts.inference). Its parts are clear, and so is every value that reading, writing, entering a
call and leaving one give from clear values. A function value made elsewhere need not be, and what
calling it does is no fact of the caller (facts.calls-through-function-values). A state is clear
when its frame's values are, and, for a fact of which a `when` is no site, so that a `when` may
take a value out of a cell, its cells' values too.
-/

namespace Stilt

variable {S : Site} {D : Decls} {L : List Name}

/-- Every function a value holds, at any depth, is one whose call holds no site of the fact,
the functions of `L` being those that have it. -/
inductive Value.Clear (S : Site) (D : Decls) (L : List Name) : Value → Prop
  | int {n : Int} : Value.Clear S D L (.int n)
  | float {x : FloatVal} : Value.Clear S D L (.float x)
  | str {s : String} : Value.Clear S D L (.str s)
  | bool {b : Bool} : Value.Clear S D L (.bool b)
  | unit : Value.Clear S D L .unit
  | record {R : Name} {fields : List (Name × Value)} :
      (∀ fv ∈ fields, Value.Clear S D L fv.2) → Value.Clear S D L (.record R fields)
  | variant {T C : Name} {payload : List Value} :
      (∀ v ∈ payload, Value.Clear S D L v) → Value.Clear S D L (.variant T C payload)
  | list {vs : List Value} : (∀ v ∈ vs, Value.Clear S D L v) → Value.Clear S D L (.list vs)
  | closure {captured : List (Name × Value)} {ps : List Param} {result : Ty} {ρ : Row}
      {body : Expr} :
      body.clear S D L = true → (∀ xv ∈ captured, Value.Clear S D L xv.2) →
      Value.Clear S D L (.closure captured ps result ρ body)
  | function {f : Name} {types : List Ty} {rows : List Row} :
      f ∉ L → Value.Clear S D L (.function f types rows)
  | handle {u : Ty} {k : Nat} : Value.Clear S D L (.handle u k)

namespace Value.Clear

theorem hereditary : Value.Hereditary (Value.Clear S D L) where
  int _ := .int
  float _ := .float
  bool _ := .bool
  str _ := .str
  record _ _ := ⟨fun h => by cases h; assumption, .record⟩
  list _ := ⟨fun h => by cases h; assumption, .list⟩
  handle _ _ := .handle

theorem passesToParts : Value.PassesToParts (Value.Clear S D L) where
  record _ _ h := by cases h; assumption
  variant _ _ _ h := by cases h; assumption
  list _ := ⟨fun h => by cases h; assumption, .list⟩

/-- A part of a clear value is clear. -/
theorem get {v w : Value} {p : Path} (hv : v.Clear S D L) (h : v.get p = .ok w) :
    w.Clear S D L := by
  induction p generalizing v with
  | nil => cases h; exact hv
  | cons s p ih =>
    cases s <;> cases v <;> simp only [Value.get, reduceCtorEq] at h
    · split at h
      · rename_i x hx
        cases hv with
        | record hfs => exact ih (hfs (_, x) (mem_of_lookup hx)) h
      · cases h
    · split at h
      · rename_i x hx
        cases hv with
        | list hvs => exact ih (hvs x (mem_of_elemAt? hx)) h
      · cases h

/-- Writing a clear value into a clear value gives a clear value. -/
theorem set {v w v' : Value} {p : Path} (hv : v.Clear S D L) (hw : w.Clear S D L)
    (h : v.set p w = .ok v') : v'.Clear S D L := by
  induction p generalizing v v' with
  | nil => cases h; exact hw
  | cons s p ih =>
    cases s <;> cases v <;> simp only [Value.set, reduceCtorEq] at h
    · split at h
      · rename_i x hx
        cases hx' : x.set p w with
        | error e => simp [hx', Functor.map, Except.map] at h
        | ok x' =>
          simp only [hx', Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          cases hv with
          | record hfs =>
            have h' := ih (hfs (_, x) (mem_of_lookup hx)) hx'
            refine .record fun fv hfv => ?_
            rcases mem_assocSet hfv with hfv | hfv
            · exact hfs fv hfv
            · exact hfv ▸ h'
      · cases h
    · split at h
      · rename_i x hx
        cases hx' : x.set p w with
        | error e => simp [hx', Functor.map, Except.map] at h
        | ok x' =>
          simp only [hx', Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          cases hv with
          | list hvs =>
            have h' := ih (hvs x (mem_of_elemAt? hx)) hx'
            refine .list fun u hu => ?_
            rcases List.mem_or_eq_of_mem_set hu with hu | rfl
            · exact hvs u hu
            · exact h'
      · cases h

/-- The clause of a clear handler is clear. -/
theorem clause {handler c : Value} {op : Name} (hh : handler.Clear S D L)
    (hc : handler.clause? op = some c) : c.Clear S D L := by
  cases handler <;> simp only [Value.clause?, reduceCtorEq] at hc
  cases hh with
  | record hfs => exact hfs _ (mem_of_lookup hc)

end Value.Clear

/-- A `return` carries a clear value. -/
def Jump.Clear (S : Site) (D : Decls) (L : List Name) : Jump → Prop
  | .ret v => v.Clear S D L
  | _ => True

/-- Every value of a frame is clear. -/
def Frame.Clear (S : Site) (D : Decls) (L : List Name) (fr : Copy.Frame) : Prop :=
  ∀ xv ∈ fr, xv.2.Clear S D L

/-- Every value of a world's cells is clear, for a fact of which a `when` is no site. -/
def World.Clear (S : Site) (D : Decls) (L : List Name) (w : World) : Prop :=
  S.held = false → w.All (Value.Clear S D L)

/-- Every value of a state is clear. -/
def State.Clear (S : Site) (D : Decls) (L : List Name) (s : Copy.State) : Prop :=
  Frame.Clear S D L s.1 ∧ World.Clear S D L s.2

/-- What a call passes: a clear value, or a place. -/
def Passed.Clear (S : Site) (D : Decls) (L : List Name) : Passed → Prop
  | .value v | .moved _ v => v.Clear S D L
  | .place _ _ => True

namespace Frame.Clear

theorem nil : Frame.Clear S D L [] := fun _ h => nomatch h

theorem cons {fr : Copy.Frame} {x : Name} {v : Value} (hfr : Frame.Clear S D L fr)
    (hv : v.Clear S D L) : Frame.Clear S D L ((x, v) :: fr) := by
  intro xv h
  rcases List.mem_cons.1 h with rfl | h
  · exact hv
  · exact hfr xv h

theorem tail {fr : Copy.Frame} (hfr : Frame.Clear S D L fr) : Frame.Clear S D L fr.tail :=
  fun xv h => hfr xv (List.mem_of_mem_tail h)

theorem read {fr : Copy.Frame} (hfr : Frame.Clear S D L fr) {x : Name} {p : Path} {v : Value}
    (h : Copy.read fr x p = .ok v) : v.Clear S D L := by
  unfold Copy.read at h
  split at h
  · rename_i u hu
    exact Value.Clear.get (hfr (x, u) (mem_of_lookup hu)) h
  · cases h

theorem write {fr fr' : Copy.Frame} (hfr : Frame.Clear S D L fr) {x : Name} {p : Path}
    {w : Value} (hw : w.Clear S D L) (h : Copy.write fr x p w = .ok fr') :
    Frame.Clear S D L fr' := by
  unfold Copy.write at h
  split at h
  · rename_i u hu
    cases hs : u.set p w with
    | error e => simp [hs, Functor.map, Except.map] at h
    | ok u' =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      have hu' := Value.Clear.set (hfr (x, u) (mem_of_lookup hu)) hw hs
      intro xv hxv
      rcases mem_assocSet hxv with hxv | hxv
      · exact hfr xv hxv
      · exact hxv ▸ hu'
  · cases h

/-- Entering a call binds clear values: the captured ones, the arguments, and the
places it reads. -/
theorem enter {caller : Copy.Frame} (hc : Frame.Clear S D L caller) :
    ∀ {fr fr' : Copy.Frame} (params : List (Name × Passed)), Frame.Clear S D L fr →
      (∀ ya ∈ params, ya.2.Clear S D L) → Copy.enter caller fr params = .ok fr' →
      Frame.Clear S D L fr'
  | fr, fr', [], hfr, _, h => by cases h; exact hfr
  | fr, fr', (y, a) :: params, hfr, hps, h => by
    have ha := hps (y, a) List.mem_cons_self
    have hrest : ∀ ya ∈ params, ya.2.Clear S D L := fun ya h => hps ya (List.mem_cons_of_mem _ h)
    unfold Copy.enter at h
    rw [List.foldlM_cons] at h
    cases a with
    | value v | moved _ v => exact enter hc params (hfr.cons ha) hrest h
    | place x path =>
      cases hr : Copy.read caller x path with
      | error e => simp [hr, Functor.map, Except.map, bind, Except.bind] at h
      | ok v =>
        simp only [hr, Functor.map, Except.map, bind, Except.bind] at h
        exact enter hc params (hfr.cons (read hc hr)) hrest h

/-- Leaving a call writes clear values of the callee's frame back. -/
theorem leave {callee : Copy.Frame} (hce : Frame.Clear S D L callee) :
    ∀ {fr fr' : Copy.Frame} (params : List (Name × Passed)), Frame.Clear S D L fr →
      Copy.leave fr callee params = .ok fr' → Frame.Clear S D L fr'
  | fr, fr', [], hfr, h => by cases h; exact hfr
  | fr, fr', (y, a) :: params, hfr, h => by
    unfold Copy.leave at h
    rw [List.foldlM_cons] at h
    cases a with
    | value v | moved _ v => exact leave hce params hfr h
    | place x path =>
      simp only [bind, Except.bind] at h
      cases hr : Copy.read callee y [] with
      | error e => simp [hr] at h
      | ok v =>
        simp only [hr] at h
        cases hw : Copy.write fr x path v with
        | error e => simp [hw] at h
        | ok fr₁ =>
          simp only [hw] at h
          exact leave hce params (write hfr (read hce hr) hw) h

end Frame.Clear

end Stilt
