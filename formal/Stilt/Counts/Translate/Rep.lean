import Stilt.Counts.Translate.Code
import Stilt.Coverage.Bits

/-!
# What the registers hold for the calculus's variables

`Rep D τ v w`: the machine's value `w` stands for the calculus's `v` of the type `τ`. `Env D R ρ Γ`:
the registers `R` hold, at the slots of `Γ`, what the frame `ρ` holds under the same names, at the
slots' types. `EnvBut X` leaves out the slots of `X`, those of the `inout` arguments while a call
has them.
-/

namespace Stilt

namespace Counts

namespace Translate

open Builds (look put)

/-- The machine's value for a value of a type of the calculus. An integer is the word that wraps to
it, and a string an object of its bytes. A tuple is a record. -/
inductive Rep (D : Decls) : Ty → Value → Val → Prop
  | int {k : IntTy} {n : Int} (h : k.Contains n) : Rep D (.int k) (.int n) (.num (.ofInt n))
  | str (s : String) : Rep D .str (.str s) (Tree.node (bytes s)).val
  | bool (b : Bool) : Rep D .bool (.bool b) (.num (if b then 1 else 0))
  | unit : Rep D .unit .unit (.num 0)
  | list {τ : Ty} {vs : List Value} {ws : List Val} (hl : vs.length = ws.length)
      (h : ∀ (i : Nat) v w, vs[i]? = some v → ws[i]? = some w → Rep D τ v w) :
      Rep D (.list τ) (.list vs) (.node ws)
  | record {σ : Ty} {R : Name} {ts : List (Name × Ty)} {fs : List (Name × Value)} {ws : List Val}
      (hd : fieldsOf D σ = some (R, ts)) (hn : fs.map (·.1) = ts.map (·.1))
      (hl : fs.length = ws.length)
      (h : ∀ (i : Nat) τ v w, (ts.map (·.2))[i]? = some τ → (fs.map (·.2))[i]? = some v →
        ws[i]? = some w → Rep D τ v w) :
      Rep D σ (.record R fs) (.node ws)
  | variant {T C : Name} {args τs : List Ty} {k : Nat} {vs : List Value} {ws : List Val}
      (hc : ctorAt D (.variant T args) C = some (k, τs)) (hτ : vs.length = τs.length)
      (hl : vs.length = ws.length)
      (h : ∀ (i : Nat) τ v w, τs[i]? = some τ → vs[i]? = some v → ws[i]? = some w → Rep D τ v w) :
      Rep D (.variant T args) (.variant T C vs) (.node (.num (.ofNat k) :: ws))

theorem contains_toInt (n : Int64) : IntTy.i64.Contains n.toInt := by
  have h₁ : IntTy.i64.min = -2 ^ 63 := by decide
  have h₂ : IntTy.i64.max = 2 ^ 63 - 1 := by decide
  exact ⟨by rw [h₁]; exact n.le_toInt, by rw [h₂]; have := n.toInt_lt; omega⟩

/-- A word of the machine is an `i64`. -/
theorem Rep.int64 {D : Decls} (n : Int64) : Rep D .i64 (.int n.toInt) (.num n) := by
  have := Rep.int (D := D) (contains_toInt n)
  rwa [Int64.ofInt_toInt] at this

/-- An integer is read back from its word, at its type. -/
theorem wrap_ofInt {k : IntTy} {n : Int} (h : k.Contains n) :
    k.wrap (Int64.ofInt n).toInt = n := by
  refine Coverage.wrap_iff.2 ⟨h, ?_⟩
  have h₁ : (2 : Int) ^ k.bits ∣ (Int64.size : Int) := by cases k <;> decide
  rw [Int64.toInt_ofInt, ← Int.neg_sub]
  exact Int.dvd_neg.2 (Int.dvd_trans h₁ Int.dvd_bmod_sub_self)

theorem ofInt_inj {k : IntTy} {n m : Int} (hn : k.Contains n) (hm : k.Contains m) :
    Int64.ofInt n = Int64.ofInt m ↔ n = m :=
  ⟨fun h => by rw [← wrap_ofInt hn, h, wrap_ofInt hm], fun h => by rw [h]⟩

/-- The registers hold what the frame does, but at the slots of `X`. -/
inductive EnvBut (D : Decls) (X : List Nat) (R : List Val) :
    List (Name × Value) → Slots → Prop
  | nil : EnvBut D X R [] []
  | cons {x : Name} {v : Value} {p : Slot} {ρ : List (Name × Value)} {Γ : Slots}
      (h : p.reg ∈ X ∨ Rep D p.type v (look R p.reg)) (t : EnvBut D X R ρ Γ) :
      EnvBut D X R ((x, v) :: ρ) ((x, p) :: Γ)

/-- The registers hold what the frame does. -/
abbrev Env (D : Decls) := EnvBut D []

variable {D : Decls} {X : List Nat} {R R' : List Val} {ρ : List (Name × Value)} {Γ : Slots}
  {x : Name} {v : Value} {p : Slot} {w : Val}

theorem mem_of_lookup' : ∀ {Γ : Slots}, Γ.lookup x = some p → (x, p) ∈ Γ
  | (y, q) :: Γ, h => by
    by_cases he : x = y
    · subst he; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h
      exact List.mem_cons_self
    · rw [lookup_cons_ne he] at h; exact List.mem_cons_of_mem _ (mem_of_lookup' h)

/-- A variable's slot holds its value. -/
theorem EnvBut.lookup (e : EnvBut D X R ρ Γ) (h : Γ.lookup x = some p) :
    ∃ v, ρ.lookup x = some v ∧ (p.reg ∈ X ∨ Rep D p.type v (look R p.reg)) := by
  induction e with
  | nil => cases h
  | @cons y v q ρ Γ hv _ ih =>
    by_cases he : x = y
    · subst he
      simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h
      exact ⟨v, by simp, hv⟩
    · rw [lookup_cons_ne he] at h ⊢; exact ih h

theorem Env.lookup (e : Env D R ρ Γ) (h : Γ.lookup x = some p) :
    ∃ v, ρ.lookup x = some v ∧ Rep D p.type v (look R p.reg) := by
  obtain ⟨v, h₁, h₂ | h₂⟩ := EnvBut.lookup e h
  · cases h₂
  · exact ⟨v, h₁, h₂⟩

/-- Registers that hold the same at the slots stand for the same frame. -/
theorem EnvBut.same (e : EnvBut D X R ρ Γ)
    (h : ∀ q ∈ Γ, q.2.reg ∉ X → look R' q.2.reg = look R q.2.reg) : EnvBut D X R' ρ Γ := by
  induction e with
  | nil => exact .nil
  | @cons y v q ρ Γ hv _ ih =>
    refine .cons ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    by_cases hx : q.reg ∈ X
    · exact .inl hx
    · exact .inr (by rw [h (y, q) List.mem_cons_self hx]; exact hv.resolve_left hx)

/-- More slots may be left out. -/
theorem EnvBut.more {Y : List Nat} (e : EnvBut D X R ρ Γ) (h : ∀ q ∈ X, q ∈ Y) :
    EnvBut D Y R ρ Γ := by
  induction e with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.imp (h _) id) ih

theorem lookup_none_of_not_mem : ∀ {Γ : Slots}, (∀ q ∈ Γ, q.1 ≠ x) → Γ.lookup x = none
  | [], _ => rfl
  | (y, q) :: Γ, h => by
    rw [lookup_cons_ne fun he => h (y, q) List.mem_cons_self he.symm]
    exact lookup_none_of_not_mem fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **An assignment** gives a variable's slot its new value. -/
theorem EnvBut.assign (e : EnvBut D (p.reg :: X) R ρ Γ) (hn : (Γ.map (·.2.reg)).Nodup)
    (h : Γ.lookup x = some p) (hv : Rep D p.type v (look R p.reg)) :
    EnvBut D X R (assocSet ρ x v) Γ := by
  induction e with
  | nil => cases h
  | @cons y u q ρ Γ hu t ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases he : x = y
    · subst he
      simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h
      simp only [assocSet, ite_true]
      refine .cons (.inr hv) ?_
      clear ih hu
      induction t with
      | nil => exact .nil
      | @cons z u' q' ρ' Γ' hu' _ ih' =>
        simp only [List.map_cons, List.mem_cons, not_or, List.nodup_cons] at hn
        refine .cons (hu'.imp (fun hm => ?_) id) (ih' ⟨hn.1.2, hn.2.2⟩)
        exact (List.mem_cons.1 hm).resolve_left fun he => hn.1.1 he.symm
    · rw [lookup_cons_ne he] at h
      simp only [assocSet, he, ite_false]
      refine .cons (hu.imp (fun hm => ?_) id) (ih hn.2 h)
      refine (List.mem_cons.1 hm).resolve_left fun hq => hn.1 ?_
      exact hq ▸ List.mem_map.2 ⟨_, mem_of_lookup' h, rfl⟩

theorem Env.assign (e : Env D R ρ Γ) (hn : (Γ.map (·.2.reg)).Nodup) (h : Γ.lookup x = some p)
    (hs : ∀ q ∈ Γ, q.2.reg ≠ p.reg → look R' q.2.reg = look R q.2.reg)
    (hv : Rep D p.type v (look R' p.reg)) : Env D R' (assocSet ρ x v) Γ :=
  EnvBut.assign ((EnvBut.more e (Y := [p.reg]) (by simp)).same fun q hq hm =>
    hs q hq (by simpa using hm)) hn h hv

/-! ## Slots -/

/-- The slots are distinct, and under the next free register, as the function's `inout` parameters
are. -/
structure Below (outs : List Nat) (Γ : Slots) (r : Nat) : Prop where
  nodup : (Γ.map (·.2.reg)).Nodup
  lt : ∀ q ∈ Γ, q.2.reg < r
  outs : ∀ q ∈ outs, q < r

theorem Below.next {outs : List Nat} {r : Nat} (h : Below outs Γ r) : Below outs Γ (r + 1) :=
  ⟨h.nodup, fun q hq => Nat.lt_succ_of_lt (h.lt q hq), fun q hq => Nat.lt_succ_of_lt (h.outs q hq)⟩

theorem Below.bind {outs : List Nat} {r : Nat} (h : Below outs Γ r) (x : Name) (τ : Ty) :
    Below outs ((x, ⟨r, τ⟩) :: Γ) (r + 1) where
  nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    have := h.lt q hq; omega
  lt q hq := by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.lt q hq)
  outs q hq := Nat.lt_succ_of_lt (h.outs q hq)

/-- The registers under `r` that are no variable's are as they were. -/
def Keeps (Γ : Slots) (r : Nat) (R R' : List Val) : Prop :=
  ∀ y < r, (∀ q ∈ Γ, q.2.reg ≠ y) → look R' y = look R y

theorem Keeps.trans {R'' : List Val} {r r' : Nat} (h : Keeps Γ r R R') (h' : Keeps Γ r' R' R'')
    (hr : r ≤ r') : Keeps Γ r R R'' :=
  fun y hy hn => (h' y (Nat.lt_of_lt_of_le hy hr) hn).trans (h y hy hn)

theorem Keeps.refl {r : Nat} : Keeps Γ r R R := fun _ _ _ => rfl

/-- A register from `r` on is free: setting it changes nothing under it. -/
theorem Keeps.put {r y : Nat} (hy : r ≤ y) (w : Val) : Keeps Γ r R (put R y w) :=
  fun _ hz _ => Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hz hy))

theorem EnvBut.put {outs : List Nat} {r y : Nat} (e : EnvBut D X R ρ Γ) (hb : Below outs Γ r)
    (hy : r ≤ y) (w : Val) : EnvBut D X (put R y w) ρ Γ :=
  e.same fun q hq _ => Builds.look_put_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hb.lt q hq) hy))

end Translate

end Counts

end Stilt
