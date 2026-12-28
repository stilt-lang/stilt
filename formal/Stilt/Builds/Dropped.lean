import Stilt.Builds.ByValue

/-!
# Checks that a build drops

A release build drops the checks that verification proves can't fail, and keeps every other
(builds.dropped-checks). `L` says which places hold a check that it drops. `dropped_checks`: when
no run fails such a check, the build and the program are the same run. A check whose failure a run
meets is another matter: `dropped_check_faults`.
-/

namespace Stilt

namespace Builds

/-- A check, but where `L` holds its place. -/
def Check.drop (L : Loc → Bool) : Check → Check
  | .checked loc => if L loc then .proved else .checked loc
  | .proved => .proved

/-- A statement without the check that `L` drops. -/
def Stmt.drop (L : Loc → Bool) : Stmt → Stmt
  | .prim d p args chk => .prim d p args (chk.drop L)
  | .len d x path chk => .len d x path (chk.drop L)
  | .read d x path chk => .read d x path (chk.drop L)
  | .get d x path chk => .get d x path (chk.drop L)
  | .refill d x path chk => .refill d x path (chk.drop L)
  | .store x path a chk skip => .store x path a (chk.drop L) skip
  | .push x path a chk skip => .push x path a (chk.drop L) skip
  | st => st

/-- Code without the checks that `L` drops. -/
def Code.drop (L : Loc → Bool) : Code → Code
  | .stmt st => .stmt (st.drop L)
  | .seq a b => .seq (a.drop L) (b.drop L)
  | .ite c a b => .ite c (a.drop L) (b.drop L)
  | .block k c => .block k (c.drop L)
  | .loop c => .loop (c.drop L)
  | c => c

/-- A program without the checks that `L` drops. -/
def Prog.drop (L : Loc → Bool) (prog : Prog) : Prog :=
  prog.map fun g => { g with body := g.body.drop L }

variable {L : Loc → Bool}

/-- A stop at a check that `L` drops. -/
def Stop.At (L : Loc → Bool) (e : Stop) : Prop := ∃ loc k, L loc = true ∧ e = .panic loc k

theorem Check.stop_drop (chk : Check) (k : Kind) :
    (chk.drop L).stop k = chk.stop k ∨ (chk.stop k).At L := by
  cases chk with
  | proved => exact .inl rfl
  | checked loc =>
    cases h : L loc with
    | true => exact .inr ⟨loc, k, h, rfl⟩
    | false => exact .inl (by simp [Check.drop, h])

/-- Two results are one, or the second stops at a check that `L` drops. -/
def SameBut (L : Loc → Bool) {α : Type} (r r' : Except Stop α) : Prop :=
  r = r' ∨ ∃ e, r' = .error e ∧ e.At L

theorem look_drop (chk : Check) (is : List Int64) (v : Val) :
    SameBut L (Val.look (chk.drop L) is v) (Val.look chk is v) := by
  induction is generalizing v with
  | nil => exact .inl rfl
  | cons i is ih =>
    simp only [Val.look]
    split
    · exact ih _
    · exact (chk.stop_drop .index).imp (congrArg _) fun h => ⟨_, rfl, h⟩

theorem modify_drop (chk : Check) (leaf : Val → Except Stop Val) (is : List Int64) (v : Val) :
    SameBut L (Val.modify (chk.drop L) leaf is v) (Val.modify chk leaf is v) := by
  induction is generalizing v with
  | nil => exact .inl rfl
  | cons i is ih =>
    simp only [Val.modify]
    split
    · rename_i k _
      rcases ih (v.items.getD k default) with h | ⟨e, h, he⟩
      · exact .inl (by rw [h])
      · exact .inr ⟨e, by rw [h], he⟩
    · exact (chk.stop_drop .index).imp (congrArg _) fun h => ⟨_, rfl, h⟩

theorem change_drop (s : VState) (x : Var) (is : List Int64) (chk : Check)
    (leaf : Val → Except Stop Val) :
    SameBut L (ByValue.change s x is (chk.drop L) leaf) (ByValue.change s x is chk leaf) := by
  simp only [ByValue.change]
  rcases modify_drop (L := L) chk leaf is (look s.vars x) with h | ⟨e, h, he⟩
  · exact .inl (by rw [h])
  · exact .inr ⟨e, by rw [h], he⟩

/-- **A statement without its check does what it does with it**, or its check would have failed. -/
theorem step_drop (st : Stmt) (s : VState) :
    SameBut L (ByValue.step (st.drop L) s) (ByValue.step st s) := by
  have hlook : ∀ (x : Var) (path : List Atom) (chk : Check) (f : Val → VState),
      SameBut L (match Val.look (chk.drop L) (ByValue.nums s path) (look s.vars x) with
          | .ok v => .ok (f v) | .error e => .error e)
        (match Val.look chk (ByValue.nums s path) (look s.vars x) with
          | .ok v => .ok (f v) | .error e => .error e) := by
    intro x path chk f
    rcases look_drop (L := L) chk (ByValue.nums s path) (look s.vars x) with h | ⟨e, h, he⟩
    · exact .inl (by rw [h])
    · exact .inr ⟨e, by rw [h], he⟩
  cases st with
  | prim d p args chk =>
    simp only [Stmt.drop, ByValue.step]
    cases p.eval (ByValue.nums s args) with
    | ok n => exact .inl rfl
    | error k => exact (chk.stop_drop k).imp (congrArg _) fun h => ⟨_, rfl, h⟩
  | len d x path chk =>
    exact hlook x path chk fun v => ByValue.set s d (.num (.ofNat v.items.length))
  | read d x path chk => exact hlook x path chk fun v => ByValue.set s d (.num v.toNum)
  | get d x path chk | refill d x path chk => exact hlook x path chk fun v => ByValue.set s d v
  | store x path a chk skip => exact change_drop _ x _ chk _
  | push x path a chk skip => exact change_drop _ x _ chk _
  | _ => exact .inl rfl

/-! ## Runs -/

/-- Two runs are one, or the second panics at a check that `L` drops. -/
def SameRun (L : Loc → Bool) (o o' : Out VState) : Prop :=
  o = o' ∨ ∃ loc k, L loc = true ∧ o'.how = .panic loc k

theorem SameBut.settle {s : VState} {r r' : Except Stop VState} (h : SameBut L r r') :
    SameRun L (Builds.settle s r) (Builds.settle s r') := by
  rcases h with rfl | ⟨e, rfl, loc, k, hl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨loc, k, hl, rfl⟩

theorem SameRun.andThen {o o' : Out VState} {f f' : VState → Out VState} (h : SameRun L o o')
    (hf : ∀ s, SameRun L (f s) (f' s)) : SameRun L (o.andThen f) (o'.andThen f') := by
  rcases h with rfl | ⟨loc, k, hl, h⟩
  · unfold Out.andThen
    split
    · exact hf _
    · exact .inl rfl
  · exact .inr ⟨loc, k, hl, by unfold Out.andThen; rw [h]; exact h⟩

theorem SameRun.iter {f f' : VState → Out VState} (hf : ∀ s, SameRun L (f s) (f' s)) (n : Nat) :
    ∀ s, SameRun L (Builds.iter f n s) (Builds.iter f' n s) := by
  induction n with
  | zero => exact fun s => .inl rfl
  | succ n ih => exact fun s => (hf s).andThen ih

abbrev Calls := Nat → List Var → List Opd → VState → Out VState

theorem exec_drop {call call' : Calls} (hc : ∀ f refs args s,
      SameRun L (call f refs args s) (call' f refs args s)) (n : Nat) (c : Code) :
    ∀ s, SameRun L (ByValue.machine.exec call n (c.drop L) s)
      (ByValue.machine.exec call' n c s) := by
  induction c with
  | skip | br k => exact fun s => .inl rfl
  | stmt st => exact fun s => (step_drop st s).settle
  | seq a b iha ihb => exact fun s => (iha s).andThen ihb
  | ite c a b iha ihb =>
    intro s
    simp only [Code.drop, Machine.exec]
    split
    · exact iha s
    · exact ihb s
  | block k c ih =>
    intro s
    simp only [Code.drop, Machine.exec]
    rcases ih s with h | ⟨loc, j, hl, h⟩
    · exact .inl (by rw [h])
    · exact .inr ⟨loc, j, hl, by unfold Out.leaving; rw [h]; exact h⟩
  | loop c ih => exact fun s => SameRun.iter ih n s
  | call f refs args => exact fun s => hc f refs args s

theorem run_drop (prog : Prog) (n : Nat) (c : Code) : ∀ s,
    SameRun L (ByValue.machine.run (prog.drop L) n (c.drop L) s)
      (ByValue.machine.run prog n c s) := by
  induction n generalizing c with
  | zero => exact exec_drop (fun _ _ _ _ => .inl rfl) 0 c
  | succ n ih =>
    refine exec_drop (fun f refs args s => ?_) (n + 1) c
    unfold Machine.callWith
    rw [Prog.drop, List.getElem?_map]
    cases prog[f]? with
    | none => exact .inl rfl
    | some g =>
      -- A call starts and ends alike, since its checks are in its body.
      simp only [Option.map_some]
      have he : ByValue.machine.enter { g with body := g.body.drop L } refs args s =
          ByValue.machine.enter g refs args s := rfl
      rw [he]
      cases ByValue.machine.enter g refs args s with
      | error e => exact .inl rfl
      | ok ce =>
        obtain ⟨caller, callee⟩ := ce
        rcases ih g.body callee with h | ⟨loc, k, hl, h⟩
        · exact .inl (by simp only [Prog.drop] at h; simp only [h]; rfl)
        · exact .inr ⟨loc, k, hl, by simp only [h]⟩

/-- **Dropping checks that can't fail changes nothing**: a run that panics at none of the places
whose checks the build drops is the build's run, with the same end, output and values, for any
number of turns. A check that the build keeps panics where it did. -/
theorem dropped_checks {prog : Prog} {n : Nat} {c : Code} {s : VState}
    (h : ∀ loc k, L loc = true → (ByValue.machine.run prog n c s).how ≠ .panic loc k) :
    ByValue.machine.run (prog.drop L) n (c.drop L) s = ByValue.machine.run prog n c s :=
  (run_drop prog n c s).resolve_right fun ⟨loc, k, hl, he⟩ => h loc k hl he

/-- A check that fails can't be dropped: the operation is then one that no proof covers. -/
theorem dropped_check_faults : ∃ (st : Stmt) (s : VState),
    ByValue.step st s = .error (.panic 7 .index) ∧
      ByValue.step (st.drop fun _ => true) s = .error .fault :=
  ⟨.read 1 0 [.num 0] (.checked 7), ⟨[.list []], {}⟩, rfl, rfl⟩

end Builds

end Stilt
