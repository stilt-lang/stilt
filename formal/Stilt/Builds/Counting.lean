import Stilt.Builds.Fuse

/-!
# Counted loops

The loop that `for` over a range or a list is: it counts from a start to a bound, one at a time.
It ends when its body sets neither (`counted_ends`), and over a list's indexes it runs its body on
each element, once and in order (`each_turns`).
-/

namespace Stilt

namespace Builds

/-- `a < b`, as 1 or 0. -/
def less : Prim where
  eval ns := .ok (if ns.getD 0 0 < ns.getD 1 0 then 1 else 0)
  total := true
  sound _ _ := ⟨_, rfl⟩

/-- `a +% b`. -/
def add : Prim where
  eval ns := .ok (ns.getD 0 0 + ns.getD 1 0)
  total := true
  sound _ _ := ⟨_, rfl⟩

/-- A turn of a loop that counts `i` up to `n`, and leaves to `k` once there. -/
def counted (i n t : Var) (k : Label) (body : Code) : Code :=
  .stmt (.prim t less [.var i, .var n] .proved) ;; .ite (.var t) .skip (.br k) ;; body ;;
    .stmt (.prim i add [.var i, .num 1] .proved)

theorem flat_stmt (st : Stmt) (s : VState) :
    flat (.stmt st) s = settle s (ByValue.step st s) := rfl

theorem counted_under {i n t : Var} {k : Label} {body : Code} {s : VState}
    (h : ByValue.num s i < ByValue.num s n) : flat (counted i n t k body) s =
      (flat body (ByValue.set s t (.num 1))).andThen fun s =>
        ⟨.next, ByValue.set s i (.num (ByValue.num s i + 1))⟩ := by
  have h₁ : ByValue.step (.prim t less [.var i, .var n] .proved) s =
      .ok (ByValue.set s t (.num 1)) := by
    simp only [ByValue.step, ByValue.nums, List.map_cons, List.map_nil, Atom.eval, less,
      List.getD_cons_zero, List.getD_cons_succ, h, ite_true]
  have h₂ : ByValue.machine.test (.var t) (ByValue.set s t (.num 1)) = true := by
    change ((look (put s.vars t (Val.num 1)) t).toNum != 0) = true
    rw [look_put_same]; rfl
  have e₁ : flat (.stmt (.prim t less [.var i, .var n] .proved)) s =
      ⟨.next, ByValue.set s t (.num 1)⟩ := by
    rw [flat_stmt, h₁]; rfl
  have e₂ : flat (.ite (.var t) .skip (.br k)) (ByValue.set s t (.num 1)) =
      ⟨.next, ByValue.set s t (.num 1)⟩ := by
    simp only [flat, Machine.exec, h₂, ite_true]
  unfold counted
  rw [flat_seq, e₁, Out.andThen_next rfl, flat_seq, e₂, Out.andThen_next rfl, flat_seq]
  rfl

theorem counted_over {i n t : Var} {k : Label} {body : Code} {s : VState}
    (h : ¬ ByValue.num s i < ByValue.num s n) :
    flat (counted i n t k body) s = ⟨.leave k, ByValue.set s t (.num 0)⟩ := by
  have h₁ : ByValue.step (.prim t less [.var i, .var n] .proved) s =
      .ok (ByValue.set s t (.num 0)) := by
    simp only [ByValue.step, ByValue.nums, List.map_cons, List.map_nil, Atom.eval, less,
      List.getD_cons_zero, List.getD_cons_succ, h, ite_false]
  have h₂ : ByValue.machine.test (.var t) (ByValue.set s t (.num 0)) = false := by
    change ((look (put s.vars t (Val.num 0)) t).toNum != 0) = false
    rw [look_put_same]; rfl
  have e₁ : flat (.stmt (.prim t less [.var i, .var n] .proved)) s =
      ⟨.next, ByValue.set s t (.num 0)⟩ := by
    rw [flat_stmt, h₁]; rfl
  have e₂ : flat (.ite (.var t) .skip (.br k)) (ByValue.set s t (.num 0)) =
      ⟨.leave k, ByValue.set s t (.num 0)⟩ := by
    simp only [flat, Machine.exec, h₂]
    rfl
  unfold counted
  rw [flat_seq, e₁, Out.andThen_next rfl, flat_seq, e₂, Out.andThen_stop (by simp)]

/-- A counter below its bound has room for one more. -/
theorem toInt_succ {i n : Int64} (h : i < n) : (i + 1).toInt = i.toInt + 1 := by
  have h₁ := Int64.lt_iff_toInt_lt.1 h
  have h₂ := Int64.toInt_lt n
  have h₃ := Int64.le_toInt i
  rw [Int64.toInt_add]
  have : (1 : Int64).toInt = 1 := by decide
  rw [this]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Whether a loop whose turn is `gp` ends, from any state. -/
def Halts (gp : VState → Out VState) : Prop := ∀ s, ∃ n, (iter gp n s).how ≠ .more

/-- **A counted loop ends**, when its body sets neither its counter nor its bound. -/
theorem counted_ends {i n t : Var} {k : Label} {body : Code} (hf : body.Flat) (hi : i ∉ body.defs)
    (hn : n ∉ body.defs) (hti : t ≠ i) (htn : t ≠ n) (hin : i ≠ n) :
    Halts (flat (counted i n t k body)) := by
  suffices H : ∀ (m : Nat) (s : VState),
      ((ByValue.num s n).toInt - (ByValue.num s i).toInt).toNat = m →
      ∃ k', (iter (flat (counted i n t k body)) k' s).how ≠ .more from fun s => H _ s rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hm
    by_cases h : ByValue.num s i < ByValue.num s n
    · have hs := flat_defs hf (ByValue.set s t (.num 1))
      have hset : ∀ x, x ≠ t → ByValue.num (ByValue.set s t (.num 1)) x = ByValue.num s x :=
        fun x hx => by simp only [ByValue.num, ByValue.set, look_put_ne _ _ hx]
      have ei : ByValue.num (flat body (ByValue.set s t (.num 1))).state i = ByValue.num s i :=
        (hs.symm.num hi).trans (hset i (Ne.symm hti))
      have en : ByValue.num (flat body (ByValue.set s t (.num 1))).state n = ByValue.num s n :=
        (hs.symm.num hn).trans (hset n (Ne.symm htn))
      by_cases hb : (flat body (ByValue.set s t (.num 1))).how = .next
      · have hlt := Int64.lt_iff_toInt_lt.1 h
        obtain ⟨k', hk'⟩ := ih _ (by
          rw [← hm]
          exact (Int.toNat_lt_toNat (by omega)).2 (by
            have := toInt_succ h
            omega : (ByValue.num s n).toInt - (ByValue.num s i + 1).toInt <
              (ByValue.num s n).toInt - (ByValue.num s i).toInt))
          (ByValue.set (flat body (ByValue.set s t (.num 1))).state i
            (.num (ByValue.num (flat body (ByValue.set s t (.num 1))).state i + 1))) (by
          have e₁ : ByValue.num (ByValue.set (flat body (ByValue.set s t (.num 1))).state i
              (.num (ByValue.num (flat body (ByValue.set s t (.num 1))).state i + 1))) n =
              ByValue.num s n := by
            rw [← en]; simp only [ByValue.num, ByValue.set, look_put_ne _ _ (Ne.symm hin)]
          have e₂ : ByValue.num (ByValue.set (flat body (ByValue.set s t (.num 1))).state i
              (.num (ByValue.num (flat body (ByValue.set s t (.num 1))).state i + 1))) i =
              ByValue.num s i + 1 := by
            rw [← ei]; simp only [ByValue.num, ByValue.set, look_put_same, Val.toNum]
          rw [e₁, e₂])
        refine ⟨k' + 1, ?_⟩
        rw [iter, counted_under h, Out.andThen_next hb, Out.andThen_next rfl]
        exact hk'
      · refine ⟨1, ?_⟩
        rw [iter, counted_under h, Out.andThen_stop hb, Out.andThen_stop hb]
        have := flat_how hf (ByValue.set s t (.num 1))
        intro he
        rw [he] at this
        exact this
    · refine ⟨1, ?_⟩
      rw [iter, counted_over h, Out.andThen_stop (by simp)]
      simp

/-- Runs `turn` on each element of `l`, in `y`, by its index. -/
def each (l y i n t : Var) (k : Label) (turn : Code) : Code :=
  .stmt (.extent n l) ;; .stmt (.set i (.num 0)) ;;
    .block k (.loop (counted i n t k (.stmt (.get y l [.var i] .proved) ;; turn)))

/-- The variables that serve the reading of a list alone, which nothing else reads or sets. -/
structure Private (l y i n t : Var) (turn : Code) : Prop where
  distinct : [l, y, i, n, t].Nodup
  reads : ∀ x ∈ [l, i, n, t], x ∉ turn.uses
  sets : ∀ x ∈ [l, i, n, t], x ∉ turn.defs

/-- What the loop over a list's indexes does beside the run on its elements: it leaves to `k`
where the run goes on past the last, and stops where the run stops. -/
def Ran (k : Label) (D : List Var) (O Q : Out VState) : Prop :=
  O.how ≠ .more → (Q.how = .next → O.how = .leave k) ∧ (Q.how ≠ .next → O.how = Q.how) ∧
    Same D O.state Q.state

theorem slot?_nat {k len : Nat} (h : k < len) (hl : len < 2 ^ 63) :
    slot? (.ofNat k) len = some k := by
  unfold slot?
  rw [Int64.toInt_ofNat_of_lt (by omega), ite_eq_left (by omega)]
  simp

theorem each_loop {l y i n t : Var} {k : Label} {turn : Code} (hf : turn.Flat)
    (hp : Private l y i n t turn) {vs : List Val} (hlen : vs.length < 2 ^ 63) (ws : List Val) :
    ∀ (pre : List Val) (s q : VState) (m : Nat), vs = pre ++ ws → look s.vars l = .list vs →
      ByValue.num s i = .ofNat pre.length → ByValue.num s n = .ofNat vs.length →
      Same [i, n, t] s q →
      let O := iter (flat (counted i n t k (.stmt (.get y l [.var i] .proved) ;; turn))) m s
      Ran k [i, n, t] O (turns y turn ws q) ∧ (ws.length < m → O.how ≠ .more) := by
  have hd := hp.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hly, hli, hln, hlt⟩, ⟨hyi, hyn, hyt⟩, ⟨hin, hit⟩, hnt, _⟩ := hd
  induction ws with
  | nil =>
    intro pre s q m hvs hl hi hn hs
    have hge : ¬ ByValue.num s i < ByValue.num s n := by
      rw [hi, hn, hvs, List.append_nil]; exact Int64.lt_irrefl
    cases m with
    | zero => exact ⟨fun h => absurd rfl h, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m =>
      have hO : iter (flat (counted i n t k (.stmt (.get y l [.var i] .proved) ;; turn)))
          (m + 1) s = ⟨.leave k, ByValue.set s t (.num 0)⟩ := by
        rw [iter, counted_over hge, Out.andThen_stop (by simp)]
      dsimp only
      rw [hO]
      exact ⟨fun _ => ⟨fun _ => rfl, fun h => absurd rfl h, hs.set_left (by simp) _⟩,
        fun _ => by simp⟩
  | cons w ws ih =>
    intro pre s q m hvs hl hi hn hs
    have hkl : pre.length < vs.length := by rw [hvs]; simp
    have hlt' : ByValue.num s i < ByValue.num s n := by
      rw [hi, hn, Int64.lt_iff_toInt_lt, Int64.toInt_ofNat_of_lt (by omega),
        Int64.toInt_ofNat_of_lt (by omega)]
      omega
    cases m with
    | zero => exact ⟨fun h => absurd rfl h, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m =>
      have hget : flat (.stmt (.get y l [.var i] .proved)) (ByValue.set s t (.num 1)) =
          ⟨.next, ByValue.set (ByValue.set s t (.num 1)) y w⟩ := by
        rw [flat_stmt]
        have hi' : ByValue.nums (ByValue.set s t (.num 1)) [.var i] = [.ofNat pre.length] := by
          simp only [ByValue.nums, List.map_cons, List.map_nil, Atom.eval, ByValue.num,
            ByValue.set, look_put_ne _ _ hit]
          exact congrArg (fun x => [x]) hi
        have hl' : look (ByValue.set s t (.num 1)).vars l = .list vs := by
          rw [ByValue.set, look_put_ne _ _ hlt]; exact hl
        simp only [ByValue.step, hi', hl', Val.look, Val.items, slot?_nat hkl hlen]
        have : vs.getD pre.length default = w := by
          rw [hvs]; simp [List.getD_eq_getElem?_getD]
        rw [this]; rfl
      have hstep : flat (.stmt (.get y l [.var i] .proved) ;; turn) (ByValue.set s t (.num 1)) =
          flat turn (ByValue.set (ByValue.set s t (.num 1)) y w) := by
        rw [flat_seq, hget, Out.andThen_next rfl]
      have hsame : Same [i, n, t] (ByValue.set (ByValue.set s t (.num 1)) y w)
          (ByValue.set q y w) := (hs.set_left (by simp) _).set y w
      obtain ⟨hh, hst⟩ :=
        flat_same hf (fun x hx h => hp.reads x (List.mem_cons_of_mem _ h) hx) hsame
      simp only [iter, counted_under hlt', hstep, turns]
      by_cases hb : (flat turn (ByValue.set q y w)).how = .next
      · rw [Out.andThen_next (hh.trans hb), Out.andThen_next rfl, Out.andThen_next hb]
        have hdefs := flat_defs hf (ByValue.set (ByValue.set s t (.num 1)) y w)
        generalize flat turn (ByValue.set (ByValue.set s t (.num 1)) y w) = r at *
        have hkeep : ∀ x ∈ [l, i, n], look r.state.vars x = look s.vars x := fun x hx => by
          have hx' : x ∈ [l, i, n, t] := by simp at hx ⊢; grind
          rw [← hdefs.2 x (hp.sets x hx')]
          simp only [ByValue.set]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [look_put_ne _ _ (by rcases hx with rfl | rfl | rfl <;> grind),
            look_put_ne _ _ (by rcases hx with rfl | rfl | rfl <;> grind)]
        have hi' : ByValue.num r.state i = .ofNat pre.length := by
          rw [← hi]; exact congrArg Val.toNum (hkeep i (by simp))
        have := ih (pre ++ [w]) (ByValue.set r.state i (.num (ByValue.num r.state i + 1)))
          (flat turn (ByValue.set q y w)).state m (by rw [hvs, List.append_assoc]; rfl)
          (by rw [ByValue.set, look_put_ne _ _ hli, hkeep l (by simp)]; exact hl)
          (by
            simp only [ByValue.num, ByValue.set, look_put_same]
            change ByValue.num r.state i + 1 = _
            rw [hi', List.length_append, List.length_singleton, Int64.ofNat_add]; rfl)
          (by
            simp only [ByValue.num, ByValue.set, look_put_ne _ _ (Ne.symm hin)]
            rw [hkeep n (by simp)]; exact hn)
          (hst.set_left (by simp) _)
        exact ⟨this.1, fun h => this.2 (by simpa using h)⟩
      · have hb' : (flat turn (ByValue.set (ByValue.set s t (.num 1)) y w)).how ≠ .next := by
          rw [hh]; exact hb
        rw [Out.andThen_stop hb', Out.andThen_stop hb', Out.andThen_stop hb]
        refine ⟨fun _ => ⟨fun h => absurd h hb, fun _ => hh, hst⟩, fun _ => ?_⟩
        intro he
        have := flat_how hf (ByValue.set (ByValue.set s t (.num 1)) y w)
        rw [he] at this
        exact this

end Builds

end Stilt
