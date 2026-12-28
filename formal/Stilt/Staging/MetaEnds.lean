import Stilt.Staging.Meta

/-!
# A macro's run always ends, and ends one way

A run takes a step for each call and each turn of a loop, and it has a bounded number of them,
so it ends whatever its code is: `eval_ends`, for typed code and for code that isn't, recursion
and all (macros.step-limits). And `eval_fuel` says that how it ends and how many steps it took
depend on its code, its parts and its limits only. An implementation that counts the steps of
macros.step-limits therefore agrees with every other on whether a use expands, and to what
(macros.running).
-/

namespace Stilt.Staging.Meta

variable {α β : Type}

/-! ## Fuel only decides whether the evaluator sees the end -/

/-- Each result of `m` is the result of `m'`. -/
def Run.Le (m m' : Run α) : Prop := ∀ n r, m n = some r → m' n = some r

theorem Run.Le.refl (m : Run α) : m.Le m := fun _ _ h => h

theorem Run.Le.bind {m m' : Run α} {f f' : α → Run β} (hm : m.Le m') (hf : ∀ a, (f a).Le (f' a)) :
    (m >>= f).Le (m' >>= f') := by
  intro n r h
  change Run.bind m f n = _ at h
  change Run.bind m' f' n = _
  unfold Run.bind at h ⊢
  cases hn : m n with
  | none => rw [hn] at h; cases h
  | some p =>
    rw [hn] at h
    rw [hm n p hn]
    obtain ⟨e, n'⟩ := p
    cases e with
    | val a => exact hf a _ _ h
    | _ => exact h

theorem Run.Le.step {m m' : Run α} (h : m.Le m') : m.step.Le m'.step := by
  intro n r hr
  cases n with
  | zero => exact hr
  | succ n => exact h n r hr

theorem evalAll_le {ev ev' : Term → Run Val} (h : ∀ t, (ev t).Le (ev' t)) :
    ∀ ts, (evalAll ev ts).Le (evalAll ev' ts)
  | [] => .refl _
  | t :: ts => .bind (h t) fun _ => .bind (evalAll_le h ts) fun _ => .refl _

theorem turns_le {body body' : Val → Val → Run Val} (h : ∀ a v, (body a v).Le (body' a v)) :
    ∀ vs a, (turns body a vs).Le (turns body' a vs)
  | [], _ => .refl _
  | v :: vs, a => .step (.bind (h a v) fun a' => turns_le h vs a')

/-- With more fuel, a run that ended ends as it did, having taken as many steps. -/
theorem eval_mono {fns : List Fn} {k : Nat} : ∀ {fuel fuel' : Nat}, fuel ≤ fuel' → ∀ frames env t,
    (eval fns k fuel frames env t).Le (eval fns k fuel' frames env t)
  | 0, _, _, _, _, _ => fun _ _ h => by cases h
  | _ + 1, 0, h, _, _, _ => absurd h (by omega)
  | fuel + 1, fuel' + 1, h, frames, env, t => by
    have ih := @eval_mono fns k fuel fuel' (by omega)
    cases t with
    | var | int | bool | str => exact .refl _
    | list es => exact .bind (evalAll_le (ih _ _) es) fun _ => .refl _
    | letE x e b => exact .bind (ih _ _ e) fun _ => ih _ _ b
    | ite c a b =>
      refine .bind (ih _ _ c) fun v => ?_
      cases v with
      | bool v => cases v; exact ih _ _ b; exact ih _ _ a
      | _ => exact .refl _
    | native p es => exact .bind (evalAll_le (ih _ _) es) fun _ => .refl _
    | call f es =>
      refine .bind (evalAll_le (ih _ _) es) fun vs => ?_
      cases fns.find? (·.name == f) with
      | none => exact .refl _
      | some d =>
        dsimp only
        split
        · refine .step ?_
          cases frames with
          | zero => exact .refl _
          | succ frames => exact ih _ _ _
        · exact .refl _
    | loop a x i xs b =>
      refine .bind (ih _ _ i) fun v => .bind (ih _ _ xs) fun w => ?_
      cases w with
      | list vs => exact turns_le (fun _ _ => ih _ _ b) vs v
      | _ => exact .refl _
    | quote hs code es => exact .bind (evalAll_le (ih _ _) es) fun _ => .refl _
    | fresh e | raise e => exact .bind (ih _ _ e) fun _ => .refl _

/-- **How a run ends doesn't depend on the evaluator's fuel**, nor do the steps it takes. -/
theorem eval_fuel {fns : List Fn} {k fuel fuel' frames steps : Nat} {env : Env} {t : Term}
    {r r' : End Val × Nat} (h : eval fns k fuel frames env t steps = some r)
    (h' : eval fns k fuel' frames env t steps = some r') : r = r' := by
  have h₁ := eval_mono (Nat.le_max_left fuel fuel') frames env t steps r h
  have h₂ := eval_mono (Nat.le_max_right fuel fuel') frames env t steps r' h'
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-! ## Every run ends -/

/-- `m`, given enough fuel, ends from each number of steps up to `n`, with no more than it had. -/
def Ends (m : Nat → Run α) (n : Nat) : Prop :=
  ∀ i ≤ n, ∃ fuel r j, j ≤ i ∧ ∀ fuel' ≥ fuel, m fuel' i = some (r, j)

theorem Ends.mono {m : Nat → Run α} {n n' : Nat} (h : Ends m n) (hn : n' ≤ n) : Ends m n' :=
  fun i hi => h i (Nat.le_trans hi hn)

theorem Ends.const {m : Run α} {n : Nat} (h : ∀ i ≤ n, ∃ r j, j ≤ i ∧ m i = some (r, j)) :
    Ends (fun _ => m) n := fun i hi =>
  let ⟨r, j, hj, h⟩ := h i hi
  ⟨0, r, j, hj, fun _ _ => h⟩

theorem Ends.pure (a : α) (n : Nat) : Ends (fun _ => (Pure.pure a : Run α)) n :=
  .const fun i _ => ⟨_, i, Nat.le_refl i, rfl⟩

theorem Ends.ends (e : End α) (n : Nat) : Ends (fun _ => (Run.ends e : Run α)) n :=
  .const fun i _ => ⟨_, i, Nat.le_refl i, rfl⟩

theorem Ends.bind {m : Nat → Run α} {f : Nat → α → Run β} {n : Nat} (hm : Ends m n)
    (hf : ∀ a, Ends (fun fuel => f fuel a) n) : Ends (fun fuel => m fuel >>= f fuel) n := by
  intro i hi
  obtain ⟨F, r, j, hj, h⟩ := hm i hi
  cases r with
  | val a =>
    obtain ⟨F', r', j', hj', h'⟩ := hf a j (Nat.le_trans hj hi)
    refine ⟨max F F', r', j', Nat.le_trans hj' hj, fun G hG => ?_⟩
    show Run.bind (m G) (f G) i = _
    rw [Run.bind, h G (by omega)]
    exact h' G (by omega)
  | raised e => exact ⟨F, .raised e, j, hj, fun G hG => by show Run.bind _ _ i = _; rw [Run.bind, h G hG]⟩
  | stopped s => exact ⟨F, .stopped s, j, hj, fun G hG => by show Run.bind _ _ i = _; rw [Run.bind, h G hG]⟩
  | stuck => exact ⟨F, .stuck, j, hj, fun G hG => by show Run.bind _ _ i = _; rw [Run.bind, h G hG]⟩

/-- What follows a step has one step less. -/
theorem Ends.step {m : Nat → Run α} {n : Nat} (h : ∀ n' < n, Ends m n') :
    Ends (fun fuel => (m fuel).step) n := by
  intro i hi
  cases i with
  | zero => exact ⟨0, .stopped .steps, 0, Nat.le_refl 0, fun _ _ => rfl⟩
  | succ i =>
    obtain ⟨F, r, j, hj, h⟩ := h i (by omega) i (Nat.le_refl i)
    exact ⟨F, r, j, by omega, h⟩

/-- A run with one more unit of fuel at each level ends when it does. -/
theorem Ends.succ {m : Nat → Run α} {n : Nat} (h : Ends (fun fuel => m (fuel + 1)) n) : Ends m n := by
  intro i hi
  obtain ⟨F, r, j, hj, h⟩ := h i hi
  refine ⟨F + 1, r, j, hj, fun G hG => ?_⟩
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ G by omega)
  exact h G (by omega)

theorem Ends.evalAll {ev : Nat → Term → Run Val} {n : Nat} : ∀ {ts : List Term},
    (∀ t ∈ ts, Ends (fun fuel => ev fuel t) n) → Ends (fun fuel => Meta.evalAll (ev fuel) ts) n
  | [], _ => .pure _ n
  | t :: _, h => .bind (h t (by simp)) fun _ =>
      .bind (Ends.evalAll fun t ht => h t (List.mem_cons_of_mem _ ht)) fun _ => .pure _ n

theorem Ends.turns {body : Nat → Val → Val → Run Val} {n : Nat}
    (h : ∀ a v, Ends (fun fuel => body fuel a v) n) : ∀ vs a,
      Ends (fun fuel => Meta.turns (body fuel) a vs) n
  | [], a => .pure a n
  | v :: vs, a => .step fun _ hn => (Ends.bind (h a v) fun a' => Ends.turns h vs a').mono (Nat.le_of_lt hn)

theorem native_ends (p : Native) (vs : List Val) (n : Nat) : Ends (fun _ => p.run vs) n := by
  unfold Native.run
  split <;> first | exact .pure _ n | exact .ends _ n | skip
  split
  · split
    · exact .ends _ n
    · exact .pure _ n
  · exact .ends _ n

/-- **Every run ends**: from any number of steps, a macro's code has a value, raises, or is
stopped, however it recurses. -/
theorem eval_ends (fns : List Fn) (k : Nat) : ∀ (n : Nat) (t : Term) (frames : Nat) (env : Env),
    Ends (fun fuel => eval fns k fuel frames env t) n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro t
    induction t using Term.rec (motive_2 := fun ts => ∀ t ∈ ts, ∀ frames env,
      Ends (fun fuel => eval fns k fuel frames env t) n) with
    | nil => rename_i h _ _; cases h
    | cons t ts iht ihts =>
      rename_i u hu frames env
      rcases List.mem_cons.1 hu with rfl | hu
      · exact iht frames env
      · exact ihts u hu frames env
    | var x =>
      intro frames env
      refine .succ ?_
      simp only [eval]
      cases env.lookup x with
      | none => exact .ends _ n
      | some v => exact .pure v n
    | int | bool | str => intro frames env; exact .succ (.pure _ n)
    | list es ih => intro frames env; exact .succ (.bind (.evalAll fun t ht => ih t ht frames env) fun _ => .pure _ n)
    | letE x e b ihe ihb => intro frames env; exact .succ (.bind (ihe frames env) fun v => ihb frames _)
    | ite c a b ihc iha ihb =>
      intro frames env
      refine .succ (.bind (ihc frames env) fun v => ?_)
      cases v with
      | bool v => cases v; exact ihb frames env; exact iha frames env
      | _ => exact .ends _ n
    | native p es ih =>
      intro frames env
      exact .succ (.bind (.evalAll fun t ht => ih t ht frames env) fun vs =>
        .step fun n' _ => native_ends p vs n')
    | call f es ih =>
      intro frames env
      refine .succ (.bind (.evalAll fun t ht => ih t ht frames env) fun vs => ?_)
      cases fns.find? (·.name == f) with
      | none => exact .ends _ n
      | some d =>
        dsimp only
        split
        · refine .step fun n' hn => ?_
          cases frames with
          | zero => exact .ends _ n'
          | succ frames => exact ihn n' hn d.body frames _
        · exact .ends _ n
    | loop a x i xs b ihi ihx ihb =>
      intro frames env
      refine .succ (.bind (ihi frames env) fun v => .bind (ihx frames env) fun w => ?_)
      cases w with
      | list vs => exact .turns (fun _ _ => ihb frames _) vs v
      | _ => exact .ends _ n
    | quote hs code es ih =>
      intro frames env
      refine .succ (.bind (.evalAll fun t ht => ih t ht frames env) fun vs => ?_)
      split
      · split
        · exact .pure _ n
        · exact .ends _ n
      · exact .ends _ n
    | fresh e ih =>
      intro frames env
      refine .succ (.bind (ih frames env) fun v => ?_)
      cases v with
      | str s => exact .step fun n' _ => .const fun i _ => ⟨_, i, Nat.le_refl i, rfl⟩
      | _ => exact .ends _ n
    | raise e ih => intro frames env; exact .succ (.bind (ih frames env) fun v => .ends _ n)

/-- **A macro's use always ends, and ends one way** (macros.running, macros.step-limits): within
its limits, whatever they are, it gives code, raises or is stopped, and it gives the same however
the evaluator runs it. -/
theorem runMacro_ends (fns : List Fn) (k : Nat) (m : Fn) (parts : List Val) (steps frames : Nat) :
    ∃ r, (∃ fuel, runMacro fns k fuel m parts steps frames = some r) ∧
      ∀ fuel r', runMacro fns k fuel m parts steps frames = some r' → r' = r := by
  unfold runMacro
  cases steps with
  | zero => exact ⟨_, ⟨0, rfl⟩, fun _ _ h => (Option.some.inj h).symm⟩
  | succ steps =>
    cases frames with
    | zero => exact ⟨_, ⟨0, rfl⟩, fun _ _ h => (Option.some.inj h).symm⟩
    | succ frames =>
      obtain ⟨F, r, j, _, h⟩ := eval_ends fns k steps m.body frames (m.params.zip parts) steps (Nat.le_refl _)
      exact ⟨(r, j), ⟨F, h F (Nat.le_refl F)⟩, fun fuel r' h' => eval_fuel h' (h F (Nat.le_refl F))⟩

end Stilt.Staging.Meta
