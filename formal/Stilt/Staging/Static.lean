import Stilt.Staging.Known

/-!
# Static expressions

`Static σ e v` says that `e` is a static expression whose value is `v`, where the variables of
`σ` are known: the forms of meta.static-expressions that the calculus has. It gives a value to
literals, to known variables, to the operators, tuples, lists, records, variants, fields and
indexes of static operands, and to a call of a blind function on static arguments, whose body the
compiler runs, from no variable and in a world of its own.

`Static.settles` is why a compiler may use that value: wherever the program's run reaches `e`, in
any frame that holds `σ` and any world, `e` ends with `v` and changes nothing. A static
expression that would panic has no value here (meta.erasure), so nothing is computed from it.

The model leaves out constants, which elaborate to their values, and value parameters, bound
tests and the queries of reflection, which are known once a function's type parameters are
instantiated. A static call is one of a function whose code is blind (`Stilt.Staging.Blind`).
-/

namespace Stilt.Staging

variable (D : Decls) (F : List Name) (wb : WriteBack)

mutual

/-- `e` is static, and its value is `v` where `σ` is known (meta.static-expressions). -/
inductive Static (σ : Known) : Expr → Value → Prop
  | var {x : Name} {v : Value} : σ.lookup x = some v → Static σ (.var x) v
  | int {n : Int} : Static σ (.int n) (.int n)
  | bool {b : Bool} : Static σ (.bool b) (.bool b)
  | unit : Static σ .unit .unit
  | record {R : Name} {args : List Ty} {fs : List (Name × Expr)} {ws : List (Name × Value)}
      {v : Value} :
      StaticFields σ fs ws → (Eval.declare D R ws : Eval Copy.State Value) = pure v →
      Static σ (.record R args fs) v
  | variant {T C : Name} {args : List Ty} {es : List Expr} {vs : List Value} :
      StaticAll σ es vs → Static σ (.variant T args C es) (.variant T C vs)
  | list {τ : Ty} {es : List Expr} {vs : List Value} :
      StaticAll σ es vs → Static σ (.list τ es) (.list vs)
  /-- A tuple, a string and an operator applied to static operands. -/
  | op {o : Op} {es : List Expr} {vs : List Value} {v : Value} :
      isPure o = true → StaticAll σ es vs → o.apply vs = .ok v → Static σ (.op o es) v
  | field {e : Expr} {f : Name} {u v : Value} :
      Static σ e u → u.get [.field f] = .ok v → Static σ (.field e f) v
  | index {e i : Expr} {u v : Value} {k : Int} :
      Static σ e u → Static σ i (.int k) → u.get [.index k] = .ok v → Static σ (.index e i) v
  /-- A form elaborates to the expression it means, as an integer literal at a float type. -/
  | form {k : Form} {e : Expr} {v : Value} : Static σ e v → Static σ (.form k e) v
  /-- A call of a function or a method named directly, on static arguments. Running it while
  the program is built gave `v`. -/
  | call {callee : Expr} {f : Name} {types : List Ty} {rows : List Row} {args : List Expr}
      {result : Ty} {vs : List Value} {v : Value} {k : Nat} {s : Copy.State} :
      (∀ s, eval D (Copy.memoryWith wb) 1 callee s = .done (.function f types rows) s) → f ∈ F →
      StaticAll σ args vs →
      Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) k) false
        (.function f types rows) (vs.map .value) ([], World.start "") = .done v s →
      Static σ (.call callee (args.map .value) result) v

inductive StaticAll (σ : Known) : List Expr → List Value → Prop
  | nil : StaticAll σ [] []
  | cons {e : Expr} {es : List Expr} {v : Value} {vs : List Value} :
      Static σ e v → StaticAll σ es vs → StaticAll σ (e :: es) (v :: vs)

inductive StaticFields (σ : Known) : List (Name × Expr) → List (Name × Value) → Prop
  | nil : StaticFields σ [] []
  | cons {f : Name} {e : Expr} {fs : List (Name × Expr)} {v : Value} {ws : List (Name × Value)} :
      Static σ e v → StaticFields σ fs ws → StaticFields σ ((f, e) :: fs) ((f, v) :: ws)

end

/-- With fuel `k` or more, `e` ends with `v` and changes nothing, wherever `σ` is known. -/
def Settles (σ : Known) (e : Expr) (v : Value) (k : Nat) : Prop :=
  ∀ n, k ≤ n → ∀ s : Copy.State, Holds σ s.1 → eval D (Copy.memoryWith wb) n e s = .done v s

variable {D F wb}

theorem Settles.mono {σ : Known} {e : Expr} {v : Value} {k m : Nat} (h : Settles D wb σ e v k)
    (hm : k ≤ m) : Settles D wb σ e v m := fun n hn => h n (Nat.le_trans hm hn)

/-- Static code isn't a last use of a variable, which only the run knows. -/
theorem Static.ne_move {σ : Known} {e : Expr} {v : Value} (h : Static D F wb σ e v) (x : Name) :
    e ≠ .move x := by rintro rfl; cases h

/-! ## A static call -/

theorem Passed.values_snd {bound : List (Name × Passed)} {vs : List Value}
    (h : bound.map Prod.snd = vs.map .value) : ∀ p ∈ bound, ∃ v, p.2 = .value v := fun p hp => by
  have : p.2 ∈ vs.map Passed.value := h ▸ List.mem_map_of_mem hp
  obtain ⟨v, _, hv⟩ := List.mem_map.1 this
  exact ⟨v, hv.symm⟩

/-- A call given values starts in the same frame wherever it is made. -/
theorem enter_values {fr : Copy.Frame} : ∀ (bound : List (Name × Passed)) (acc : Copy.Frame),
    (∀ p ∈ bound, ∃ v, p.2 = Passed.value v) →
    ∃ callee, Copy.enter fr acc bound = .ok callee ∧ Copy.enter [] acc bound = .ok callee
  | [], acc, _ => ⟨acc, rfl, rfl⟩
  | (y, a) :: bound, acc, h => by
    obtain ⟨v, rfl⟩ := h (y, a) (by simp)
    exact enter_values bound ((y, v) :: acc) fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- A call given values leaves its caller's frame as it was. -/
theorem leave_values {fr callee : Copy.Frame} : ∀ (bound : List (Name × Passed)),
    (∀ p ∈ bound, ∃ v, p.2 = Passed.value v) → Copy.leave fr callee bound = .ok fr
  | [], _ => rfl
  | (y, a) :: bound, h => by
    obtain ⟨v, rfl⟩ := h (y, a) (by simp)
    exact leave_values bound fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- What the compiler's run of a call found, the program's finds, in any frame and any world. -/
theorem invoke_anywhere {params : List Param} {vs : List Value} {body : Eval Copy.State Value}
    (hb : Same body) {v : Value} {s : Copy.State}
    (h : Eval.invoke (Copy.memoryWith wb) [] params (vs.map .value) body ([], World.start "") =
      .done v s) (s' : Copy.State) :
    Eval.invoke (Copy.memoryWith wb) [] params (vs.map .value) body s' = .done v s' := by
  obtain ⟨fr, x⟩ := s'
  unfold Eval.invoke at h ⊢
  cases hbind : bindArgs params (vs.map Passed.value) with
  | none => rw [hbind] at h; cases h
  | some bound =>
    rw [hbind] at h
    have hvals := Passed.values_snd (InPlace.bindArgs_spec hbind).2
    have hperm : ∀ p ∈ wb.order bound, ∃ v, p.2 = Passed.value v := fun p hp =>
      hvals p ((wb.perm bound).mem_iff.1 hp)
    obtain ⟨callee, h₁, h₂⟩ := enter_values (fr := fr) bound [] hvals
    have e₁ : (Copy.memoryWith wb).enter (fr, x) [] bound = .ok (callee, x) := by
      show (·, x) <$> Copy.enter fr [] bound = _; rw [h₁]; rfl
    have e₂ : (Copy.memoryWith wb).enter ([], World.start "") [] bound =
        .ok (callee, World.start "") := by
      show (·, World.start "") <$> Copy.enter [] [] bound = _; rw [h₂]; rfl
    have hleave : ∀ (fr fr' : Copy.Frame) (x y : World),
        (Copy.memoryWith wb).leave (fr, x) (fr', y) bound = .ok (fr, y) := fun fr fr' x y => by
      show (·, y) <$> Copy.leave fr fr' (wb.order bound) = _
      rw [leave_values _ hperm]; rfl
    obtain ⟨r, hr⟩ := hb callee
    simp only [e₁, e₂, hr] at h ⊢
    cases r with
    | done u fr' =>
      simp only [Ends.at, Outcome.leaveCall, hleave, Outcome.done.injEq] at h ⊢
      exact ⟨h.1, trivial⟩
    | jumped j fr' =>
      cases j with
      | ret u =>
        simp only [Ends.at, Outcome.leaveCall, hleave, Outcome.done.injEq] at h ⊢
        exact ⟨h.1, trivial⟩
      | _ => cases h
    | raised u fr' => simp only [Ends.at, Outcome.leaveCall, hleave, reduceCtorEq] at h
    | panicked u fr' => simp only [Ends.at, Outcome.leaveCall, hleave, reduceCtorEq] at h
    | _ => cases h

theorem callAs_anywhere (hF : BlindFns D F) {k : Nat} {f : Name} (hf : f ∈ F) {types : List Ty}
    {rows : List Row} {vs : List Value} {v : Value} {s : Copy.State}
    (h : Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) k) false
      (.function f types rows) (vs.map .value) ([], World.start "") = .done v s)
    {n : Nat} (hn : k ≤ n) (s' : Copy.State) :
    Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) n) false
      (.function f types rows) (vs.map .value) s' = .done v s' := by
  have hk : Eval.callAs D (Copy.memoryWith wb) (eval D (Copy.memoryWith wb) k) false
      (.function f types rows) (vs.map .value) s' = .done v s' := by
    unfold Eval.callAs at h ⊢
    split at h
    · cases h
    · rename_i hc
      rw [ite_eq_right hc]
      unfold Eval.call at h ⊢
      dsimp only at h ⊢
      cases hd : D.fn? f with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h
        have hname : d.name = f := by simpa using List.find?_some hd
        refine invoke_anywhere (blind_eval hF wb k _ ?_) h s'
        rw [isBlind_substRows, isBlind_substTys]
        exact hF d (List.mem_of_find?_eq_some hd) (hname ▸ hf)
  have := Eval.Below.callAs D (Copy.memoryWith wb) (eval_mono D (Copy.memoryWith wb) hn) false
    (.function f types rows) (vs.map .value) s'
  rw [hk] at this
  exact this

/-! ## Static code settles -/

theorem bind_done {α β : Type} {m : Eval Copy.State α} {f : α → Eval Copy.State β} {s s' : Copy.State}
    {a : α} (h : m s = .done a s') : (m >>= f) s = f a s' := by
  show (m s).bind _ = _; rw [h]; rfl

theorem ofArg_value {e : Expr} (h : ∀ x, e ≠ .move x) (v : Value) : Passed.ofArg e v = .value v := by
  cases e <;> first | rfl | exact absurd rfl (h _)

section

variable {σ : Known}

mutual

/-- **A static expression has its value wherever the run reaches it** (meta.static-expressions):
with fuel enough, from every frame that holds what is known and in every world, it ends with the
value that the compiler found, and leaves both as they were. -/
theorem Static.settles (hF : BlindFns D F) : ∀ {e : Expr} {v : Value}, Static D F wb σ e v →
    ∃ k, Settles D wb σ e v k
  | _, _, .var h => ⟨1, fun n hn s hs => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      show Eval.ofExcept (Copy.read s.1 _ []) s = _
      simp [Copy.read, hs _ _ h, Value.get, Eval.ofExcept]⟩
  | _, _, .int => ⟨1, fun n hn s _ => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | _, _, .bool => ⟨1, fun n hn s _ => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | _, _, .unit => ⟨1, fun n hn s _ => by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl⟩
  | _, _, .record h hd => by
    obtain ⟨k, hk⟩ := StaticFields.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (bind_done (hk (m + k) (by omega) s hs)).trans (by rw [hd]; rfl)
  | _, _, .variant h => by
    obtain ⟨k, hk⟩ := StaticAll.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact bind_done (hk (m + k) (by omega) s hs).1
  | _, _, .list h => by
    obtain ⟨k, hk⟩ := StaticAll.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact bind_done (hk (m + k) (by omega) s hs).1
  | _, _, .op (o := o) (vs := vs) ho h ha => by
    obtain ⟨k, hk⟩ := StaticAll.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine (bind_done (hk (m + k) (by omega) s hs).1).trans ?_
    rw [Eval.world_memoryWith_of_ne wb (fun j hj => by rw [hj] at ho; exact Bool.noConfusion ho) vs, ha]
    rfl
  | _, _, .field h hg => by
    obtain ⟨k, hk⟩ := Static.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (bind_done (hk (m + k) (by omega) s hs)).trans (by rw [hg]; rfl)
  | _, _, .index h hi hg => by
    obtain ⟨k, hk⟩ := Static.settles hF h
    obtain ⟨j, hj⟩ := Static.settles hF hi
    refine ⟨k + j + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine (bind_done (hk (m + (k + j)) (by omega) s hs)).trans ?_
    refine (bind_done (s' := s) (a := _) ?_).trans (by rw [hg]; rfl)
    exact bind_done (hj (m + (k + j)) (by omega) s hs)
  | _, _, .form h => by
    obtain ⟨k, hk⟩ := Static.settles hF h
    refine ⟨k + 1, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hk (m + k) (by omega) s hs
  | _, _, .call (callee := callee) (k := j) hcallee hf h hrun => by
    obtain ⟨k, hk⟩ := StaticAll.settles hF h
    refine ⟨k + j + 2, fun n hn s hs => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hc := eval_mono D (Copy.memoryWith wb) (n := 1) (m := m + (k + j) + 1) (by omega) callee s
    rw [hcallee s] at hc
    refine (bind_done (show eval D (Copy.memoryWith wb) (m + (k + j) + 1) callee s = _ from hc)).trans ?_
    refine (bind_done (hk (m + (k + j) + 1) (by omega) s hs).2).trans ?_
    exact callAs_anywhere hF hf hrun (show j ≤ m + (k + j) + 1 by omega) s

theorem StaticAll.settles (hF : BlindFns D F) : ∀ {es : List Expr} {vs : List Value},
    StaticAll D F wb σ es vs →
    ∃ k, ∀ n, k ≤ n → ∀ s : Copy.State, Holds σ s.1 →
      Eval.list (eval D (Copy.memoryWith wb) n) es s = .done vs s ∧
        Eval.args (eval D (Copy.memoryWith wb) n) (es.map .value) s = .done (vs.map .value) s
  | _, _, .nil => ⟨0, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | _, _, .cons h hs => by
    obtain ⟨k, hk⟩ := Static.settles hF h
    obtain ⟨j, hj⟩ := StaticAll.settles hF hs
    refine ⟨k + j, fun n hn s hσ => ⟨?_, ?_⟩⟩
    · exact (bind_done (hk n (by omega) s hσ)).trans (bind_done (hj n (by omega) s hσ).1)
    · refine (bind_done (hk n (by omega) s hσ)).trans
        ((bind_done (hj n (by omega) s hσ).2).trans ?_)
      rw [ofArg_value h.ne_move]; rfl

theorem StaticFields.settles (hF : BlindFns D F) : ∀ {fs : List (Name × Expr)} {ws : List (Name × Value)},
    StaticFields D F wb σ fs ws → ∃ k, ∀ n, k ≤ n → ∀ s : Copy.State, Holds σ s.1 →
      Eval.fields (eval D (Copy.memoryWith wb) n) fs s = .done ws s
  | _, _, .nil => ⟨0, fun _ _ _ _ => rfl⟩
  | _, _, .cons h hs => by
    obtain ⟨k, hk⟩ := Static.settles hF h
    obtain ⟨j, hj⟩ := StaticFields.settles hF hs
    exact ⟨k + j, fun n hn s hσ =>
      (bind_done (hk n (by omega) s hσ)).trans (bind_done (hj n (by omega) s hσ))⟩

end

/-- Two values that a static expression has are one. -/
theorem Static.unique (hF : BlindFns D F) {e : Expr} {v w : Value} {fr : Copy.Frame} (hfr : Holds σ fr)
    (h : Static D F wb σ e v) (h' : Static D F wb σ e w) : v = w := by
  obtain ⟨k, hk⟩ := h.settles hF
  obtain ⟨j, hj⟩ := h'.settles hF
  have h₁ := hk (k + j) (by omega) (fr, World.start "") hfr
  rw [hj (k + j) (by omega) (fr, World.start "") hfr] at h₁
  injection h₁ with h₁
  exact h₁.symm

end

end Stilt.Staging
