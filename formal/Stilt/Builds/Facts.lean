import Stilt.Builds.Refill

/-!
# What a pass knows between two statements

A pass that leaves tests out knows facts: that a list and those on the way to it are held alone
(`sole`), or that a place holds a list (`list`). `Stmt.keeps` says which facts a statement leaves
true, and `Stmt.makes` which it makes true. `step_agrees` proves both, and that a statement which
leaves out only tests of lists held alone does over the heap what it means over values.
-/

namespace Stilt

namespace Builds

/-- What a fact claims of a place. -/
inductive Claim where
  | sole
  | list
deriving DecidableEq, Repr

/-- A fact about the place `x[path]`, whose indexes are what the path's variables hold now. -/
structure Fact where
  claim : Claim
  x : Var
  path : List Atom
deriving DecidableEq, Repr

/-- Whether a fact is true in a state. -/
def Fact.Holds (s : HState) (v : VState) (f : Fact) : Prop :=
  match f.claim with
  | .sole => Sole s.heap (look s.vars f.x) (Counted.nums s f.path)
  | .list => ∃ vs, Val.look .proved (ByValue.nums v f.path) (look v.vars f.x) = .ok (.list vs)

/-- The variables that a statement sets, or moves out of. -/
def Stmt.defs : Stmt → List Var
  | .set d a => a.taken ++ [d]
  | .prim d .. | .new d | .len d .. | .extent d _ | .read d .. | .get d .. | .refill d ..
  | .input d => [d]
  | .store x _ a .. | .push x _ a .. => a.taken ++ [x]
  | .unique x _ => [x]
  | .print _ | .panic _ => []

/-- Whether a statement leaves a fact about a list held alone true. A copy of the list ends it, and
a copy of an element ends those that go as deep; a store ends those that go as deep as its
place. -/
def Stmt.keepsSole (st : Stmt) (x : Var) (path : List Atom) : Bool :=
  match st with
  | .set d a => x ≠ d && x ∉ a.touched
  | .get d y q _ | .refill d y q _ => x ≠ d && (x ≠ y || path.length < q.length)
  | .store y q a .. => x ∉ a.touched && (x ≠ y || path.length < q.length)
  | .push _ _ a .. => x ∉ a.touched
  | .unique _ _ => true
  | _ => x ∉ st.defs

/-- Whether a statement leaves a fact true. -/
def Stmt.keeps (st : Stmt) (f : Fact) : Bool :=
  (pathVars f.path).all (· ∉ st.defs) &&
    match f.claim with
    | .sole => st.keepsSole f.x f.path
    | .list => f.x ∉ st.defs

/-- Whether a statement makes a fact true, given what was true before it. -/
def Stmt.makes (F : List Fact) (st : Stmt) (f : Fact) : Bool :=
  match st with
  | .new d => f.x = d && f.path = []
  | .set d (.copy y) | .set d (.take y) =>
    f.claim = .list && f.x = d && f.path = [] && ⟨.list, y, []⟩ ∈ F
  | .refill d y q _ => f.claim = .sole && f.x = d && f.path = [] && ⟨.list, y, q⟩ ∈ F
  | .store y q .. =>
    f.claim = .sole && f.x = y && f.path.length < q.length && f.path = q.take f.path.length &&
      (pathVars f.path).all (· ∉ st.defs)
  | .push y q .. | .unique y q =>
    f.claim = .sole && f.x = y && f.path.length ≤ q.length && f.path = q.take f.path.length &&
      (pathVars f.path).all (· ∉ st.defs)
  | _ => false

/-- Whether the tests that a statement leaves out are of lists that a fact says are held alone,
which the operand doesn't take or share, and whether the buffer that it fills is of one. -/
def Stmt.allowed (F : List Fact) : Stmt → Bool
  | .store x path a _ skip | .push x path a _ skip =>
    skip = 0 || (x ∉ a.touched && ⟨.sole, x, path.take (skip - 1)⟩ ∈ F)
  | .refill d .. => ⟨.sole, d, []⟩ ∈ F
  | _ => true

/-- A fact about variables that a step doesn't touch stays true. -/
theorem Only.fact {ds ss : List Var} {ex : List Pair} {s s' : HState} {v v' : VState}
    (o : Only ds ss ex s v s' v') {f : Fact} (hp : ∀ y ∈ pathVars f.path, y ∉ ds)
    (hx : f.x ∉ ds) (hs : f.claim = .sole → f.x ∉ ss) (h : f.Holds s v) : f.Holds s' v' := by
  obtain ⟨h₁, h₂⟩ := o.nums f.path hp
  unfold Fact.Holds at h ⊢
  cases hc : f.claim with
  | sole =>
    simp only [hc] at h ⊢
    rw [h₁, o.word _ hx]
    exact o.sole _ (hs hc) _ h
  | list =>
    simp only [hc] at h ⊢
    rw [h₂, o.value _ hx]
    exact h

theorem nums_length (s : HState) (as : List Atom) : (Counted.nums s as).length = as.length :=
  List.length_map ..

theorem nums_take (s : HState) (as : List Atom) (m : Nat) :
    Counted.nums s (as.take m) = (Counted.nums s as).take m := List.map_take ..

/-- What a statement's agreement says: the same stop, or states that agree again, in which the
facts `P` are true. -/
def Steps (P : Fact → Prop) (ex : List Pair) (s : HState) (o' : Except Stop HState)
    (o : Except Stop VState) : Prop :=
  match o with
  | .ok v' => ∃ s', o' = .ok s' ∧ Rel [] s' v' ex ∧ Keeps s.heap s'.heap ex ∧
      ∀ f, P f → f.Holds s' v'
  | .error e => o' = .error e

/-- The facts that are true once `x[path]` is written, after a step that set `ds` and may have
shared `ss`. -/
def Written (s : HState) (v : VState) (ds ss : List Var) (keep : Prop) (x : Var)
    (path : List Atom) (f : Fact) : Prop :=
  (∀ y ∈ pathVars f.path, y ∉ ds ++ [x]) ∧
    (f.Holds s v ∧ f.x ∉ ds ∧ (f.claim = .sole → f.x ∉ ss) ∧
        (f.x = x → f.claim = .sole ∧ (keep ∨ f.path.length < path.length)) ∨
      f.claim = .sole ∧ f.x = x ∧ f.path = path.take f.path.length ∧
        (f.path.length < path.length ∨ keep ∧ f.path.length ≤ path.length))

/-- A write of a list or an element agrees, and leaves held alone each list on its way. -/
theorem write_agrees {q ex : List Pair} {s s₁ : HState} {v v₁ : VState} {ds ss : List Var}
    {keep : Prop} {leafV : Val → Except Stop Val} {leaf : Leaf} {chk : Check} {x : Var}
    {path : List Atom} {skip : Nat} (r : Rel [] s v ex) (r₁ : Rel q s₁ v₁ ex)
    (o₁ : Only ds ss ex s v s₁ v₁) (hl : LeafOk q keep leafV leaf)
    (hskip : ∀ skip h w v ps, Good h ((w, v) :: ps) → Skips h w skip [] →
      leaf skip h w = leaf 0 h w)
    (hs : skip = 0 ∨ x ∉ ds ∧ x ∉ ss ∧ (Fact.mk .sole x (path.take (skip - 1))).Holds s v) :
    Steps (Written s v ds ss keep x path) ex s
      (Counted.change s₁ x (Counted.nums s path) chk skip leaf)
      (ByValue.change v₁ x (ByValue.nums v path) chk leafV) := by
  have hsk : Skips s₁.heap (look s₁.vars x) skip (Counted.nums s path) := by
    refine hs.imp id fun ⟨hd, hx, h⟩ => ?_
    have h : Sole s.heap (look s.vars x) (Counted.nums s (path.take (skip - 1))) := h
    rw [o₁.word x hd, ← nums_take]
    exact o₁.sole x hx _ h
  have := r₁.change x (Counted.nums s path) skip hl hskip hsk (chk := chk)
  rw [← r.nums_eq path]
  unfold Steps
  cases hv : ByValue.change v₁ x (Counted.nums s path) chk leafV with
  | error e => rw [hv] at this; exact this
  | ok v' =>
    rw [hv] at this
    obtain ⟨s', hc, r', o₂, hpre, hall, hkept⟩ := this
    refine ⟨s', hc, r', o₁.keeps.trans o₂.keeps, fun f ⟨hp, hf⟩ => ?_⟩
    have o := o₁.trans o₂
    have hn := (o.nums f.path hp).1
    rcases hf with ⟨h, hd, hsh, hxx⟩ | ⟨hc, hxe, hpe, hlen⟩
    · by_cases hx : f.x = x
      · obtain ⟨hc, hlen⟩ := hxx hx
        have hsole := hsh hc
        simp only [Fact.Holds, hc] at h ⊢
        rw [hn, hx]
        rw [hx] at h hd hsole
        refine hkept _ (by simpa [nums_length] using hlen) ?_
        rw [o₁.word x hd]
        exact o₁.sole x hsole _ h
      · refine o.fact hp (by simp [hd, hx]) (fun hc => ?_) h
        simp [hd, hx, hsh hc]
    · simp only [Fact.Holds, hc]
      rw [hn, hxe, hpe, nums_take]
      rcases Nat.lt_or_ge f.path.length path.length with hlt | hge
      · exact hpre _ (by simpa [nums_length] using hlt)
      · have hk := hlen.resolve_left (by omega)
        rw [List.take_of_length_le (by simpa [nums_length] using hge)]
        exact hall hk.1

/-- A statement that sets `d` to a word in hand. -/
theorem set_agrees {ex : List Pair} {s s₁ : HState} {v v₁ : VState} {ds ss : List Var} {w : Word}
    {u : Val} {d : Var} (r₁ : Rel [(w, u)] s₁ v₁ ex) (o₁ : Only ds ss ex s v s₁ v₁) :
    Steps (fun f => (∀ y ∈ pathVars f.path, y ∉ ds ++ [d]) ∧
        (f.Holds s v ∧ f.x ∉ ds ++ [d] ∧
            (f.claim = .sole → f.x ∉ ss ∨
              Sole s₁.heap (look s₁.vars f.x) (Counted.nums s₁ f.path)) ∨
          f.x = d ∧ f.path = [] ∧
            match f.claim with
            | .sole => Sole s₁.heap w []
            | .list => u.isList = true)) ex s
      (.ok (Counted.set s₁ d w)) (.ok (ByValue.set v₁ d u)) := by
  obtain ⟨r₂, o₂, hw⟩ := r₁.put d
  refine ⟨_, rfl, r₂, o₁.keeps.trans o₂.keeps, fun f ⟨hp, hf⟩ => ?_⟩
  have o := o₁.trans o₂
  rcases hf with ⟨h, hx, hs⟩ | ⟨hx, hpath, hc⟩
  · have hd : f.x ∉ [d] := fun h => hx (List.mem_append_right _ h)
    by_cases hc : f.claim = .sole
    · rcases hs hc with hs | hs
      · exact o.fact hp hx (fun _ => by
          simp only [List.mem_append, not_or] at hx ⊢; exact ⟨⟨hx.1, hs⟩, hx.2⟩) h
      · have hp₂ := (o₂.nums f.path fun y hy h => hp y hy (List.mem_append_right _ h)).1
        simp only [Fact.Holds, hc]
        rw [hp₂, o₂.word _ hd]
        exact o₂.sole _ hd _ hs
    · exact o.fact hp hx (fun h => absurd h hc) h
  · obtain ⟨c, x, path⟩ := f
    cases hx
    cases hpath
    cases c with
    | sole =>
      simp only [Fact.Holds, Counted.nums, List.map_nil, Counted.set, look_put_same]
      exact hw [] hc
    | list =>
      simp only [Fact.Holds, ByValue.nums, List.map_nil, Val.look, ByValue.set, look_put_same]
      cases u with
      | num n => cases hc
      | list vs => exact ⟨vs, rfl⟩

end Builds

end Stilt
