import Stilt.Builds.Paths

/-!
# Code over the heap

What a build makes of code: a variable holds a number or the address of a list, a copy counts a
reference, and a variable that is set releases what it held. Each write tests the lists on its path
but those whose test it leaves out.
-/

namespace Stilt

namespace Builds

/-- The state of a run over the heap. -/
structure HState where
  vars : List Word
  heap : Heap
  world : World

/-- The word at a path of a list. -/
def Word.look (h : Heap) (chk : Check) : List Int64 → Word → Except Stop Word
  | [], w => .ok w
  | i :: is, w =>
    match slot? i (w.items h).length with
    | some k => Word.look h chk is ((w.items h).getD k default)
    | none => .error (chk.stop .index)

namespace Counted

/-- The number a variable holds. -/
def num (s : HState) (x : Var) : Int64 := (look s.vars x).toNum

/-- The numbers that atoms read. -/
def nums (s : HState) (as : List Atom) : List Int64 := as.map (Atom.eval (num s))

/-- `s` with `w` at `x`, once what `x` held is released. -/
def set (s : HState) (x : Var) (w : Word) : HState :=
  { s with vars := put s.vars x w, heap := release s.heap [look s.vars x] }

/-- `s` with one reference more to the list that `w` names. -/
def share (s : HState) (w : Word) : HState := { s with heap := dup s.heap w }

/-- `s` with 0 at `x`, whose word is in hand. -/
def moved (s : HState) (x : Var) : HState := { s with vars := put s.vars x default }

/-- The word of an operand, and the state it leaves. -/
def operand (s : HState) : Opd → Word × HState
  | .num n => (.num n, s)
  | .copy x => (look s.vars x, share s (look s.vars x))
  | .take x => (look s.vars x, moved s x)

/-- The variable `x` with its part at a path changed by `leaf`. -/
def change (s : HState) (x : Var) (is : List Int64) (chk : Check) (skip : Nat) (leaf : Leaf) :
    Except Stop HState :=
  match Word.modify chk leaf skip is s.heap (look s.vars x) with
  | .ok r => .ok { s with vars := put s.vars x r.2, heap := r.1 }
  | .error e => .error e

/-- What a statement does. -/
def step : Stmt → HState → Except Stop HState
  | .set d a, s => .ok (set (operand s a).2 d (operand s a).1)
  | .prim d p args chk, s =>
    match p.eval (nums s args) with
    | .ok n => .ok (set s d (.num n))
    | .error k => .error (chk.stop k)
  | .new d, s =>
    let r := alloc s.heap []
    .ok (set { s with heap := r.1 } d r.2)
  | .len d x path chk, s =>
    match Word.look s.heap chk (nums s path) (look s.vars x) with
    | .ok w => .ok (set s d (.num (.ofNat (w.items s.heap).length)))
    | .error e => .error e
  | .extent d x, s =>
    if ((look s.vars x).items s.heap).length < 2 ^ 63 then
      .ok (set s d (.num (.ofNat ((look s.vars x).items s.heap).length)))
    else .error .fault
  | .read d x path chk, s =>
    match Word.look s.heap chk (nums s path) (look s.vars x) with
    | .ok w => .ok (set s d (.num w.toNum))
    | .error e => .error e
  | .get d x path chk, s =>
    match Word.look s.heap chk (nums s path) (look s.vars x) with
    | .ok w => .ok (set (share s w) d w)
    | .error e => .error e
  | .refill d x path chk, s =>
    match Word.look s.heap chk (nums s path) (look s.vars x) with
    | .ok (.num n) => .ok (set s d (.num n))
    | .ok (.ref b) =>
      match look s.vars d with
      | .num _ => .error .fault
      | .ref a => .ok { s with heap := refill s.heap a ((Word.ref b).items s.heap) }
    | .error e => .error e
  | .store x path a chk skip, s =>
    change (operand s a).2 x (nums s path) chk skip (storeLeaf (operand s a).1)
  | .push x path a chk skip, s =>
    change (operand s a).2 x (nums s path) chk skip (pushLeaf (operand s a).1)
  | .unique x path, s => change s x (nums s path) .proved 0 uniqueLeaf
  | .input d, s =>
    let s' := set s d (.num (s.world.input.headD 0))
    .ok { s' with world := { s.world with input := s.world.input.tail } }
  | .print a, s =>
    .ok { s with world := { s.world with out := s.world.out ++ [a.eval (num s)] } }
  | .panic loc, _ => .error (.panic loc .user)

/-- Whether a branch is taken: its number isn't 0. -/
def test (a : Atom) (s : HState) : Bool := a.eval (num s) != 0

/-- The words of operands, from left to right, and the state they leave. -/
def operands (s : HState) : List Opd → List Word × HState
  | [] => ([], s)
  | a :: as =>
    let r := operands (operand s a).2 as
    ((operand s a).1 :: r.1, r.2)

/-- The variables `xs` given the words `ws`, from left to right. -/
def putAll (s : HState) : List Var → List Word → HState
  | x :: xs, w :: ws => putAll (set s x w) xs ws
  | _, _ => s

/-- Whether a word is a list's address. -/
def isList : Word → Bool
  | .num _ => false
  | .ref _ => true

/-- The start of a call: the callee's frame takes the arguments' words, and the caller's `inout`
places hold 0 while it runs. -/
def enter (f : Fn) (refs : List Var) (args : List Opd) (s : HState) :
    Except Stop (HState × HState) :=
  let r := operands s args
  let q := operands r.2 (refs.map .take)
  if f.lists.all fun x => isList (look (q.1 ++ r.1) x) then
    .ok (q.2, { q.2 with vars := q.1 ++ r.1 })
  else .error .fault

/-- The end of a call: the callee's other words are released, and each `inout` argument takes what
its parameter holds. -/
def leave (_ : Fn) (refs : List Var) (caller callee : HState) : Except Stop HState :=
  let h := release callee.heap (callee.vars.drop refs.length)
  .ok (putAll { vars := caller.vars, heap := h, world := callee.world } refs
    (firsts callee.vars refs.length))

/-- Code over the heap. -/
def machine : Machine HState where
  step := step
  test := test
  enter := enter
  leave := leave

end Counted

/-! ## Frames of words and of values -/

/-- The pairs of a frame's words with a frame's values. -/
abbrev frame (ws : List Word) (vs : List Val) : List Pair := ws.zip vs

/-- The pair of a variable that holds no list. -/
abbrev zero : Pair := (.num 0, .num 0)

theorem length_put {α : Type} [Inhabited α] (as : List α) (x : Var) (a : α) :
    (put as x a).length = max as.length (x + 1) := by
  induction x generalizing as with
  | zero => cases as <;> simp [put]
  | succ x ih => cases as <;> simp [put, ih] <;> omega

theorem put_perm {ws : List Word} {vs : List Val} (h : ws.length = vs.length) (x : Var) (w : Word)
    (v : Val) : (zero :: frame (put ws x w) (put vs x v)).Perm
      ((w, v) :: frame (put ws x default) (put vs x default)) := by
  induction x generalizing ws vs with
  | zero =>
    match ws, vs, h with
    | [], [], _ => exact .swap _ _ _
    | _ :: _, _ :: _, _ => exact .swap _ _ _
  | succ x ih =>
    match ws, vs, h with
    | [], [], _ => exact (List.Perm.swap _ _ _).trans (((ih rfl).cons _).trans (.swap _ _ _))
    | _ :: _, _ :: _, h =>
      exact (List.Perm.swap _ _ _).trans
        (((ih (by simpa using h)).cons _).trans (.swap _ _ _))

theorem look_perm {ws : List Word} {vs : List Val} (h : ws.length = vs.length) (x : Var) :
    ∃ n, (zero :: (frame ws vs ++ List.replicate n zero)).Perm
      ((look ws x, look vs x) :: frame (put ws x default) (put vs x default)) := by
  induction x generalizing ws vs with
  | zero =>
    match ws, vs, h with
    | [], [], _ => exact ⟨1, .refl _⟩
    | _ :: _, _ :: _, _ =>
      exact ⟨0, by rw [List.replicate_zero, List.append_nil]; exact List.Perm.swap _ _ _⟩
  | succ x ih =>
    match ws, vs, h with
    | [], [], _ =>
      obtain ⟨n, hp⟩ := ih (ws := []) (vs := []) rfl
      exact ⟨n + 1, (List.Perm.swap _ _ _).trans ((hp.cons zero).trans (.swap _ _ _))⟩
    | _ :: _, _ :: _, h =>
      obtain ⟨n, hp⟩ := ih (by simpa using h)
      exact ⟨n, (List.Perm.swap _ _ _).trans ((hp.cons _).trans (.swap _ _ _))⟩

theorem roots_zeros (n : Nat) (a : Nat) : roots (List.replicate n zero) a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, roots_cons, ih]; rfl

/-- The counts depend on how many references to each list code holds, not on their order. -/
theorem Good.of_roots {h : Heap} {ps qs : List Pair} (g : Good h ps)
    (hr : ∀ p ∈ qs, Reads h p.1 p.2) (hc : ∀ a, roots qs a = roots ps a) : Good h qs where
  reads := hr
  counts a c hcell := by rw [hc]; exact g.counts a c hcell
  made := g.made

theorem Good.addZeros {h : Heap} {ps : List Pair} (g : Good h ps) (n : Nat) :
    Good h (List.replicate n zero ++ ps) := by
  induction n with
  | zero => exact g
  | succ n ih => exact ih.addNum 0

/-- A variable's pair, taken out of its frame. -/
theorem Good.takeVar {h : Heap} {ws : List Word} {vs : List Val} {q ex : List Pair}
    (hlen : ws.length = vs.length) (g : Good h (q ++ (frame ws vs ++ ex))) (x : Var) :
    Good h ((look ws x, look vs x) ::
      (q ++ (frame (put ws x default) (put vs x default) ++ ex))) := by
  obtain ⟨n, hp⟩ := look_perm hlen x
  have hin : ∀ p ∈ (look ws x, look vs x) :: frame (put ws x default) (put vs x default),
      Reads h p.1 p.2 := fun p hm => by
    rcases List.mem_cons.1 (hp.mem_iff.2 hm) with rfl | hm
    · exact .num 0
    rcases List.mem_append.1 hm with hm | hm
    · exact g.reads p (by simp [hm])
    · rw [(List.mem_replicate.1 hm).2]; exact .num 0
  refine g.of_roots (fun p hm => ?_) fun a => ?_
  · simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with hm | hm | hm | hm
    · exact hin p (by simp [hm])
    · exact g.reads p (by simp [hm])
    · exact hin p (by simp [hm])
    · exact g.reads p (by simp [hm])
  · have := roots_perm hp a
    rw [roots_cons, roots_append, roots_zeros, roots_cons] at this
    simp only [roots_cons, roots_append] at this ⊢
    simp at this ⊢
    omega

/-- A pair in hand, put at a variable that holds no list. -/
theorem Good.giveVar {h : Heap} {ws : List Word} {vs : List Val} {q ex : List Pair} {w : Word}
    {v : Val} (hlen : ws.length = vs.length) (x : Var)
    (g : Good h ((w, v) :: (q ++ (frame (put ws x default) (put vs x default) ++ ex)))) :
    Good h (q ++ (frame (put ws x w) (put vs x v) ++ ex)) := by
  have hp := put_perm hlen x w v
  refine g.of_roots (fun p hm => ?_) fun a => ?_
  · simp only [List.mem_append] at hm
    rcases hm with hm | hm | hm
    · exact g.reads p (by simp [hm])
    · have := hp.mem_iff.1 (List.mem_cons_of_mem _ hm)
      exact g.reads p (by simp only [List.mem_cons, List.mem_append] at this ⊢; grind)
    · exact g.reads p (by simp [hm])
  · have := roots_perm hp a
    simp only [roots_cons, roots_append] at this ⊢
    simp at this ⊢
    omega

/-- What a variable of a frame holds is one of the frame's pairs, or no list. -/
theorem mem_frame {ws : List Word} {vs : List Val} (h : ws.length = vs.length) (y : Var) :
    (look ws y, look vs y) ∈ frame ws vs ∨ look ws y = default ∧ look vs y = default := by
  induction ws generalizing vs y with
  | nil => cases vs with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons _ _ => simp at h
  | cons w ws ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      cases y with
      | zero => exact .inl (by simp [look])
      | succ y => exact (ih (by simpa using h) y).imp (List.mem_cons_of_mem _) id

end Builds

end Stilt
