import Stilt.Syntax.Types
import Stilt.Staging.Order

/-!
# Where the tokens of an expansion are placed

An error in an expansion is reported at a token that the user wrote (macros.errors-in-expansions).
So each token of an expansion has a place: one that a fragment or a part holds keeps its own, and
one that a template or a quote writes is placed at the path of the use, a use that it writes among
them. `Written` is code with its places, and `placing` is its macros as those of
`Stilt.Staging.Expansion`, so what holds of every order of expansion holds here.

`placed`: however deep the expansions nest and in whatever order they are made, each token is one
that the user wrote, where they wrote it, or stands at the path of a use that they wrote. No place
is in a macro's module. `placed_outermost`: with no use in its parts, a use has all the tokens of
the expansions inside its own at its path, since every use inside is one that a template wrote.
`places_unique`: two orders place each token alike.

A use that the user writes in a fragment, as `size!(2)` in `outer!(size!(2))`, has its own path,
where the tokens of its template are placed (`fragment_use`).
-/

namespace Stilt.Staging.Placing

/-- Code with the place of each token: a token, or a use of a macro, with the place of its path
and its parts. -/
inductive Written (α P : Type) where
  | tok (t : α) (place : P)
  | use (name : Name) (path : P) (parts : List (Written α P))

/-- What a template or a quote writes: a token, a use, or one of the parts of the use that it
expands. -/
inductive Writes (α : Type) where
  | own (t : α)
  | use (name : Name) (parts : List (Writes α))
  | part (i : Nat)

variable {α P : Type}

/-- A use, with the place of its path. -/
structure PlacedUse (α P : Type) where
  name : Name
  path : P
  parts : List (Written α P)

mutual

/-- What a template writes for a use at `p`, each part as the user wrote it. -/
def place (p : P) (parts : List (Written α P)) : Writes α → List (Written α P)
  | .own t => [.tok t p]
  | .use m ws => [.use m p (placeAll p parts ws)]
  | .part i => parts[i]?.toList

def placeAll (p : P) (parts : List (Written α P)) : List (Writes α) → List (Written α P)
  | [] => []
  | w :: ws => place p parts w ++ placeAll p parts ws

end

mutual

/-- The tokens that code holds, with those of its uses' parts. -/
def Written.toks : Written α P → List (α × P)
  | .tok t p => [(t, p)]
  | .use _ _ ps => toksAll ps

def toksAll : List (Written α P) → List (α × P)
  | [] => []
  | c :: cs => c.toks ++ toksAll cs

end

mutual

/-- The paths of the uses that code holds, one in another's parts among them. -/
def Written.paths : Written α P → List P
  | .tok _ _ => []
  | .use _ p ps => p :: pathsAll ps

def pathsAll : List (Written α P) → List P
  | [] => []
  | c :: cs => c.paths ++ pathsAll cs

end

/-- A token or a use to expand. -/
def Written.split : Written α P → (α × P) ⊕ PlacedUse α P
  | .tok t p => .inl (t, p)
  | .use m p ps => .inr ⟨m, p, ps⟩

/-- The macros in scope, by what each writes for the parts it is given. A macro may read the
places of its parts too. The path, the `!` and the brackets are four tokens. -/
def placing (M : Name → List (Written α P) → List (Writes α)) : Macros (α × P) (PlacedUse α P) where
  expand u := (placeAll u.path u.parts (M u.name u.parts)).map Written.split
  size u := 4 + (toksAll u.parts).length + 4 * (pathsAll u.parts).length
  four _ := by omega

/-! ## Every place is the user's -/

section

variable {T : α × P → Prop} {Q : P → Prop}

/-- Each token of the code is one of the user's or at one of the user's paths, and each use is at
one of them. -/
structure Stands (T : α × P → Prop) (Q : P → Prop) (ts : List (α × P)) (ps : List P) : Prop where
  toks : ∀ t ∈ ts, T t ∨ Q t.2
  paths : ∀ p ∈ ps, Q p

theorem Stands.append {ts ts' : List (α × P)} {ps ps' : List P} (h : Stands T Q ts ps)
    (h' : Stands T Q ts' ps') : Stands T Q (ts ++ ts') (ps ++ ps') :=
  ⟨fun t ht => (List.mem_append.1 ht).elim (h.toks t) (h'.toks t),
    fun p hp => (List.mem_append.1 hp).elim (h.paths p) (h'.paths p)⟩

theorem Stands.of_mem : ∀ {cs : List (Written α P)}, Stands T Q (toksAll cs) (pathsAll cs) →
    ∀ c ∈ cs, Stands T Q c.toks c.paths
  | c :: cs, h, d, hd => by
    simp only [toksAll, pathsAll] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨fun t ht => h.toks t (List.mem_append_left _ ht), fun p hp => h.paths p (List.mem_append_left _ hp)⟩
    · exact Stands.of_mem ⟨fun t ht => h.toks t (List.mem_append_right _ ht),
        fun p hp => h.paths p (List.mem_append_right _ hp)⟩ d hd

theorem toksAll_append : ∀ a b : List (Written α P), toksAll (a ++ b) = toksAll a ++ toksAll b
  | [], _ => rfl
  | c :: a, b => by simp [toksAll, toksAll_append a b]

theorem pathsAll_append : ∀ a b : List (Written α P), pathsAll (a ++ b) = pathsAll a ++ pathsAll b
  | [], _ => rfl
  | c :: a, b => by simp [pathsAll, pathsAll_append a b]

mutual

/-- What a template writes stands where the use and its parts do. -/
theorem place_stands {p : P} {parts : List (Written α P)} (hp : Q p)
    (h : Stands T Q (toksAll parts) (pathsAll parts)) : ∀ w : Writes α,
      Stands T Q (toksAll (place p parts w)) (pathsAll (place p parts w))
  | .own t => ⟨by simp [place, toksAll, Written.toks, hp], by simp [place, pathsAll, Written.paths]⟩
  | .use m ws => by
    have := placeAll_stands hp h ws
    exact ⟨by simpa [place, toksAll, Written.toks] using this.toks,
      by simpa [place, pathsAll, Written.paths, hp] using this.paths⟩
  | .part i => by
    simp only [place]
    cases hi : parts[i]? with
    | none => exact ⟨by simp [toksAll], by simp [pathsAll]⟩
    | some c =>
      have := h.of_mem c (List.mem_of_getElem? hi)
      exact ⟨by simpa [toksAll] using this.toks, by simpa [pathsAll] using this.paths⟩

theorem placeAll_stands {p : P} {parts : List (Written α P)} (hp : Q p)
    (h : Stands T Q (toksAll parts) (pathsAll parts)) : ∀ ws : List (Writes α),
      Stands T Q (toksAll (placeAll p parts ws)) (pathsAll (placeAll p parts ws))
  | [] => ⟨by simp [placeAll, toksAll], by simp [placeAll, pathsAll]⟩
  | w :: ws => by
    simp only [placeAll, toksAll_append, pathsAll_append]
    exact (place_stands hp h w).append (placeAll_stands hp h ws)

end

/-- What stands in a state of the expansion. -/
def ItemStands (T : α × P → Prop) (Q : P → Prop) : Item (α × P) (PlacedUse α P) → Prop
  | .tok t => T t ∨ Q t.2
  | .use _ u => Q u.path ∧ Stands T Q (toksAll u.parts) (pathsAll u.parts)

theorem split_stands {c : Written α P} (h : Stands T Q c.toks c.paths) (d : Nat) :
    ItemStands T Q (match c.split with | .inl t => .tok t | .inr u => .use d u) := by
  cases c with
  | tok t p => exact h.toks (t, p) (by simp [Written.toks])
  | use m p ps =>
    exact ⟨h.paths p (by simp [Written.paths]), fun t ht => h.toks t ht,
      fun q hq => h.paths q (by simp [Written.paths, hq])⟩

theorem steps_stand {M : Name → List (Written α P) → List (Writes α)} {k : Nat}
    {s s' : State (α × P) (PlacedUse α P)} (h : Steps (placing M) k s s')
    (hs : ∀ i ∈ s.1, ItemStands T Q i) : ∀ i ∈ s'.1, ItemStands T Q i := by
  induction h with
  | refl => exact hs
  | step h _ ih =>
    refine ih ?_
    cases h with
    | @expand pre post d n u _ _ =>
      intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact hs i (List.mem_append_left _ hi)
      rcases List.mem_append.1 hi with hi | hi
      · have hu : ItemStands T Q (.use d u) := hs _ (List.mem_append_right _ List.mem_cons_self)
        simp only [Macros.items, placing, List.map_map] at hi
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
        have := split_stands ((placeAll_stands hu.1 hu.2 _).of_mem c hc) (d + 1)
        cases c <;> exact this
      · exact hs i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))

end

/-- The use that code is, before anything of it expands. -/
def start (m : Name) (p : P) (ps : List (Written α P)) : State (α × P) (PlacedUse α P) :=
  ([.use 0 ⟨m, p, ps⟩], 0)

/-- **Each token of an expansion is where the user wrote it, or at the path of a use that they
wrote** (macros.errors-in-expansions), through every nested expansion and in every order. So an
error at any token of it is reported in the user's code, and never in the module of a macro.

Missing from macros.errors-in-expansions: the note that names the macro and shows a line of its
template or quote, and that a diagnostic is reported once. -/
theorem placed {M : Name → List (Written α P) → List (Writes α)} {m : Name} {p : P}
    {ps : List (Written α P)} {k n : Nat} {ts : List (α × P)}
    (h : Steps (placing M) k (start m p ps) (tokens ts, n)) :
    ∀ t ∈ ts, t ∈ toksAll ps ∨ t.2 ∈ p :: pathsAll ps := by
  intro t ht
  have := steps_stand (T := (· ∈ toksAll ps)) (Q := (· ∈ p :: pathsAll ps)) h (by
    intro i hi
    rw [List.mem_singleton.1 hi]
    exact ⟨List.mem_cons_self, fun t ht => .inl ht, fun q hq => List.mem_cons_of_mem _ hq⟩)
  exact this (.tok t) (List.mem_map_of_mem ht)

/-- **An expansion inside an expansion is placed at the outermost use**
(macros.errors-in-expansions): when the user wrote no use in the parts of this one, each token is
one of theirs, at its place, or is at the path of this use, however deep the use that wrote it. -/
theorem placed_outermost {M : Name → List (Written α P) → List (Writes α)} {m : Name} {p : P}
    {ps : List (Written α P)} (hps : pathsAll ps = []) {k n : Nat} {ts : List (α × P)}
    (h : Steps (placing M) k (start m p ps) (tokens ts, n)) : ∀ t ∈ ts, t ∈ toksAll ps ∨ t.2 = p := by
  intro t ht
  simpa [hps] using placed h t ht

/-- **The order in which uses expand moves no token**: two orders that finish give the same tokens
at the same places, so they report an error at one place (macros.errors-in-expansions,
macros.running). -/
theorem places_unique {M : Name → List (Written α P) → List (Writes α)} {j k n n' : Nat}
    {s : State (α × P) (PlacedUse α P)} {ts us : List (α × P)} (h : Steps (placing M) j s (tokens ts, n))
    (h' : Steps (placing M) k s (tokens us, n')) : ts = us := (finish_unique h h').1

/-! ## Examples -/

/-- `size` is `($x: expr) => ($x).len()`, `outer` is `($x: expr) => 1 + $x`, and `wraps` is
`($x: expr) => 1 + size!($x)`. -/
def placeMacros : Name → List (Written String Nat) → List (Writes String)
  | "size", _ => [.own "(", .part 0, .own ")", .own ".", .own "len", .own "(", .own ")"]
  | "outer", _ => [.own "1", .own "+", .part 0]
  | "wraps", _ => [.own "1", .own "+", .use "size" [.part 0]]
  | _, _ => []

/-- `wraps!(3)`, whose path is at 10 and whose `3` is at 17: the tokens of `size` are at 10, so the
error of `.len` on a number is at `wraps!`. -/
example : ∃ k n, Steps (placing placeMacros) k (start "wraps" 10 [.tok "3" 17])
    (tokens [("1", 10), ("+", 10), ("(", 10), ("3", 17), (")", 10), (".", 10), ("len", 10), ("(", 10), (")", 10)], n) :=
  ⟨2, _, .step (.expand (pre := []) (post := []) (by decide) (by decide))
    (.step (.expand (pre := [.tok ("1", 10), .tok ("+", 10)]) (post := []) (by decide) (by decide)) .refl)⟩

/-- `outer!(size!(2))`, with `outer` at 10 and `size` at 17. The user wrote both paths, so the error
of `.len` is at `size!`. -/
theorem fragment_use : ∃ k n, Steps (placing placeMacros) k
    (start "outer" 10 [.use "size" 17 [.tok "2" 23]])
    (tokens [("1", 10), ("+", 10), ("(", 17), ("2", 23), (")", 17), (".", 17), ("len", 17), ("(", 17), (")", 17)], n) :=
  ⟨2, _, .step (.expand (pre := []) (post := []) (by decide) (by decide))
    (.step (.expand (pre := [.tok ("1", 10), .tok ("+", 10)]) (post := []) (by decide) (by decide)) .refl)⟩

end Stilt.Staging.Placing
