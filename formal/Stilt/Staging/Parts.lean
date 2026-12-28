import Stilt.Staging.SmallGrammar

/-!
# The parts of a procedural macro's use

`parts` splits a use's group at its commas outside nested groups, and `give` gives the parts to
the macro's parameters (macros.parts). What could go wrong is that a use reads in two ways, or
that a token the user wrote reaches no parameter. `parts_iff` shows that a group splits in one
way or in none, and `give_keeps` that the arguments of an accepted use hold every token of its
group but the commas between two parts and a trailing one, and all of its trailing block.
-/

namespace Stilt.Staging

/-- A comma of a use's group. -/
abbrev commaTree : Tree := .tok .comma

/-- Whether a tree is a comma. One inside a nested group isn't one of the group's own. -/
def Tree.isComma : Tree → Bool
  | .tok .comma => true
  | _ => false

/-- The parts of a group, `now` being what the part being read holds so far: a comma ends a part,
which holds a token at least (macros.parts). -/
def partsFrom (now : List Tree) : List Tree → Option (List (List Tree))
  | [] => some (if now.isEmpty then [] else [now])
  | t :: ts =>
    if t.isComma then
      if now.isEmpty then none else (partsFrom [] ts).map (now :: ·)
    else partsFrom (now ++ [t]) ts

/-- The parts of a use's group, or none when a part is empty, which is E0227 (macros.parts). -/
def parts (ts : List Tree) : Option (List (List Tree)) := partsFrom [] ts

/-- Parts, with a comma between two. -/
def joinParts : List (List Tree) → List Tree
  | [] => []
  | [p] => p
  | p :: ps => p ++ commaTree :: joinParts ps

/-- A part: one token at least, and no comma outside a group. -/
def IsPart (p : List Tree) : Prop := p ≠ [] ∧ ∀ t ∈ p, t.isComma = false

theorem Tree.isComma_iff {t : Tree} : t.isComma = true ↔ t = commaTree := by
  constructor
  · intro h
    cases t with
    | group => exact Bool.noConfusion h
    | tok t => cases t <;> first | rfl | exact Bool.noConfusion h
  · rintro rfl; rfl

theorem partsFrom_run {now : List Tree} : ∀ (p ts : List Tree), (∀ t ∈ p, t.isComma = false) →
    partsFrom now (p ++ ts) = partsFrom (now ++ p) ts
  | [], ts, _ => by simp
  | t :: p, ts, h => by
    simp only [List.cons_append, partsFrom, h t (by simp), Bool.false_eq_true, ite_false]
    rw [partsFrom_run p ts fun u hu => h u (List.mem_cons_of_mem _ hu)]
    simp

theorem parts_join : ∀ (ps : List (List Tree)), (∀ p ∈ ps, IsPart p) →
    parts (joinParts ps) = some ps ∧ (ps ≠ [] → parts (joinParts ps ++ [commaTree]) = some ps)
  | [], _ => ⟨rfl, fun h => absurd rfl h⟩
  | [p], h => by
    obtain ⟨hne, hp⟩ := h p (by simp)
    have h₁ := partsFrom_run (now := []) p [] hp
    have h₂ := partsFrom_run (now := []) p [commaTree] hp
    simp only [List.append_nil, List.nil_append] at h₁ h₂
    refine ⟨?_, fun _ => ?_⟩
    · simp [parts, joinParts, h₁, partsFrom, hne]
    · simp [parts, joinParts, h₂, partsFrom, hne, Tree.isComma]
  | p :: q :: ps, h => by
    obtain ⟨hne, hp⟩ := h p (by simp)
    obtain ⟨h₁, h₂⟩ := parts_join (q :: ps) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hrun : ∀ ts, partsFrom [] (p ++ commaTree :: ts) = (partsFrom [] ts).map (p :: ·) :=
      fun ts => by
        rw [partsFrom_run p _ hp]
        simp [partsFrom, hne, Tree.isComma]
    refine ⟨?_, fun _ => ?_⟩
    · simp only [parts, joinParts, hrun] at h₁ ⊢
      rw [h₁]; rfl
    · have := h₂ (by simp)
      simp only [parts, joinParts, List.append_assoc, List.cons_append, hrun] at this ⊢
      rw [this]; rfl

theorem partsFrom_some : ∀ (ts now : List Tree) (ps : List (List Tree)),
    (∀ t ∈ now, t.isComma = false) → partsFrom now ts = some ps →
    (∀ p ∈ ps, IsPart p) ∧
      (now ++ ts = joinParts ps ∨ ps ≠ [] ∧ now ++ ts = joinParts ps ++ [commaTree])
  | [], now, ps, hnow, h => by
    simp only [partsFrom, Option.some.injEq] at h
    subst h
    cases now with
    | nil => exact ⟨by simp, .inl rfl⟩
    | cons t now => exact ⟨by simpa [IsPart] using hnow, .inl (by simp [joinParts])⟩
  | t :: ts, now, ps, hnow, h => by
    simp only [partsFrom] at h
    split at h
    · rename_i hc
      obtain rfl := Tree.isComma_iff.1 hc
      split at h
      · cases h
      · rename_i hne
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hall, hjoin⟩ := partsFrom_some ts [] qs (by simp) hq
        have hpart : IsPart now := ⟨by simpa using hne, hnow⟩
        refine ⟨by simpa using ⟨hpart, hall⟩, ?_⟩
        rw [List.nil_append] at hjoin
        cases qs with
        | nil =>
          rcases hjoin with rfl | ⟨hn, _⟩
          · exact .inr ⟨by simp, rfl⟩
          · exact absurd rfl hn
        | cons q qs =>
          rcases hjoin with rfl | ⟨_, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨by simp, by simp [joinParts]⟩
    · rename_i hc
      have := partsFrom_some ts (now ++ [t]) ps (by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact hnow u hu
        · simp only [List.mem_singleton] at hu; subst hu; simpa using hc) h
      simpa using this

/-- **A use's group splits in one way or in none** (macros.parts): into parts that hold a token
each and no comma of the group's own, with a comma between two, and one after the last or
not. -/
theorem parts_iff {ts : List Tree} {ps : List (List Tree)} :
    parts ts = some ps ↔ (∀ p ∈ ps, IsPart p) ∧
      (ts = joinParts ps ∨ ps ≠ [] ∧ ts = joinParts ps ++ [commaTree]) := by
  constructor
  · intro h
    simpa using partsFrom_some ts [] ps (by simp) h
  · rintro ⟨hall, rfl | ⟨hne, rfl⟩⟩
    · exact (parts_join ps hall).1
    · exact (parts_join ps hall).2 hne

/-! ## The arguments -/

/-- What a parameter takes (macros.procedural-declarations): code of a form, a string literal,
which `meta.Text` and `meta.File` take, or tokens. -/
inductive Input where
  | code (kind : Kind)
  | text
  | tokens
  deriving DecidableEq

/-- What a macro is given for a parameter. -/
inductive Given where
  | code (kind : Kind) (trees : List Tree)
  | text (literal : Tree)
  | tokens (trees : List Tree)

/-- The tokens of an argument. -/
def Given.trees : Given → List Tree
  | .code _ ts | .tokens ts => ts
  | .text t => [t]

section

variable (G : Grammar)

/-- Whether a token is a string literal without interpolation. -/
def isText : Tree → Bool
  | .tok (.atom s) => s.startsWith "\""
  | _ => false

/-- One part for one parameter: it parses whole as the form the parameter takes, or the use is
E0227 (macros.part-forms). -/
def give1 : Input → List Tree → Option Given
  | .code k, p => if G.accepts k p then some (.code k p) else none
  | .text, [t] => if isText t then some (.text t) else none
  | .text, _ => none
  | .tokens, p => some (.tokens p)

/-- The parts for the parameters, in order: a `meta.Tokens` last parameter takes every part from
its own on, with the commas between them, and a part too many or too few is E0227
(macros.parts). -/
def give : List Input → List (List Tree) → Option (List Given)
  | [], [] => some []
  | [], _ :: _ => none
  | [.tokens], ps => some [.tokens (joinParts ps)]
  | _ :: _, [] => none
  | i :: is, p :: ps => match give1 G i p, give is ps with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- A use's arguments. With a trailing block, the last parameter takes the block's contents and
the parts go to the others (macros.parts). -/
def arguments (is : List Input) (group : List Tree) (block : Option (List Tree)) :
    Option (List Given) :=
  match parts group, block with
  | none, _ => none
  | some ps, none => give G is ps
  | some ps, some b => match is.getLast? with
    | none => none
    | some i => match give G is.dropLast ps, give1 G i b with
      | some as, some a => some (as ++ [a])
      | _, _ => none

variable {G}

theorem give1_trees {i : Input} {p : List Tree} {a : Given} (h : give1 G i p = some a) :
    a.trees = p := by
  unfold give1 at h
  split at h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h
  · cases h; rfl

theorem joinParts_cons {p : List Tree} {ps : List (List Tree)} (h : ps ≠ []) :
    joinParts (p :: ps) = p ++ commaTree :: joinParts ps := by
  cases ps with
  | nil => exact absurd rfl h
  | cons => rfl

theorem joinParts_nil : ∀ {ps : List (List Tree)}, (∀ p ∈ ps, p ≠ []) → joinParts ps = [] → ps = []
  | [], _, _ => rfl
  | [p], h, he => absurd he (h p (by simp))
  | p :: q :: ps, _, he => by simp [joinParts] at he

/-- The arguments that hold a token. Only a `meta.Tokens` last parameter may take none. -/
def taken (as : List Given) : List (List Tree) := (as.map Given.trees).filter (!·.isEmpty)

theorem taken_ne (as : List Given) : ∀ p ∈ taken as, p ≠ [] := fun p hp => by
  simpa using (List.mem_filter.1 hp).2

theorem give_tokens {ps : List (List Tree)} :
    joinParts (taken [.tokens (joinParts ps)]) = joinParts ps := by
  cases h : joinParts ps with
  | nil => rfl
  | cons t ts => rfl

/-- **No token is lost.** The arguments of an accepted use that hold a token, joined with
commas, are its group without a trailing comma, and there is one argument for each parameter:
every token that the user wrote in a part reaches one parameter, once and in order
(macros.parts). -/
theorem give_keeps : ∀ {is : List Input} {ps : List (List Tree)} {as : List Given},
    (∀ p ∈ ps, p ≠ []) → give G is ps = some as →
      joinParts (taken as) = joinParts ps ∧ as.length = is.length
  | [], [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h => by cases h
  | [.tokens], ps, _, _, h => by
    simp only [give, Option.some.injEq] at h; subst h; exact ⟨give_tokens, rfl⟩
  | [.code _], [], _, _, h | [.text], [], _, _, h => by cases h
  | _ :: _ :: _, [], _, _, h => by simp [give] at h
  | [.code k], p :: ps, as, hne, h | [.text], p :: ps, as, hne, h => by
    simp only [give] at h
    split at h
    · rename_i a as' h₁ h₂
      cases h
      cases ps with
      | nil => cases h₂; simp [taken, joinParts, give1_trees h₁, hne p (by simp)]
      | cons => simp [give] at h₂
    · cases h
  | i :: j :: is, p :: ps, as, hne, h => by
    simp only [give] at h
    split at h
    · rename_i a as' h₁ h₂
      cases h
      obtain ⟨hj, hl⟩ := give_keeps (fun q hq => hne q (List.mem_cons_of_mem _ hq)) h₂
      refine ⟨?_, by simp [hl]⟩
      have ht : taken (a :: as') = p :: taken as' := by
        simp [taken, give1_trees h₁, hne p (by simp)]
      rw [ht]
      cases ps with
      | nil => rw [joinParts_nil (taken_ne as') hj]
      | cons q qs =>
        have : taken as' ≠ [] := fun h0 => by
          rw [h0] at hj
          exact absurd (joinParts_nil (fun r hr => hne r (List.mem_cons_of_mem _ hr)) hj.symm)
            (by simp)
        rw [joinParts_cons this, joinParts_cons (by simp), hj]
    · cases h

/-- With a trailing block, the last parameter takes its contents, whole and alone (macros.parts). -/
theorem arguments_block {is : List Input} {ts b : List Tree} {as : List Given}
    (h : arguments G is ts (some b) = some as) :
    ∃ ps bs a, parts ts = some ps ∧ give G is.dropLast ps = some bs ∧ as = bs ++ [a] ∧
      a.trees = b := by
  unfold arguments at h
  cases hp : parts ts with
  | none => simp [hp] at h
  | some ps =>
    simp only [hp] at h
    split at h
    · cases h
    · split at h
      · rename_i bs a h₁ h₂
        cases h
        exact ⟨ps, bs, a, rfl, h₁, rfl, give1_trees h₂⟩
      · cases h

end

/-! ## Uses that fit, and uses that don't -/

private abbrev a : Tree := .tok (.lower "a")
private abbrev b : Tree := .tok (.lower "b")
private abbrev c : Tree := .tok (.lower "c")

/-- `m!(a, b,)` has two parts, `m!()` none and `m!([a, b])` one, and `m!(a,,b)`, `m!(,)` and
`m!(a,,)` have an empty one (macros.parts). -/
example : parts [a, commaTree, b, commaTree] = some [[a], [b]] ∧ parts [] = some [] ∧
    parts [.group .bracket [a, commaTree, b]] = some [[.group .bracket [a, commaTree, b]]] ∧
    parts [a, commaTree, commaTree, b] = none ∧ parts [commaTree] = none ∧
    parts [a, commaTree, commaTree] = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A part too few and a part too many are E0227, and a `meta.Tokens` last parameter takes the
rest with its commas, or nothing (macros.parts). -/
example : arguments small [.code .expr, .code .expr] [a] none = none ∧
    arguments small [.code .expr] [a, commaTree, b] none = none ∧
    arguments small [.code .expr, .tokens] [a, commaTree, b, commaTree, c] none =
      some [.code .expr [a], .tokens [b, commaTree, c]] ∧
    arguments small [.code .expr, .tokens] [a] none = some [.code .expr [a], .tokens []] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A part that isn't whole the form its parameter takes is E0227 (macros.part-forms): `a b`
isn't one expression. -/
example : arguments small [.code .expr] [a, b] none = none := rfl

end Stilt.Staging
