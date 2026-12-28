import Stilt.Names.Pins
import Stilt.Recovery.Canonical

/-!
# The texts that a pin holds

A line of `docs.lock` pins a declaration's doc to its signature, by the hashes of two texts
(docs.pinned-texts). `Stilt.Names.Pins` proves what the pins do, for any two texts. This module
takes the texts from the declaration, as the formatter prints it, and proves what makes a pin worth
keeping:

- `signature_iff`: a signature's text changes exactly when something other than docs and bodies
  does;
- `never_stale`: so no edit of bodies gives W0002, whatever the hash is;
- `pinned_layout`: formatting a file changes neither text.

The formatter is any one that prints a tree so that it reads back (`Stilt.Recovery.Canonical`).
-/

namespace Stilt.Names.Pins

open Stilt.Recovery.Canonical

/-- A declaration as it is parsed: the lines of its doc, what it says up to its body, its members,
and its body, if it has one. A constant's body is its value. The members are the methods and the
constants that a trait declares, whose bodies are their defaults, and the arms of a `syntax`
declaration, whose bodies are their templates. A body without statements is `{}`. -/
inductive Source where
  | mk (doc : List (List Char)) (head : List (List Char)) (members : List Source)
    (body : Option (List (List Char)))

def Source.doc : Source → List (List Char)
  | .mk ds _ _ _ => ds

mutual

/-- A declaration without its docs, each of its bodies written `{}`. -/
def Source.bare : Source → Source
  | .mk _ h ms b => .mk [] h (bareAll ms) (b.map fun _ => [])

def bareAll : List Source → List Source
  | [] => []
  | m :: ms => m.bare :: bareAll ms

end

/-- An edit of one doc or of one body, a trait's own or a member's. A body can't be added or
removed by it: a trait's method without a default stays one. -/
inductive Edit : Source → Source → Prop where
  | doc {ds ds' h : List (List Char)} {ms : List Source} {b : Option (List (List Char))} :
      Edit (.mk ds h ms b) (.mk ds' h ms b)
  | body {ds h b b' : List (List Char)} {ms : List Source} :
      Edit (.mk ds h ms (some b)) (.mk ds h ms (some b'))
  | member {ds h : List (List Char)} {before after : List Source} {m m' : Source}
      {b : Option (List (List Char))} : Edit m m' →
      Edit (.mk ds h (before ++ m :: after) b) (.mk ds h (before ++ m' :: after) b)

/-- Any number of such edits. -/
inductive Edits : Source → Source → Prop where
  | refl {d : Source} : Edits d d
  | step {d e f : Source} : Edit d e → Edits e f → Edits d f

theorem Edit.symm {d e : Source} (h : Edit d e) : Edit e d := by
  induction h with
  | doc => exact .doc
  | body => exact .body
  | member _ ih => exact .member ih

theorem Edits.trans {d e f : Source} (h : Edits d e) (h' : Edits e f) : Edits d f := by
  induction h with
  | refl => exact h'
  | step s _ ih => exact .step s (ih h')

theorem Edits.symm {d e : Source} (h : Edits d e) : Edits e d := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact ih.trans (.step s.symm .refl)

theorem bareAll_append : ∀ ms ns : List Source, bareAll (ms ++ ns) = bareAll ms ++ bareAll ns
  | [], _ => rfl
  | m :: ms, ns => by simp [bareAll, bareAll_append ms ns]

theorem Edit.bare {d e : Source} (h : Edit d e) : d.bare = e.bare := by
  induction h with
  | doc => rfl
  | body => rfl
  | member _ ih => simp only [Source.bare, bareAll_append, bareAll, ih]

theorem Edits.bare {d e : Source} (h : Edits d e) : d.bare = e.bare := by
  induction h with
  | refl => rfl
  | step s _ ih => exact s.bare.trans ih

theorem Edits.member {ds h : List (List Char)} {before after : List Source}
    {b : Option (List (List Char))} {m m' : Source} (hm : Edits m m') :
    Edits (.mk ds h (before ++ m :: after) b) (.mk ds h (before ++ m' :: after) b) := by
  induction hm with
  | refl => exact .refl
  | step s _ ih => exact .step (.member s) ih

mutual

/-- A declaration becomes its bare one by such edits. -/
theorem Source.to_bare : ∀ d : Source, Edits d d.bare
  | .mk ds h ms b => by
    have hms := members_to_bare [] ms ds h b
    refine hms.trans (.step (.doc (ds' := [])) ?_)
    cases b with
    | none => exact .refl
    | some b => exact .step (.body (b' := [])) .refl

theorem members_to_bare : ∀ (before ms : List Source) (ds h : List (List Char))
    (b : Option (List (List Char))),
      Edits (.mk ds h (before ++ ms) b) (.mk ds h (before ++ bareAll ms) b)
  | _, [], _, _, _ => .refl
  | before, m :: ms, ds, h, b => by
    refine (Edits.member m.to_bare).trans ?_
    have := members_to_bare (before ++ [m.bare]) ms ds h b
    simpa [bareAll] using this

end

/-- Two declarations are bare alike exactly when edits of docs and bodies lead from one to the
other. -/
theorem bare_iff {d e : Source} : d.bare = e.bare ↔ Edits d e :=
  ⟨fun h => d.to_bare.trans (h ▸ e.to_bare.symm), Edits.bare⟩

/-! ## The texts -/

variable {print : Nat → Source → List Char} {read : List Char → Option Source}

/-- The signature's text: the canonical text of the declaration without docs, each body `{}`
(docs.pinned-texts). -/
def signatureText (print : Nat → Source → List Char) (d : Source) : String :=
  String.ofList (print 0 d.bare)

/-- The doc's text: its lines joined by newlines (docs.pinned-texts). -/
def docText (d : Source) : String := String.ofList (['\n'].intercalate d.doc)

/-- **A signature's text changes exactly when the declaration changes outside its docs and its
bodies** (docs.pinned-texts): an edit of a body, a constant's value, a trait's default or a
template among them, leaves it, and an edit of anything else changes it. A default body added to a
trait's method is such an edit. -/
theorem signature_iff (hp : ∀ d t, read (print d t) = some t) {d e : Source} :
    signatureText print d = signatureText print e ↔ Edits d e := by
  rw [← bare_iff]
  constructor
  · intro h
    have h := congrArg read (String.ofList_injective h)
    rw [hp, hp] at h
    exact Option.some.inj h
  · intro h
    rw [signatureText, signatureText, h]

/-- What the pins of `docs.lock` are made of, from a declaration at a path. -/
def declOf (print : Nat → Source → List Char) (path : String) (d : Source) : Decl :=
  ⟨path, signatureText print d, docText d⟩

/-- **An edit of bodies gives no W0002** (docs.pinned-texts, docs.stale): a declaration whose pin
was right has a right one after any edits of its bodies and docs, whatever the hash is. -/
theorem never_stale {Hash : Type} {hash : String → Hash} {lock : List (Pin Hash)} {path : String}
    {d e : Source} (hpin : pinned lock path = some (pinOf hash (declOf print path d)))
    (h : Edits d e) : ¬Stale hash lock (declOf print path e) := by
  rintro ⟨p, hp, hs, _⟩
  rw [show (declOf print path e).path = path from rfl, hpin] at hp
  cases hp
  refine hs ?_
  simp only [pinOf, declOf, signatureText, h.bare]

/-- **Formatting a file changes no pin** (docs.pinned-texts): printed at any indentation, a
declaration reads as it did, so its two texts are those that it had. -/
theorem pinned_layout (hp : ∀ d t, read (print d t) = some t) {s : List Char} {t : Source}
    (h : read s = some t) (path : String) (d : Nat) :
    (read (print d t)).map (declOf print path) = (read s).map (declOf print path) := by
  rw [hp, h]

/-- Two texts that go on after a newline are one when what comes before it holds none. -/
theorem split_newline {x y r r' : List Char} (hx : '\n' ∉ x) (hy : '\n' ∉ y)
    (h : x ++ '\n' :: r = y ++ '\n' :: r') : x = y ∧ r = r' := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using h
    | cons c y => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hy
  | cons c x ih =>
    cases y with
    | nil => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hx
    | cons c' y =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih (fun hc => hx (List.mem_cons_of_mem _ hc))
        (fun hc => hy (List.mem_cons_of_mem _ hc)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

theorem intercalate_injective : ∀ {a b : List (List Char)}, (∀ l ∈ a, '\n' ∉ l) →
    (∀ l ∈ b, '\n' ∉ l) → a ≠ [] → b ≠ [] →
      ['\n'].intercalate a = ['\n'].intercalate b → a = b
  | [], _, _, _, h, _, _ => absurd rfl h
  | _, [], _, _, _, h, _ => absurd rfl h
  | [x], [y], _, _, _, _, h => by simpa [List.intercalate, List.intersperse] using h
  | [x], y :: z :: b, hx, _, _, _, h => by
    have h : x = y ++ '\n' :: ['\n'].intercalate (z :: b) := by
      simpa [List.intercalate, List.intersperse] using h
    exact absurd (by rw [h]; simp) (hx x List.mem_cons_self)
  | x :: w :: a, [y], _, hy, _, _, h => by
    have h : x ++ '\n' :: ['\n'].intercalate (w :: a) = y := by
      simpa [List.intercalate, List.intersperse] using h
    exact absurd (by rw [← h]; simp) (hy y List.mem_cons_self)
  | x :: w :: a, y :: z :: b, hx, hy, _, _, h => by
    have h : x ++ '\n' :: ['\n'].intercalate (w :: a) =
        y ++ '\n' :: ['\n'].intercalate (z :: b) := by
      simpa [List.intercalate, List.intersperse] using h
    have hs := split_newline (hx x List.mem_cons_self) (hy y List.mem_cons_self) h
    rw [hs.1, intercalate_injective (fun l hl => hx l (List.mem_cons_of_mem _ hl))
      (fun l hl => hy l (List.mem_cons_of_mem _ hl)) nofun nofun hs.2]

/-- **A doc's text changes exactly when a line of the doc does** (docs.pinned-texts). -/
theorem doc_iff {d e : Source} (hd : d.doc ≠ [] ∧ ∀ l ∈ d.doc, '\n' ∉ l)
    (he : e.doc ≠ [] ∧ ∀ l ∈ e.doc, '\n' ∉ l) : docText d = docText e ↔ d.doc = e.doc :=
  ⟨fun h => intercalate_injective hd.2 he.2 hd.1 he.1 (String.ofList_injective h),
    fun h => by rw [docText, h, docText]⟩

/-! ## Examples -/

private def weighs (doc body : List String) : Source :=
  .mk (doc.map String.toList) ["fn weight(o: Order) -> f64".toList] []
    (some (body.map String.toList))

/-- An edit of the body and of the doc, and one of the signature, which no such edits make. -/
example : Edits (weighs ["/// Its weight."] ["o.weight"]) (weighs ["/// In kg."] ["o.kg"]) ∧
    ¬Edits (weighs [] ["o.kg"]) (.mk [] ["fn weight(o: Order) -> f32".toList] [] (some [])) :=
  ⟨.step .doc (.step .body .refl), fun h => by
    have := h.bare
    simp only [weighs, Source.bare, Source.mk.injEq, List.cons.injEq] at this
    exact absurd this.2.1.1 (by decide)⟩

/-- A trait's method that gets a default body has another signature, and a default body that is
edited doesn't change it. -/
example (b b' : List (List Char)) (h : List (List Char)) :
    ¬Edits (.mk [] h [.mk [] h [] none] none) (.mk [] h [.mk [] h [] (some b)] none) ∧
      Edits (.mk [] h [.mk [] h [] (some b)] none) (.mk [] h [.mk [] h [] (some b')] none) :=
  ⟨fun e => by simpa [Source.bare, bareAll] using e.bare,
    .step (.member (before := []) .body) .refl⟩

end Stilt.Names.Pins
