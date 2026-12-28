import Stilt.Check.ExprPatterns
import Stilt.Coverage.Irrefutable

/-!
# Patterns as they are written

A pattern as a program writes it names a variant without its type: a bare `V` is a variant of the
type that the pattern is matched against, when that type has one, before anything else that `V`
names (patterns.variants-by-type), and otherwise what is in scope, or E0211
(patterns.unknown-variants). `WPat.read` is that reading. `read_finds` proves that it finds the
variants that fit: whatever is in scope, if some variants make the pattern one of the type, they
are the ones it gives. So a pattern that is E0211 fits the type in no reading
(`unknown_fits_nothing`).

`Stilt.Coverage.Positions` decides whether what is read may stand where it does.
-/

namespace Stilt.Coverage

/-- A written pattern. A record and a qualified variant, `m.V`, are given with the type that they
name. -/
inductive WPat where
  | wild
  | bind (x : Name)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | unit
  | tuple (ps : List WPat)
  | record (R : Name) (fields : List (Name × WPat))
  /-- A bare `V` or `V(p₁, …)`. -/
  | name (V : Name) (payload : List WPat)
  /-- `m.V` or `m.V(p₁, …)`, a variant of `T`. -/
  | variant (T V : Name) (payload : List WPat)
  | or (p q : WPat)
  | list (ps : List WPat) (r : ListRest)

/-- What an `Upper` name in scope is in a pattern: a variant, of the module or of the prelude, or a
constant, with the pattern of its value (declarations.name-lookup and patterns.constants). -/
inductive InScope where
  | variant (T : Name)
  | const (value : Pattern)
  /-- A name that nothing declares, read as `_` where the pattern's names aren't settled yet
  (`readLet`). No scope has one. -/
  | unsettled

/-- Why a pattern can't be read. -/
inductive Unread where
  /-- E0211 at a name that resolves to nothing. -/
  | unknown (V : Name)
  /-- A constant given a payload. -/
  | notVariant (V : Name)
  deriving DecidableEq, Repr

/-- The variant `V` of a type that is known to be a variant type, with its payload's types there
(patterns.variants-by-type). A type that isn't known is `none`. -/
def variantOf (D : Decls) (τ : Option Ty) (V : Name) : Option (Name × List Ty) :=
  match τ with
  | some (.variant T args) => match D.variant? T with
    | some t => ((t.ctorsAt args).lookup V).map (T, ·)
    | none => none
  | _ => none

/-- The payload's types of a variant as they are declared, those that a type parameter stands for
not known. -/
def declaredPayload (D : Decls) (T V : Name) : List (Option Ty) :=
  match D.variant? T with
  | some t => ((t.ctors.lookup V).getD []).map some
  | none => []

/-- The types of the payload of `m.V`, a variant of `T`, at the arguments of the matched type. -/
def payloadOf (D : Decls) (τ : Option Ty) (T V : Name) : List (Option Ty) :=
  match variantOf D τ V with
  | some (T', τs) => if T' = T then τs.map some else declaredPayload D T V
  | none => declaredPayload D T V

/-- The types of a tuple's elements, where they are known. -/
def elementsOf : Option Ty → List (Option Ty)
  | some (.tuple τs) => τs.map some
  | _ => []

/-- The type of a list's elements, where it is known. -/
def itemOf : Option Ty → Option Ty
  | some (.list τ) => some τ
  | _ => none

/-- The types of the fields of a record type `R`, at the arguments of the matched type. -/
def WPat.fieldsOf (D : Decls) (R : Name) (τ : Option Ty) : List (Name × Ty) :=
  match τ, D.record? R with
  | some (.record R' args), some r => if R' = R then r.fieldsAt args else r.fields
  | _, some r => r.fields
  | _, none => []

mutual

/-- What a written pattern means against a type, `none` where it isn't known, with the names `N` in
scope (patterns.variants-by-type and patterns.unknown-variants).

Missing from patterns.variants-by-type: the elements of an array, whose bare names are read here as
where no type is known. -/
def WPat.read (D : Decls) (N : Name → Option InScope) : Option Ty → WPat → Except Unread Pattern
  | _, .wild => .ok .wild
  | _, .bind x => .ok (.bind x)
  | _, .int n => .ok (.int n)
  | _, .bool b => .ok (.bool b)
  | _, .str s => .ok (.str s)
  | _, .unit => .ok .unit
  | τ, .tuple ps => do let ps ← WPat.readAll D N (elementsOf τ) ps; pure (.tuple ps)
  | τ, .record R fs => do let fs ← WPat.readFields D N (WPat.fieldsOf D R τ) fs; pure (.record R fs)
  | τ, .name V ps =>
    match variantOf D τ V with
    | some (T, τs) => do let ps ← WPat.readAll D N (τs.map some) ps; pure (.variant T V ps)
    | none => match N V with
      | some (.variant T) => do let ps ← WPat.readAll D N (declaredPayload D T V) ps; pure (.variant T V ps)
      | some (.const v) => if ps.isEmpty then .ok (.const V v) else .error (.notVariant V)
      | some .unsettled => .ok .wild
      | none => .error (.unknown V)
  | τ, .variant T V ps => do let ps ← WPat.readAll D N (payloadOf D τ T V) ps; pure (.variant T V ps)
  | τ, .or p q => do let p ← p.read D N τ; let q ← q.read D N τ; pure (.or p q)
  | τ, .list ps r => do let ps ← WPat.readAll D N (List.replicate ps.length (itemOf τ)) ps; pure (.list ps r)

def WPat.readAll (D : Decls) (N : Name → Option InScope) : List (Option Ty) → List WPat → Except Unread (List Pattern)
  | _, [] => .ok []
  | [], p :: ps => do let p ← p.read D N none; let ps ← WPat.readAll D N [] ps; pure (p :: ps)
  | τ :: τs, p :: ps => do let p ← p.read D N τ; let ps ← WPat.readAll D N τs ps; pure (p :: ps)

def WPat.readFields (D : Decls) (N : Name → Option InScope) (declared : List (Name × Ty)) :
    List (Name × WPat) → Except Unread (List (Name × Pattern))
  | [] => .ok []
  | (f, p) :: fs => do
    let p ← p.read D N (declared.lookup f)
    let fs ← WPat.readFields D N declared fs
    pure ((f, p) :: fs)

end

/-! ## Readings by variants -/

mutual

/-- `ByVariants w p`: `p` is the written pattern `w` with each bare name taken as a variant of some
type. -/
inductive ByVariants : WPat → Pattern → Prop
  | wild : ByVariants .wild .wild
  | bind {x : Name} : ByVariants (.bind x) (.bind x)
  | int {n : Int} : ByVariants (.int n) (.int n)
  | bool {b : Bool} : ByVariants (.bool b) (.bool b)
  | str {s : String} : ByVariants (.str s) (.str s)
  | unit : ByVariants .unit .unit
  | tuple {ps : List WPat} {qs : List Pattern} : AllByVariants ps qs → ByVariants (.tuple ps) (.tuple qs)
  | record {R : Name} {fs : List (Name × WPat)} {gs : List (Name × Pattern)} :
      FieldsByVariants fs gs → ByVariants (.record R fs) (.record R gs)
  | name {T V : Name} {ps : List WPat} {qs : List Pattern} :
      AllByVariants ps qs → ByVariants (.name V ps) (.variant T V qs)
  | variant {T V : Name} {ps : List WPat} {qs : List Pattern} :
      AllByVariants ps qs → ByVariants (.variant T V ps) (.variant T V qs)
  | or {p q : WPat} {p' q' : Pattern} : ByVariants p p' → ByVariants q q' → ByVariants (.or p q) (.or p' q')
  | list {ps : List WPat} {qs : List Pattern} {r : ListRest} :
      AllByVariants ps qs → ByVariants (.list ps r) (.list qs r)

inductive AllByVariants : List WPat → List Pattern → Prop
  | nil : AllByVariants [] []
  | cons {p : WPat} {q : Pattern} {ps : List WPat} {qs : List Pattern} :
      ByVariants p q → AllByVariants ps qs → AllByVariants (p :: ps) (q :: qs)

inductive FieldsByVariants : List (Name × WPat) → List (Name × Pattern) → Prop
  | nil : FieldsByVariants [] []
  | cons {f : Name} {p : WPat} {q : Pattern} {ps : List (Name × WPat)} {qs : List (Name × Pattern)} :
      ByVariants p q → FieldsByVariants ps qs → FieldsByVariants ((f, p) :: ps) ((f, q) :: qs)

end

variable {D : Decls}

theorem AllByVariants.length : ∀ {ps : List WPat} {qs : List Pattern}, AllByVariants ps qs → ps.length = qs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ h.length

theorem variantOf_fits {T V : Name} {args : List Ty} {t : VariantDecl} {τs : List Ty} (hT : D.variant? T = some t)
    (hC : (t.ctorsAt args).lookup V = some τs) : variantOf D (some (.variant T args)) V = some (T, τs) := by
  simp only [variantOf, hT, hC, Option.map_some]

mutual

/-- **The type finds the variants** (patterns.variants-by-type): when some variants make a written
pattern one that fits the matched type, whatever modules declare them, the reading by type is that
pattern, whatever is in scope. -/
theorem read_finds {N : Name → Option InScope} : ∀ {w : WPat} {p : Pattern} {τ : Ty} {σs : List Ty}, ByVariants w p →
    PatFits D p τ σs → w.read D N (some τ) = .ok p
  | _, _, _, _, .wild, _ | _, _, _, _, .bind, _ | _, _, _, _, .int, _ | _, _, _, _, .bool, _ | _, _, _, _, .str, _
  | _, _, _, _, .unit, _ => rfl
  | _, _, _, _, .tuple h, .tuple hf => by simp only [WPat.read, elementsOf, readAll_finds h hf]; rfl
  | _, _, _, _, .record h, .record hR _ _ hf => by
    simp only [WPat.read, WPat.fieldsOf, hR, ↓reduceIte, readFields_finds h hf]; rfl
  | _, _, _, _, .name h, .variant hT _ hC hf => by
    simp only [WPat.read, variantOf_fits hT hC, readAll_finds h hf]; rfl
  | _, _, _, _, .variant h, .variant hT _ hC hf => by
    simp only [WPat.read, payloadOf, variantOf_fits hT hC, ↓reduceIte, readAll_finds h hf]; rfl
  | _, _, _, _, .or hp hq, .or hp' hq' _ => by simp only [WPat.read, read_finds hp hp', read_finds hq hq']; rfl
  | _, _, _, _, .list h, .list hf => by
    simp only [WPat.read, itemOf, h.length]
    have := readAll_finds (N := N) h hf
    rw [List.map_replicate] at this
    rw [this]; rfl

theorem readAll_finds {N : Name → Option InScope} : ∀ {ws : List WPat} {ps : List Pattern} {τs σs : List Ty},
    AllByVariants ws ps → PatsFit D ps τs σs → WPat.readAll D N (τs.map some) ws = .ok ps
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons h hs, .cons hf hfs => by
    simp only [List.map_cons, WPat.readAll, read_finds h hf, readAll_finds hs hfs]; rfl

theorem readFields_finds {N : Name → Option InScope} {declared : List (Name × Ty)} :
    ∀ {ws : List (Name × WPat)} {ps : List (Name × Pattern)} {σs : List Ty},
      FieldsByVariants ws ps → FieldPatsFit D declared ps σs → WPat.readFields D N declared ws = .ok ps
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h hs, .cons hl hf hfs => by
    simp only [WPat.readFields, hl, read_finds h hf, readFields_finds hs hfs]; rfl

end

mutual

/-- E0211 is at a name that nothing in scope has (patterns.unknown-variants). -/
theorem read_unknown {N : Name → Option InScope} {V : Name} : ∀ {w : WPat} {τ : Option Ty},
    w.read D N τ = .error (.unknown V) → N V = none
  | .wild, _, h | .bind _, _, h | .int _, _, h | .bool _, _, h | .str _, _, h | .unit, _, h => by
    simp [WPat.read] at h
  | .tuple ps, τ, h => by
    rw [WPat.read] at h
    cases hp : WPat.readAll D N (elementsOf τ) ps with
    | error u => rw [hp] at h; cases h; exact readAll_unknown hp
    | ok => rw [hp] at h; cases h
  | .record R fs, τ, h => by
    rw [WPat.read] at h
    cases hp : WPat.readFields D N (WPat.fieldsOf D R τ) fs with
    | error u => rw [hp] at h; cases h; exact readFields_unknown hp
    | ok => rw [hp] at h; cases h
  | .name U ps, τ, h => by
    rw [WPat.read] at h
    split at h
    · rename_i T τs _
      cases hp : WPat.readAll D N (τs.map some) ps with
      | error u => rw [hp] at h; cases h; exact readAll_unknown hp
      | ok => rw [hp] at h; cases h
    · split at h
      · rename_i T _
        cases hp : WPat.readAll D N (declaredPayload D T U) ps with
        | error u => rw [hp] at h; cases h; exact readAll_unknown hp
        | ok => rw [hp] at h; cases h
      · split at h <;> cases h
      · cases h
      · cases h; assumption
  | .variant T U ps, τ, h => by
    rw [WPat.read] at h
    cases hp : WPat.readAll D N (payloadOf D τ T U) ps with
    | error u => rw [hp] at h; cases h; exact readAll_unknown hp
    | ok => rw [hp] at h; cases h
  | .or p q, τ, h => by
    rw [WPat.read] at h
    cases hp : p.read D N τ with
    | error u => rw [hp] at h; cases h; exact read_unknown hp
    | ok =>
      cases hq : q.read D N τ with
      | error u => rw [hp, hq] at h; cases h; exact read_unknown hq
      | ok => rw [hp, hq] at h; cases h
  | .list ps r, τ, h => by
    rw [WPat.read] at h
    cases hp : WPat.readAll D N (List.replicate ps.length (itemOf τ)) ps with
    | error u => rw [hp] at h; cases h; exact readAll_unknown hp
    | ok => rw [hp] at h; cases h

theorem readAll_unknown {N : Name → Option InScope} {V : Name} : ∀ {ws : List WPat} {τs : List (Option Ty)},
    WPat.readAll D N τs ws = .error (.unknown V) → N V = none
  | [], _, h => by simp [WPat.readAll] at h
  | p :: ps, τs, h => by
    have key : ∀ {τ τs'}, (do let p ← p.read D N τ; let ps ← WPat.readAll D N τs' ps; pure (p :: ps)) =
        Except.error (Unread.unknown V) → N V = none := by
      intro τ τs' h
      cases hp : p.read D N τ with
      | error u => rw [hp] at h; cases h; exact read_unknown hp
      | ok =>
        cases hq : WPat.readAll D N τs' ps with
        | error u => rw [hp, hq] at h; cases h; exact readAll_unknown hq
        | ok => rw [hp, hq] at h; cases h
    cases τs <;> exact key h

theorem readFields_unknown {N : Name → Option InScope} {declared : List (Name × Ty)} {V : Name} :
    ∀ {ws : List (Name × WPat)}, WPat.readFields D N declared ws = .error (.unknown V) → N V = none
  | [], h => by simp [WPat.readFields] at h
  | (f, p) :: fs, h => by
    rw [WPat.readFields] at h
    cases hp : p.read D N (declared.lookup f) with
    | error u => rw [hp] at h; cases h; exact read_unknown hp
    | ok =>
      cases hq : WPat.readFields D N declared fs with
      | error u => rw [hp, hq] at h; cases h; exact readFields_unknown hq
      | ok => rw [hp, hq] at h; cases h

end

mutual

/-- A pattern that is read is read as the same one with more names in scope. -/
theorem read_mono {N N' : Name → Option InScope} (hN : ∀ V i, N V = some i → N' V = some i) :
    ∀ {w : WPat} {τ : Option Ty} {p : Pattern}, w.read D N τ = .ok p → w.read D N' τ = .ok p
  | .wild, _, _, h | .bind _, _, _, h | .int _, _, _, h | .bool _, _, _, h | .str _, _, _, h | .unit, _, _, h => by
    simpa only [WPat.read] using h
  | .tuple ps, τ, p, h => by
    rw [WPat.read] at h ⊢
    cases hp : WPat.readAll D N (elementsOf τ) ps with
    | error => rw [hp] at h; cases h
    | ok => rw [hp] at h; rw [readAll_mono hN hp]; exact h
  | .record R fs, τ, p, h => by
    rw [WPat.read] at h ⊢
    cases hp : WPat.readFields D N (WPat.fieldsOf D R τ) fs with
    | error => rw [hp] at h; cases h
    | ok => rw [hp] at h; rw [readFields_mono hN hp]; exact h
  | .name U ps, τ, p, h => by
    rw [WPat.read] at h ⊢
    split at h
    · rename_i T τs hv
      cases hp : WPat.readAll D N (τs.map some) ps with
      | error => rw [hp] at h; cases h
      | ok => rw [hp] at h; simp only [readAll_mono hN hp]; exact h
    · split at h
      · rename_i T hs
        cases hp : WPat.readAll D N (declaredPayload D T U) ps with
        | error => rw [hp] at h; cases h
        | ok => rw [hp] at h; simp only [hN _ _ hs, readAll_mono hN hp]; exact h
      · rename_i v hs; simp only [hN _ _ hs]; exact h
      · rename_i hs; simp only [hN _ _ hs]; exact h
      · cases h
  | .variant T U ps, τ, p, h => by
    rw [WPat.read] at h ⊢
    cases hp : WPat.readAll D N (payloadOf D τ T U) ps with
    | error => rw [hp] at h; cases h
    | ok => rw [hp] at h; rw [readAll_mono hN hp]; exact h
  | .or q r, τ, p, h => by
    rw [WPat.read] at h ⊢
    cases hp : q.read D N τ with
    | error => rw [hp] at h; cases h
    | ok =>
      cases hq : r.read D N τ with
      | error => rw [hp, hq] at h; cases h
      | ok => rw [hp, hq] at h; rw [read_mono hN hp, read_mono hN hq]; exact h
  | .list ps r, τ, p, h => by
    rw [WPat.read] at h ⊢
    cases hp : WPat.readAll D N (List.replicate ps.length (itemOf τ)) ps with
    | error => rw [hp] at h; cases h
    | ok => rw [hp] at h; rw [readAll_mono hN hp]; exact h

theorem readAll_mono {N N' : Name → Option InScope} (hN : ∀ V i, N V = some i → N' V = some i) :
    ∀ {ws : List WPat} {τs : List (Option Ty)} {ps : List Pattern},
      WPat.readAll D N τs ws = .ok ps → WPat.readAll D N' τs ws = .ok ps
  | [], _, _, h => by simpa only [WPat.readAll] using h
  | p :: ps, τs, qs, h => by
    have key : ∀ {τ τs'}, (do let p ← p.read D N τ; let ps ← WPat.readAll D N τs' ps; pure (p :: ps)) = Except.ok qs →
        (do let p ← p.read D N' τ; let ps ← WPat.readAll D N' τs' ps; pure (p :: ps)) = Except.ok qs := by
      intro τ τs' h
      cases hp : p.read D N τ with
      | error => rw [hp] at h; cases h
      | ok =>
        cases hq : WPat.readAll D N τs' ps with
        | error => rw [hp, hq] at h; cases h
        | ok => rw [hp, hq] at h; rw [read_mono hN hp, readAll_mono hN hq]; exact h
    cases τs <;> exact key h

theorem readFields_mono {N N' : Name → Option InScope} (hN : ∀ V i, N V = some i → N' V = some i)
    {declared : List (Name × Ty)} : ∀ {ws : List (Name × WPat)} {ps : List (Name × Pattern)},
      WPat.readFields D N declared ws = .ok ps → WPat.readFields D N' declared ws = .ok ps
  | [], _, h => by simpa only [WPat.readFields] using h
  | (f, p) :: fs, qs, h => by
    rw [WPat.readFields] at h ⊢
    cases hp : p.read D N (declared.lookup f) with
    | error => rw [hp] at h; cases h
    | ok =>
      cases hq : WPat.readFields D N declared fs with
      | error => rw [hp, hq] at h; cases h
      | ok => rw [hp, hq] at h; rw [read_mono hN hp, readFields_mono hN hq]; exact h

end

/-- **E0211 refuses no pattern that could match** (patterns.unknown-variants): when a bare name is
none of the variants of the type and no name in scope, no choice of variants makes the pattern
one of that type. -/
theorem unknown_fits_nothing {N : Name → Option InScope} {w : WPat} {τ : Ty} {V : Name}
    (h : w.read D N (some τ) = .error (.unknown V)) {p : Pattern} (hw : ByVariants w p) {σs : List Ty} :
    ¬ PatFits D p τ σs := fun hf => by
  rw [read_finds hw hf] at h; cases h

end Stilt.Coverage
