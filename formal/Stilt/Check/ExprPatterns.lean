import Stilt.Check.ExprEq
import Stilt.Check.ExprTypes
import Stilt.Exhaustive.Decide

/-!
# Patterns

The types of the names that a pattern binds at a type (`fitPattern`, patterns.pattern-types),
whether a pattern is irrefutable (`irrefutable`, patterns.irrefutable-positions), and that the arms
of a `match` cover its scrutinee's type (`covers?`, patterns.non-exhaustive-matches). A let-else asks
for a pattern that is refutable, so the second is a decision that finds every irrefutable pattern.
-/

namespace Stilt.Check

variable (D : Decls)

/-! ## The types of binders -/

mutual

/-- The types of the names that a pattern binds when it matches a value of type `τ`. -/
def fitPattern : (p : Pattern) → (τ : Ty) → Except Reason { σs : List Ty // PatFits D p τ σs }
  | .wild, _ => .ok ⟨[], .wild⟩
  | .bind _, τ => .ok ⟨[τ], .bind⟩
  | .int n, .int k =>
    if h : k.Contains n then .ok ⟨[], .int h⟩ else .error s!"`{tyText (.int k)}` doesn't hold {n}"
  | .bool _, .bool => .ok ⟨[], .bool⟩
  | .str _, .str => .ok ⟨[], .str⟩
  | .unit, .unit => .ok ⟨[], .unit⟩
  | .tuple ps, .tuple τs => do let ⟨σs, h⟩ ← fitPatterns ps τs; return ⟨σs, .tuple h⟩
  | .record R fps, .record R' args =>
    match hr : D.record? R with
    | none => .error s!"`{R}` is no record"
    | some r =>
      if h : R' = R ∧ args.length = r.typeParams.length ∧ (fps.map Prod.fst).Nodup then do
        let ⟨σs, hs⟩ ← fitFieldPatterns (r.fieldsAt args) fps
        return ⟨σs, by rw [h.1]; exact .record hr h.2.1 h.2.2 hs⟩
      else .error s!"a record pattern of `{R}` on `{tyText (.record R' args)}`"
  | .variant T C ps, .variant T' args =>
    match ht : D.variant? T with
    | none => .error s!"`{T}` is no variant type"
    | some t =>
      match hc : (t.ctorsAt args).lookup C with
      | none => .error s!"`{T}` has no variant `{C}`"
      | some τs =>
        if h : T' = T ∧ args.length = t.typeParams.length then do
          let ⟨σs, hs⟩ ← fitPatterns ps τs
          return ⟨σs, by rw [h.1]; exact .variant ht h.2 hc hs⟩
        else .error s!"a pattern of `{T}` on `{tyText (.variant T' args)}`"
  | .or p q, τ => do
    let ⟨σs, hp⟩ ← fitPattern p τ
    let ⟨σs', hq⟩ ← fitPattern q τ
    if h : σs' = σs ∧ q.binders = p.binders then return ⟨σs, .or hp (h.1 ▸ hq) h.2⟩
    else throw "the alternatives of an or-pattern bind other names or types"
  | .list ps r, .list τ => do
    let ⟨_, h⟩ ← fitPatterns ps (List.replicate ps.length τ)
    return ⟨_, .list (r := r) h⟩
  | .const C v, τ =>
    match hc : D.const? C with
    | none => .error s!"`{C}` is no constant"
    | some c => do
      let ⟨σs, hv⟩ ← fitPattern v τ
      if h : c.type = τ ∧ D.holds D.eqWritten c.type = false ∧ σs = [] then
        match hp : D.constPattern C with
        | none => throw s!"the constant `{C}` has no value that a pattern can match"
        | some v' =>
          match samePattern v' v with
          | some ⟨e⟩ => return ⟨[], .const hc h.1 h.2.1 (by rw [hp, e]) (h.2.2 ▸ hv)⟩
          | none => throw s!"the pattern of the constant `{C}` isn't its value"
      else throw s!"the constant `{C}` is no pattern of `{tyText τ}`"
  | _, τ => .error s!"a pattern that no value of `{tyText τ}` has the form of"

/-- The types of the names that patterns bind, position by position. -/
def fitPatterns : (ps : List Pattern) → (τs : List Ty) →
    Except Reason { σs : List Ty // PatsFit D ps τs σs }
  | [], [] => .ok ⟨[], .nil⟩
  | p :: ps, τ :: τs => do
    let ⟨σs, h⟩ ← fitPattern p τ
    let ⟨σs', hs⟩ ← fitPatterns ps τs
    return ⟨σs ++ σs', .cons h hs⟩
  | _, _ => .error "another number of patterns than of parts"

/-- The types of the names that a record pattern's fields bind. -/
def fitFieldPatterns (declared : List (Name × Ty)) : (fps : List (Name × Pattern)) →
    Except Reason { σs : List Ty // FieldPatsFit D declared fps σs }
  | [] => .ok ⟨[], .nil⟩
  | (f, p) :: fps =>
    match hf : declared.lookup f with
    | none => .error s!"the record has no field `{f}`"
    | some τ => do
      let ⟨σs, h⟩ ← fitPattern p τ
      let ⟨σs', hs⟩ ← fitFieldPatterns declared fps
      return ⟨σs ++ σs', .cons hf h hs⟩

end

/-! ## Irrefutable patterns -/

mutual

/-- Whether a pattern is irrefutable. -/
def irrefutable : Pattern → Bool
  | .wild | .bind _ | .unit => true
  | .tuple ps => allIrrefutable ps
  | .record _ fps => fieldsIrrefutable fps
  | .variant T _ ps => (D.variant? T).any (·.ctors.length == 1) && allIrrefutable ps
  | .list ps r => ps.isEmpty && r != .exact
  | .or p q => irrefutable p || irrefutable q
  | .int _ | .bool _ | .str _ | .const .. => false

/-- Whether every pattern is irrefutable. -/
def allIrrefutable : List Pattern → Bool
  | [] => true
  | p :: ps => irrefutable p && allIrrefutable ps

/-- Whether every field's pattern is irrefutable. -/
def fieldsIrrefutable : List (Name × Pattern) → Bool
  | [] => true
  | (_, p) :: fps => irrefutable p && fieldsIrrefutable fps

end

theorem allIrrefutable_of : ∀ {ps : List Pattern}, (∀ p ∈ ps, irrefutable D p = true) →
    allIrrefutable D ps = true
  | [], _ => rfl
  | p :: ps, h => by
    rw [allIrrefutable, h p (.head _), allIrrefutable_of fun q hq => h q (.tail _ hq)]; rfl

theorem fieldsIrrefutable_of : ∀ {fps : List (Name × Pattern)},
    (∀ f ∈ fps, irrefutable D f.2 = true) → fieldsIrrefutable D fps = true
  | [], _ => rfl
  | f :: fps, h => by
    rw [fieldsIrrefutable, h f (.head _), fieldsIrrefutable_of fun q hq => h q (.tail _ hq)]; rfl

/-- The decision finds every irrefutable pattern, so what it says no to is refutable. -/
theorem irrefutable_of {p : Pattern} (h : p.Irrefutable D) : irrefutable D p = true := by
  induction h with
  | wild | bind | unit => rfl
  | tuple _ ih => exact allIrrefutable_of D ih
  | record _ ih => exact fieldsIrrefutable_of D ih
  | variant ht hc _ ih => simp [irrefutable, ht, hc, allIrrefutable_of D ih]
  | rest hr => simp [irrefutable, hr]
  | orLeft _ ih => simp [irrefutable, ih]
  | orRight _ ih => simp [irrefutable, ih]

/-- That a pattern is refutable, as a let-else asks. -/
def refutable? (p : Pattern) : Checked (¬ p.Irrefutable D) :=
  if h : irrefutable D p = false then .ok ⟨fun hp => by rw [irrefutable_of D hp] at h; cases h⟩
  else .error "a let-else whose pattern is irrefutable"

/-! ## Exhaustive matches -/

/-- Whether a row's first pattern matches anything without a look at the value. -/
def looksAway : List Pattern → Bool
  | .wild :: _ | .bind _ :: _ | [] => true
  | _ => false

/-! ### Rows that others make useless -/

theorem specialize_mono {f : Spec} {P Q : Rows} (h : ∀ r ∈ P, r ∈ Q) :
    ∀ r ∈ specialize f P, r ∈ specialize f Q := by
  intro r hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
  exact List.mem_flatMap.2 ⟨p, h p hp, hr⟩

/-- More rows cover what fewer cover. -/
theorem _root_.Stilt.Exhaustive.mono {P : Rows} {τs : List Ty} (h : Exhaustive D P τs) :
    ∀ {Q : Rows}, (∀ r ∈ P, r ∈ Q) → Exhaustive D Q τs := by
  induction h with
  | done h => exact fun hQ => .done (hQ _ h)
  | empty h => exact fun _ => .empty h
  | default _ ih => exact fun hQ => .default (ih (specialize_mono hQ))
  | bool _ _ ht hf => exact fun hQ => .bool (ht (specialize_mono hQ)) (hf (specialize_mono hQ))
  | unit _ ih => exact fun hQ => .unit (ih (specialize_mono hQ))
  | tuple _ ih => exact fun hQ => .tuple (ih (specialize_mono hQ))
  | record hr hl _ ih => exact fun hQ => .record hr hl (ih (specialize_mono hQ))
  | variant ht hl _ ih => exact fun hQ => .variant ht hl fun c hc => ih c hc (specialize_mono hQ)
  | list m _ _ hs hl =>
    exact fun hQ => .list m (fun n hn => hs n hn (specialize_mono hQ)) (hl (specialize_mono hQ))

mutual

/-- Whether the first pattern matches every value that the second matches, `false` where the shapes
don't tell. -/
def subsumes : (p q : Pattern) → Bool
  | .wild, _ | .bind _, _ | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int m, .int n => m == n
  | .str s, .str t => s == t
  | .tuple ps, .tuple qs => subsumeAll ps qs
  | .variant _ C ps, .variant _ E qs => C == E && subsumeAll ps qs
  | .or p p', q => subsumes p q || subsumes p' q
  | _, _ => false

/-- Whether each pattern of a row matches what the other's at its position matches. -/
def subsumeAll : (ps qs : List Pattern) → Bool
  | [], [] => true
  | p :: ps, q :: qs => subsumes p q && subsumeAll ps qs
  | _, _ => false

end

/-- The rows that no row before them subsumes, where `seen` are the rows kept so far. A row that goes
adds nothing to those that stay, but only that each row kept is one of `P` is proved, which is what
`cover?` needs. -/
def useful : (seen P : Rows) → { Q : Rows // ∀ r ∈ Q, r ∈ P }
  | _, [] => ⟨[], nofun⟩
  | seen, r :: P =>
    if seen.any (subsumeAll · r) then
      let ⟨Q, h⟩ := useful seen P
      ⟨Q, fun q hq => .tail _ (h q hq)⟩
    else
      let ⟨Q, h⟩ := useful (r :: seen) P
      ⟨r :: Q, fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact .head _
        · exact .tail _ (h q hq)⟩

/-! ### The algorithm -/

/-- That the rows cover the values of the type `τ` in their first column, split by its
constructors, and those of the types `τs` in the others, which `cover` checks. -/
def splitColumn (cover : (P : Rows) → (τs : List Ty) → Checked (Exhaustive D P τs)) (P : Rows)
    (τs : List Ty) : (τ : Ty) → Checked (Exhaustive D P (τ :: τs))
  | .bool => do
    let ⟨ht⟩ ← cover (specialize (boolRow true) P) τs
    let ⟨hf⟩ ← cover (specialize (boolRow false) P) τs
    return ⟨.bool ht hf⟩
  | .unit => do let ⟨h⟩ ← cover (specialize unitRow P) τs; return ⟨.unit h⟩
  | .tuple σs => do
    let ⟨h⟩ ← cover (specialize (tupleRow σs.length) P) (σs ++ τs)
    return ⟨.tuple h⟩
  | .record R args =>
    match hr : D.record? R with
    | none => .error s!"`{R}` is no record"
    | some r => do
      let ⟨hl⟩ ← Checked.of (args.length = r.typeParams.length) fun _ => s!"`{R}` at other arguments"
      let ⟨h⟩ ← cover (specialize (recordRow (r.fields.map Prod.fst)) P)
        ((r.fieldsAt args).map Prod.snd ++ τs)
      return ⟨.record hr hl h⟩
  | .variant T args =>
    match ht : D.variant? T with
    | none => .error s!"`{T}` is no variant type"
    | some t => do
      let ⟨hl⟩ ← Checked.of (args.length = t.typeParams.length) fun _ => s!"`{T}` at other arguments"
      let ⟨h⟩ ← Checked.all (P := fun c : Name × List Ty =>
          Exhaustive D (specialize (variantRow c.1 c.2.length) P) (c.2 ++ τs))
        (fun c => cover (specialize (variantRow c.1 c.2.length) P) (c.2 ++ τs)) (t.ctorsAt args)
      return ⟨.variant ht hl h⟩
  | .list σ => do
    let m := firstListed P
    let ⟨hs⟩ ← Checked.all (P := fun k =>
        Exhaustive D (specialize (listRow k false) P) (List.replicate k σ ++ τs))
      (fun k => cover (specialize (listRow k false) P) (List.replicate k σ ++ τs)) (List.range (m + 1))
    let ⟨h⟩ ← cover (specialize (listRow m true) P) (List.replicate m σ ++ τs)
    return ⟨.list m (fun k hk => hs k (List.mem_range.2 (Nat.lt_succ_of_le hk))) h⟩
  | _ => do let ⟨h⟩ ← cover (specialize defaultRow P) τs; return ⟨.default h⟩

/-- That the rows cover every vector of values of the types `τs`, by the usefulness algorithm
(patterns.algorithm) in at most `fuel` columns. `exhaustive` splits every column by the constructors
of its type, which on a recursive type has no end but its fuel; this one splits a column only where a
row looks at it, and takes the default matrix otherwise. Before a split it drops the rows that
another makes useless, without which many columns of two arms each would double the work at every one. -/
def cover? : (fuel : Nat) → (P : Rows) → (τs : List Ty) → Checked (Exhaustive D P τs)
  | 0, _, _ => .error "patterns that nest too deep"
  | _ + 1, P, [] =>
    if h : P.any List.isEmpty = true then
      .ok ⟨by
        obtain ⟨r, hr, he⟩ := List.any_eq_true.1 h
        exact .done (List.isEmpty_iff.1 he ▸ hr)⟩
    else .error "values that no arm matches"
  | n + 1, P, τ :: τs =>
    if hu : D.uninhabited τ = true then .ok ⟨.empty (Decls.uninhabited_sound hu)⟩
    else if P.all looksAway then do
      let ⟨h⟩ ← cover? n (specialize defaultRow P) τs
      return ⟨.default h⟩
    else do
      let ⟨Q, hQ⟩ := useful [] P
      let ⟨h⟩ ← splitColumn D (cover? n) Q τs τ
      return ⟨h.mono D hQ⟩

/-- The most columns that the check of a `match` goes through. -/
def coverFuel : Nat := 10000

/-- That the arms of a `match` cover every value of the scrutinee's type. -/
def covers? (arms : List Arm) (σ : Ty) : Checked (Exhaustive D (armRows arms) [σ]) :=
  (cover? D coverFuel (armRows arms) [σ]).mapError fun why =>
    s!"a `match` that doesn't cover `{tyText σ}`: {why}"

end Stilt.Check
