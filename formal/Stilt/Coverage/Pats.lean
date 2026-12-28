import Stilt.Matching
import Stilt.Coverage.Valued

/-!
# Patterns as the algorithm reads them

The constructors of patterns.algorithm (`Ctor`), a pattern as a constructor over patterns
(`Pat`), what each matches (`Pat.matches`), and the constructors of a type with the types of
their fields (`HasCtor`, `ctorsOf`).

`ctorsOf D τ` lists the constructors that can build a value of `τ`, when they are finitely many:
one whose field's type has no values isn't among them (patterns.types-without-values). It gives
`none` for the types whose constructors the algorithm doesn't list: integers and strings, which
patterns.algorithm calls infinitely many, floats, lists, whose lengths `listCases` splits, and
the types of which only `_` and a binding are patterns.
-/

namespace Stilt.Coverage

/-- A constructor of values (patterns.algorithm). -/
inductive Ctor where
  | variant (type ctor : Name)
  /-- A record's one constructor, with the names of its fields in the order declared. -/
  | record (type : Name) (fields : List Name)
  | tuple (size : Nat)
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  /-- A list of exactly `n` elements. -/
  | len (n : Nat)
  /-- Every list of at least `n` elements, once no pattern tells their lengths apart. -/
  | atLeast (n : Nat)
  deriving DecidableEq, Repr

/-- The parts of a value that a constructor built, or none if another did. -/
def Ctor.opens : Ctor → Value → Option (List Value)
  | .variant _ C, .variant _ C' vs => if C = C' then some vs else none
  | .record _ names, .record _ fields =>
    if fields.map Prod.fst = names then some (fields.map Prod.snd) else none
  | .tuple n, .record _ fields => if fields.length = n then some (fields.map Prod.snd) else none
  | .unit, .unit => some []
  | .bool b, .bool c => if b = c then some [] else none
  | .int n, .int m => if n = m then some [] else none
  | .str s, .str t => if s = t then some [] else none
  | .len n, .list vs => if vs.length = n then some vs else none
  | .atLeast n, .list vs => if n ≤ vs.length then some (vs.take n) else none
  | _, _ => none

/-- A pattern as the algorithm reads it. -/
inductive Pat where
  | wild
  | ctor (c : Ctor) (ps : List Pat)
  /-- `[p₁, …, pₙ, ..]`, the lists of at least `n` elements. -/
  | «prefix» (ps : List Pat)
  | or (p q : Pat)
  /-- A value that none of these constructors builds. Only a witness holds one, where the
  message writes `_`: an integer or a string that no pattern of its column names. -/
  | other (ks : List Ctor)

mutual

/-- Whether a pattern matches a value. -/
def Pat.matches : Pat → Value → Bool
  | .wild, _ => true
  | .ctor c ps, v =>
    match c.opens v with
    | some ws => matchesAll ps ws
    | none => false
  | .prefix ps, .list vs => matchesAll ps (vs.take ps.length)
  | .prefix _, _ => false
  | .or p q, v => p.matches v || q.matches v
  | .other ks, v => ks.all fun k => (k.opens v).isNone

/-- Whether patterns match values position by position. -/
def matchesAll : List Pat → List Value → Bool
  | [], [] => true
  | p :: ps, v :: vs => p.matches v && matchesAll ps vs
  | _, _ => false

end

/-- `n` wildcards. -/
def wilds (n : Nat) : List Pat := List.replicate n .wild

def Pat.isWild : Pat → Bool
  | .wild => true
  | _ => false

theorem Pat.eq_wild {p : Pat} (h : p.isWild = true) : p = .wild := by
  cases p <;> simp_all [Pat.isWild]

theorem matchesAll_length : ∀ {ps : List Pat} {vs : List Value}, matchesAll ps vs = true →
    ps.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [matchesAll, Bool.and_eq_true] at h
    simp [matchesAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [matchesAll] at h

theorem matchesAll_append : ∀ {ps : List Pat} {ws : List Value} (qs : List Pat) (vs : List Value),
    ps.length = ws.length → matchesAll (ps ++ qs) (ws ++ vs) = (matchesAll ps ws && matchesAll qs vs)
  | [], [], _, _, _ => by simp [matchesAll]
  | p :: ps, w :: ws, qs, vs, h => by
    simp only [List.cons_append, matchesAll, matchesAll_append qs vs (by simpa using h),
      Bool.and_assoc]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h

@[simp] theorem length_wilds (n : Nat) : (wilds n).length = n := by simp [wilds]

theorem matchesAll_wilds : ∀ (ws : List Value), matchesAll (wilds ws.length) ws = true
  | [] => rfl
  | _ :: ws => by
    simpa only [wilds, List.length_cons, List.replicate_succ, matchesAll, Pat.matches,
      Bool.true_and] using matchesAll_wilds ws

theorem matchesAll_allWild : ∀ {ps : List Pat} {vs : List Value}, ps.all Pat.isWild = true →
    ps.length = vs.length → matchesAll ps vs = true
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, h, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [matchesAll, Pat.eq_wild h.1, Pat.matches,
      matchesAll_allWild (ps := ps) (vs := vs) h.2 (by simpa using hl)]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => nomatch hl

/-! ## The constructors of a type -/

/-- The constructor `c` builds values of the type from values of the types `us`. -/
inductive HasCtor (D : Decls) : Ty → Ctor → List Ty → Prop
  | bool {b : Bool} : HasCtor D .bool (.bool b) []
  | unit : HasCtor D .unit .unit []
  | tuple {τs : List Ty} : HasCtor D (.tuple τs) (.tuple τs.length) τs
  | record {R : Name} {args : List Ty} {r : RecordDecl} :
      D.record? R = some r → args.length = r.typeParams.length →
      HasCtor D (.record R args) (.record R (r.fields.map Prod.fst)) ((r.fieldsAt args).map Prod.snd)
  | variant {T : Name} {args : List Ty} {t : VariantDecl} {C : Name} {us : List Ty} :
      D.variant? T = some t → args.length = t.typeParams.length →
      (t.ctorsAt args).lookup C = some us → HasCtor D (.variant T args) (.variant T C) us
  /-- A literal is a constructor of an integer type that holds it. -/
  | int {k : IntTy} {n : Int} : k.Contains n → HasCtor D (.int k) (.int n) []
  | str {s : String} : HasCtor D .str (.str s) []
  | list {σ : Ty} {n : Nat} : HasCtor D (.list σ) (.len n) (List.replicate n σ)

/-- The types of a constructor's fields, at a type it builds values of. -/
def fieldsOf (D : Decls) : Ty → Ctor → List Ty
  | .tuple τs, .tuple _ => τs
  | .record R args, .record _ _ =>
    match D.record? R with
    | some r => (r.fieldsAt args).map Prod.snd
    | none => []
  | .variant T args, .variant _ C =>
    match D.variant? T with
    | some t => ((t.ctorsAt args).lookup C).getD []
    | none => []
  | .list σ, .len n | .list σ, .atLeast n => List.replicate n σ
  | _, _ => []

theorem HasCtor.fieldsOf {D : Decls} {τ : Ty} {c : Ctor} {us : List Ty} (h : HasCtor D τ c us) :
    fieldsOf D τ c = us := by
  cases h <;> simp_all [Coverage.fieldsOf]

/-- The constructors whose fields' types all have values, the only ones that build any. -/
def live (D : Decls) (cs : List (Ctor × List Ty)) : List (Ctor × List Ty) :=
  cs.filter fun c => c.2.all D.valued

/-- The constructors that build the values of a type, with the types of their fields, in the
order declared, when the algorithm lists them. -/
def ctorsOf (D : Decls) : Ty → Option (List (Ctor × List Ty))
  | .bool => some [(.bool false, []), (.bool true, [])]
  | .unit => some [(.unit, [])]
  | .never | .value _ => some []
  | .tuple τs => some (live D [(.tuple τs.length, τs)])
  | .record R args =>
    match D.record? R with
    | some r => if args.length = r.typeParams.length then
        some (live D [(.record R (r.fields.map Prod.fst), (r.fieldsAt args).map Prod.snd)])
      else some []
    | none => some []
  | .variant T args =>
    match D.variant? T with
    | some t => if args.length = t.typeParams.length then
        some (live D ((t.ctorsAt args).map fun c => (.variant T c.1, c.2)))
      else some []
    | none => some []
  | _ => none

/-- No constructor of a type is listed twice, so a name stands for one payload. -/
def Decls.CtorsOnce (D : Decls) : Prop := ∀ t ∈ D.variants, (t.ctors.map Prod.fst).Nodup

theorem mem_live {D : Decls} {cs : List (Ctor × List Ty)} {c : Ctor × List Ty} :
    c ∈ live D cs ↔ c ∈ cs ∧ ∀ u ∈ c.2, Ty.Inhabited D u := by
  simp [live, List.mem_filter, List.all_eq_true, Decls.valued_iff]

private theorem lookup_mem_nodup {β : Type} : ∀ {l : List (Name × β)} {k : Name} {b : β},
    (l.map Prod.fst).Nodup → (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => nomatch h
  | (k', b') :: l, k, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with h | h
    · cases h; simp
    · have hk : k ≠ k' := fun hk => hnd.1 (hk ▸ List.mem_map_of_mem (f := Prod.fst) h)
      rw [List.lookup_cons, beq_false_of_ne hk]
      exact lookup_mem_nodup hnd.2 h

private theorem names_ctorsAt (t : VariantDecl) (args : List Ty) :
    (t.ctorsAt args).map Prod.fst = t.ctors.map Prod.fst := by
  simp [VariantDecl.ctorsAt, Function.comp_def]

/-- Each constructor listed is one of the type's, and its fields' types have values. -/
theorem ctorsOf_has {D : Decls} (hD : Decls.CtorsOnce D) {τ : Ty} {cs : List (Ctor × List Ty)}
    (h : ctorsOf D τ = some cs) {c : Ctor × List Ty} (hc : c ∈ cs) :
    HasCtor D τ c.1 c.2 ∧ ∀ u ∈ c.2, Ty.Inhabited D u := by
  cases τ <;> simp only [ctorsOf, Option.some.injEq, reduceCtorEq] at h
  case bool =>
    subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨.bool, by simp⟩
  case unit =>
    subst h
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨.unit, by simp⟩
  case never | value => subst h; exact nomatch hc
  case tuple =>
    subst h
    obtain ⟨hc, hl⟩ := mem_live.1 hc
    obtain rfl := List.mem_singleton.1 hc
    exact ⟨.tuple, hl⟩
  case record =>
    split at h
    · rename_i r hr
      split at h <;> cases h
      · rename_i hl
        obtain ⟨hc, hv⟩ := mem_live.1 hc
        obtain rfl := List.mem_singleton.1 hc
        exact ⟨.record hr hl, hv⟩
      · exact nomatch hc
    · cases h; exact nomatch hc
  case variant =>
    split at h
    · rename_i t ht
      split at h <;> cases h
      · rename_i hl
        obtain ⟨hc, hv⟩ := mem_live.1 hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        refine ⟨.variant ht hl (lookup_mem_nodup ?_ hc₀), hv⟩
        rw [names_ctorsAt]
        exact hD t (List.mem_of_find?_eq_some ht)
      · exact nomatch hc
    · cases h; exact nomatch hc

/-- A constructor of a type with listed constructors is listed when its fields' types have
values. -/
theorem HasCtor.listed {D : Decls} {τ : Ty} {cs : List (Ctor × List Ty)}
    (h : ctorsOf D τ = some cs) {c : Ctor} {us : List Ty} (hc : HasCtor D τ c us)
    (hv : ∀ u ∈ us, Ty.Inhabited D u) : (c, us) ∈ cs := by
  cases hc <;> simp only [ctorsOf, Option.some.injEq, reduceCtorEq] at h
  case bool b => subst h; cases b <;> simp
  case unit => subst h; simp
  case tuple => subst h; exact mem_live.2 ⟨by simp, hv⟩
  case record hr hl =>
    simp only [hr, hl, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact mem_live.2 ⟨by simp, hv⟩
  case variant ht hl hC =>
    simp only [ht, hl, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact mem_live.2 ⟨List.mem_map.2 ⟨_, mem_of_lookup hC, rfl⟩, hv⟩

/-- A type whose constructors aren't listed has values. -/
theorem inhabited_of_ctorsOf {D : Decls} {τ : Ty} (h : ctorsOf D τ = none) : Ty.Inhabited D τ := by
  cases τ <;> simp only [ctorsOf, reduceCtorEq] at h
  case record | variant => split at h <;> (try split at h) <;> cases h
  all_goals constructor

/-- A type with values and listed constructors has one. -/
theorem ctorsOf_ne_nil {D : Decls} {τ : Ty} {cs : List (Ctor × List Ty)}
    (h : ctorsOf D τ = some cs) (hτ : Ty.Inhabited D τ) : cs ≠ [] := by
  have key : ∀ {c us}, HasCtor D τ c us → (∀ u ∈ us, Ty.Inhabited D u) → cs ≠ [] :=
    fun hc hv => List.ne_nil_of_mem (hc.listed h hv)
  cases hτ <;> try (simp only [ctorsOf, reduceCtorEq] at h)
  case bool => exact key (HasCtor.bool (b := true)) (by simp)
  case unit => exact key .unit (by simp)
  case tuple hv => exact key .tuple hv
  case record hr hl hv =>
    refine key (.record hr hl) fun u hu => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact hv f hf
  case variant T args t c ht hl hc hv =>
    simp only [ht, hl, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact List.ne_nil_of_mem (mem_live.2 ⟨List.mem_map.2 ⟨c, hc, rfl⟩, hv⟩)

end Stilt.Coverage
