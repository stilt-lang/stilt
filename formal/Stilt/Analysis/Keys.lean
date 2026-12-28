import Stilt.Analysis.Arms

/-!
# Keys of maps

Which keys of which maps the analysis knows present (facts.map-keys), as the term `.has m k` of
a map binding `m` and a key `k`, a binding or a literal, whose value is 1 where the map that `m`
holds has the key and 0 otherwise: a key is present where the facts bound that term below by 1.
The term reads `m` and the key's binding, so every write of either drops what the facts say of
it, as a new version of a binding does. `m.contains(k)` makes the key present where it is true
(`keyRes`); a store `m = m.insert(k, v)`, as the export writes `m.insert(k, v)`, makes `k`
present, and keeps the keys present before it whose bindings the store doesn't write
(`storeKeys`); and a read `m[k]` of a present key is proved (`keyProved`).
-/

namespace Stilt

/-- The fact that the map `m` holds has the key `k`: `0 − has ≤ −1`. -/
def Diff.present (m : Name) (k : KeyTerm) : Diff := ⟨.zero, .has m k, -1⟩

/-- Whether the facts say that the map `m` holds has the key `k`. -/
def Facts.hasKey (F : Facts) (m : Name) (k : KeyTerm) : Bool :=
  (F.bound .zero (.has m k)).any (· ≤ -1)

/-- What an assignment gives: the facts `G` where it ends, and the jumps of its value `r`. -/
def assignRes (G : Facts) (r : Res) : Res :=
  { post := G, tt := G, ff := G, brk := r.brk, cont := r.cont, ok := r.ok }

/-- What an operation gives, with `m.contains(k)`, for `m` a binding and `k` a binding or a
literal, making the key present where it is true (facts.conditions, facts.map-keys). -/
def keyRes (o : Op) (es : List Expr) (r : Res) : Res :=
  match o, es with
  | .map .contains, [.var m, k] =>
    match k.keyTerm? with
    | some kt => { r with tt := r.tt.insert (Diff.present m kt) }
    | none => r
  | _, _ => r

theorem keyRes_ok (o : Op) (es : List Expr) (r : Res) : (keyRes o es r).ok = r.ok := by
  unfold keyRes
  split
  · split <;> rfl
  · rfl

/-- The keys of the map `x` present before a store into it that stay present: those whose
binding is neither `x` nor one that the stored value writes (facts.map-keys). -/
def keptKeys (F : Facts) (x : Name) (W : List Name) : List Diff :=
  F.diffs.filterMap fun d =>
    match d.t, d.u with
    | .zero, .has m k =>
      if m = x ∧ d.c ≤ -1 ∧ x ∉ k.reads ∧ (∀ y ∈ k.reads, y ∉ W) then some (Diff.present x k)
      else none
    | _, _ => none

/-- The facts after `x = val`, `G` and, for a store `x = x.insert(k, v)` of a key `k` that
neither `x` nor `v` writes, `k` present and the keys present before that stay so
(facts.map-keys): the map that the store gives `x` has every key the map before had, and `k`. -/
def storeKeys (F : Facts) (x : Name) (val : Expr) (G : Facts) : Facts :=
  match (Expr.assign ⟨x, []⟩ val).storedKey?, val with
  | some (_, kt), .op (.map .insert) [_, _, v] =>
    (G.insert (Diff.present x kt)).insertAll (keptKeys F x v.writes)
  | _, _ => G

/-- The keys that a binding of `x` to the integer binding `y` makes present: the key `x` of each
map that has the key `y`, the same key, since an integer key is its value's linear form, which the
two share (facts.map-keys). -/
def aliasedKeys (F : Facts) (x y : Name) : List Diff :=
  F.diffs.filterMap fun d =>
    match d.t, d.u with
    | .zero, .has m (.var z) =>
      if z = y ∧ m ≠ x ∧ d.c ≤ -1 then some (Diff.present m (.var x)) else none
    | _, _ => none

/-- The facts a binding `x: τ = init` starts its scope with, from `G`: for `τ` an integer type
and `init` a binding, the keys it makes present (`aliasedKeys`). -/
def aliasKeys (F : Facts) (x : Name) (τ : Ty) (init : Expr) (G : Facts) : Facts :=
  match τ, init with
  | .int _, .var y => G.insertAll (aliasedKeys F x y)
  | _, _ => G

/-- Whether the analysis proves that `m[k]` can't panic with the kind `k`: a read of a key, a
binding or a literal, that the facts where `m` is evaluated, those before the read, know present
(facts.map-keys). -/
def keyProved (F : Facts) (o : Op) (es : List Expr) (kind : PanicKind) : Bool :=
  match o, es with
  | .map .index, [.var m, e] =>
    match e.keyTerm? with
    | some kt => kind == .missingKey && F.hasKey m kt
    | none => false
  | _, _ => false

end Stilt
