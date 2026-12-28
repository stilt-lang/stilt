import Stilt.Fuel
import Stilt.Panics.Kept
import Stilt.Staging.BlindRuns

/-!
# What a compiler knows of a run

`Known` is the variables whose values are known while the program is built: those that a
`comptime for`, or the pattern of a `comptime if let` or `comptime match`, binds from a static
value (meta.static-expressions). A frame `Holds` them. `BelowOn σ m m'` compares two steps from
the states whose frame holds `σ` only, as `Eval.Below` does from every state, and the lemmas here
carry it through the evaluator: what runs first writes no known variable, so what runs next still
starts from a frame that holds them.
-/

namespace Stilt.Staging

/-- Variables with the values they are known to have, the newest first. -/
abbrev Known := List (Name × Value)

/-- Known variables without those of some names, which a binder hides. -/
def Known.hide (σ : Known) (xs : List Name) : Known := σ.filter fun p => !xs.contains p.1

/-- A frame in which each known variable has its value. -/
def Holds (σ : Known) (fr : Copy.Frame) : Prop := ∀ x v, σ.lookup x = some v → fr.lookup x = some v

/-- Nothing known is written. -/
def Clear (σ : Known) (W : List Name) : Prop := ∀ p ∈ σ, p.1 ∉ W

theorem Known.lookup_hide (xs : List Name) (x : Name) : ∀ σ : Known,
    (σ.hide xs).lookup x = if xs.contains x then none else σ.lookup x
  | [] => by simp [Known.hide]
  | (y, v) :: σ => by
    have ih := Known.lookup_hide xs x σ
    unfold Known.hide at ih ⊢
    by_cases hy : xs.contains y = true
    · rw [List.filter_cons_of_neg (by simpa using hy), ih]
      by_cases hx : xs.contains x = true
      · rw [ite_eq_left hx, ite_eq_left hx]
      · have : (x == y) = false := by
          simp only [beq_eq_false_iff_ne]; rintro rfl; exact hx hy
        rw [ite_eq_right hx, ite_eq_right hx, List.lookup_cons, this]
    · rw [List.filter_cons_of_pos (by simpa using hy), List.lookup_cons, List.lookup_cons, ih]
      cases hxy : x == y with
      | true =>
        obtain rfl := beq_iff_eq.1 hxy
        exact (ite_eq_right hy).symm
      | false => rfl

theorem Holds.nil {fr : Copy.Frame} : Holds [] fr := fun _ _ h => by cases h

/-- A binder hides what was known of its name. -/
theorem Holds.hide {σ : Known} {fr : Copy.Frame} (h : Holds σ fr) (x : Name) (v : Value) :
    Holds (σ.hide [x]) ((x, v) :: fr) := fun y w hy => by
  rw [Known.lookup_hide] at hy
  split at hy
  · cases hy
  · rename_i hn
    have : (y == x) = false := by simpa using hn
    rw [List.lookup_cons, this]
    exact h y w hy

/-- A binder whose value is known. -/
theorem Holds.known {σ : Known} {fr : Copy.Frame} (h : Holds σ fr) (x : Name) (v : Value) :
    Holds ((x, v) :: σ.hide [x]) ((x, v) :: fr) := fun y w hy => by
  rw [List.lookup_cons] at hy
  cases hyx : y == x with
  | true => rw [hyx] at hy; rw [List.lookup_cons, hyx]; exact hy
  | false => rw [hyx] at hy; exact h.hide x v y w hy

theorem Holds.keeps {σ : Known} {W L : List Name} {fr fr' : Copy.Frame} (h : Holds σ fr)
    (hσ : Clear σ W) (hk : Frame.Keeps W L fr fr') : Holds σ fr' := fun x v hx => by
  rw [hk.lookup (hσ (x, v) (mem_of_lookup hx))]
  exact h x v hx

theorem Clear.mono {σ : Known} {W W' : List Name} (h : Clear σ W) (hs : W' ⊆ W) : Clear σ W' :=
  fun p hp hm => h p hp (hs hm)

theorem Clear.append {σ : Known} {W W' : List Name} : Clear σ (W ++ W') ↔ Clear σ W ∧ Clear σ W' :=
  ⟨fun h => ⟨h.mono (List.subset_append_left _ _), h.mono (List.subset_append_right _ _)⟩,
    fun h p hp hm => (List.mem_append.1 hm).elim (h.1 p hp) (h.2 p hp)⟩

theorem Clear.hide {σ : Known} {W : List Name} (h : Clear σ W) (xs : List Name) :
    Clear (σ.hide xs) W := fun p hp => h p (List.mem_filter.1 hp).1

theorem Clear.cons {σ : Known} {W : List Name} {x : Name} {v : Value} (h : Clear σ W)
    (hx : x ∉ W) : Clear ((x, v) :: σ) W := fun p hp => by
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hx
  · exact h p hp

theorem Clear.nil {W : List Name} : Clear [] W := fun _ h => by cases h

/-! ## Steps compared from the frames that hold what is known -/

variable {α β : Type} {wb : WriteBack}

/-- From each state whose frame holds `σ`, each outcome of `m` is the outcome of `m'`, or ran out
of fuel. -/
def BelowOn (σ : Known) (m m' : Eval Copy.State α) : Prop :=
  ∀ s : Copy.State, Holds σ s.1 → (m s).Below (m' s)

theorem below_trans : ∀ {o o' o'' : Outcome Copy.State α}, o.Below o' → o'.Below o'' → o.Below o''
  | .outOfFuel, _, _, _, _ => trivial
  | .performed _ _ _ _, .performed _ _ _ _, .performed _ _ _ _, h, h' => by
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl, rfl, h'⟩ := h'
    exact ⟨rfl, rfl, rfl, fun w x => below_trans (h w x) (h' w x)⟩
  | .performed .., .performed .., .done .., _, h' | .performed .., .performed .., .raised .., _, h'
  | .performed .., .performed .., .jumped .., _, h' | .performed .., .performed .., .panicked .., _, h'
  | .performed .., .performed .., .outOfFuel, _, h' | .performed .., .performed .., .stuck, _, h' =>
    h'.elim
  | .performed .., .done .., _, h, _ | .performed .., .raised .., _, h, _
  | .performed .., .jumped .., _, h, _ | .performed .., .panicked .., _, h, _
  | .performed .., .outOfFuel, _, h, _ | .performed .., .stuck, _, h, _ => h.elim
  | .done .., _, _, h, h' | .raised .., _, _, h, h' | .jumped .., _, _, h, h'
  | .panicked .., _, _, h, h' | .stuck, _, _, h, h' => by
    cases (show _ = _ from h); exact h'

theorem below_bind {σ : Known} {W L : List Name} {P : α → Prop}
    (hσ : Clear σ W) {fr : Copy.Frame} (hfr : Holds σ fr) {f f' : α → Copy.State → Outcome Copy.State β}
    (hf : ∀ a s, Holds σ s.1 → (f a s).Below (f' a s)) :
    ∀ {o o' : Outcome Copy.State α}, o.Below o' → o.Keeps W L P fr → (o.bind f).Below (o'.bind f')
  | .done a s, _, h, hk => by cases (show _ = _ from h); exact hf a s (hfr.keeps hσ hk.2)
  | .performed _ _ _ k, .performed _ _ _ k', h, hk => by
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨rfl, rfl, rfl, fun w x => below_bind hσ hfr hf (h w x) (hk.2 w x)⟩
  | .performed .., .done .., h, _ | .performed .., .raised .., h, _ | .performed .., .jumped .., h, _
  | .performed .., .panicked .., h, _ | .performed .., .outOfFuel, h, _ | .performed .., .stuck, h, _ =>
    h.elim
  | .outOfFuel, _, _, _ => trivial
  | .raised .., _, h, _ | .jumped .., _, h, _ | .panicked .., _, h, _ | .stuck, _, h, _ => by
    cases (show _ = _ from h); exact Outcome.Below.refl _

theorem below_handle {σ : Known} {W L : List Name} {P : α → Prop}
    (hσ : Clear σ W) {fr : Copy.Frame} (hfr : Holds σ fr) {f f' : Value → Copy.State → Outcome Copy.State α}
    (hf : ∀ a s, Holds σ s.1 → (f a s).Below (f' a s)) :
    ∀ {o o' : Outcome Copy.State α}, o.Below o' → o.Keeps W L P fr →
      (o.handle f).Below (o'.handle f')
  | .raised a s, _, h, hk => by cases (show _ = _ from h); exact hf a s (hfr.keeps hσ hk)
  | .performed _ _ _ k, .performed _ _ _ k', h, hk => by
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨rfl, rfl, rfl, fun w x => below_handle hσ hfr hf (h w x) (hk.2 w x)⟩
  | .performed .., .done .., h, _ | .performed .., .raised .., h, _ | .performed .., .jumped .., h, _
  | .performed .., .panicked .., h, _ | .performed .., .outOfFuel, h, _ | .performed .., .stuck, h, _ =>
    h.elim
  | .outOfFuel, _, _, _ => trivial
  | .done .., _, h, _ | .jumped .., _, h, _ | .panicked .., _, h, _ | .stuck, _, h, _ => by
    cases (show _ = _ from h); exact Outcome.Below.refl _

namespace BelowOn

variable {σ : Known} {W L : List Name} {P : α → Prop}

theorem of_below {m m' : Eval Copy.State α} (h : m.Below m') : BelowOn σ m m' := fun s _ => h s

theorem refl (m : Eval Copy.State α) : BelowOn σ m m := of_below (Eval.Below.refl m)

theorem trans_below {m m' m'' : Eval Copy.State α} (h : BelowOn σ m m') (h' : m'.Below m'') :
    BelowOn σ m m'' := fun s hs => below_trans (h s hs) (h' s)

theorem bind {m m' : Eval Copy.State α} {f f' : α → Eval Copy.State β} (hσ : Clear σ W)
    (hk : Eval.Keeps W L P m) (hm : BelowOn σ m m') (hf : ∀ a, BelowOn σ (f a) (f' a)) :
    BelowOn σ (m >>= f) (m' >>= f') := fun s hs =>
  below_bind hσ hs (fun a => hf a) (hm s hs) (hk s)

theorem ite (b : Bool) {m₁ m₁' m₂ m₂' : Eval Copy.State α} (h₁ : BelowOn σ m₁ m₁')
    (h₂ : BelowOn σ m₂ m₂') : BelowOn σ (if b then m₁ else m₂) (if b then m₁' else m₂') := by
  cases b
  · exact h₂
  · exact h₁

theorem handle {m m' : Eval Copy.State α} {h h' : Value → Eval Copy.State α} (hσ : Clear σ W)
    (hk : Eval.Keeps W L P m) (hm : BelowOn σ m m') (hh : ∀ e, BelowOn σ (h e) (h' e)) :
    BelowOn σ (Eval.handle m h) (Eval.handle m' h') := fun s hs =>
  below_handle hσ hs (fun a => hh a) (hm s hs) (hk s)

theorem turn {m m' : Eval Copy.State Value} (hm : BelowOn σ m m') :
    BelowOn σ (Eval.turn m) (Eval.turn m') := fun s hs => (hm s hs).turn

theorem withVar (x : Name) (v : Value) {m m' : Eval Copy.State α} (hm : BelowOn (σ.hide [x]) m m') :
    BelowOn σ (Eval.withVar (Copy.memoryWith wb) x v m) (Eval.withVar (Copy.memoryWith wb) x v m') :=
  fun s hs => (hm ((x, v) :: s.1, s.2) (hs.hide x v)).unbind _

theorem withKnown (x : Name) (v : Value) {m m' : Eval Copy.State α}
    (hm : BelowOn ((x, v) :: σ.hide [x]) m m') :
    BelowOn σ (Eval.withVar (Copy.memoryWith wb) x v m) (Eval.withVar (Copy.memoryWith wb) x v m') :=
  fun s hs => (hm ((x, v) :: s.1, s.2) (hs.known x v)).unbind _

theorem withInit (x : Name) (init init' : Expr) (v : Value) {m m' : Eval Copy.State α}
    (hm : BelowOn (σ.hide [x]) m m') :
    BelowOn σ (Eval.withInit (Copy.memoryWith wb) x init v m)
      (Eval.withInit (Copy.memoryWith wb) x init' v m') := by
  rw [Same.withInit_eq, Same.withInit_eq]
  exact withVar x v hm

theorem weaken {τ : Known} {m m' : Eval Copy.State α} (h : BelowOn σ m m')
    (hs : ∀ fr, Holds τ fr → Holds σ fr) : BelowOn τ m m' := fun s hs' => h s (hs s.1 hs')

theorem hide_hide (xs ys : List Name) (fr : Copy.Frame) (h : Holds ((σ.hide xs).hide ys) fr) :
    Holds (σ.hide (xs ++ ys)) fr := fun x v hx => h x v (by
  rw [Known.lookup_hide] at hx
  rw [Known.lookup_hide, Known.lookup_hide]
  split at hx
  · cases hx
  · rename_i hn
    simp only [List.contains_append, Bool.or_eq_true, not_or] at hn
    rw [ite_eq_right hn.2, ite_eq_right hn.1]
    exact hx)

theorem withVars {m m' : Eval Copy.State α} : ∀ {σ : Known} (bs : List (Name × Value)),
    BelowOn (σ.hide (bs.map Prod.fst)) m m' →
    BelowOn σ (Eval.withVars (Copy.memoryWith wb) bs m) (Eval.withVars (Copy.memoryWith wb) bs m')
  | σ, [], h => h.weaken fun fr hs => by
      intro x v hx; rw [Known.lookup_hide] at hx; exact hs x v (by simpa using hx)
  | σ, (x, v) :: bs, h => withVar x v (withVars bs (h.weaken fun fr hs => hide_hide [x] _ fr hs))

theorem forEach {body body' : Value → Eval Copy.State Bool} (hσ : Clear σ W)
    (hk : ∀ v, Eval.Keeps W L (fun _ => True) (body v)) (h : ∀ v, BelowOn σ (body v) (body' v)) :
    ∀ vs, BelowOn σ (Eval.forEach body vs) (Eval.forEach body' vs)
  | [] => refl _
  | v :: vs => bind hσ (hk v) (h v) fun b => ite b (forEach hσ hk h vs) (refl _)

end BelowOn

end Stilt.Staging
