import Stilt.Inhabited

/-!
# Which types have values, decided

patterns.types-without-values calls the declared types with values the smallest set that its
rules describe. `Decls.valued` computes that set by rounds and `Decls.valued_iff` proves that
the answer is right both ways, for a type at any type arguments: `Box<Never>`, of
`type Box<T> = { v: T }`, has no values although `Box<i64>` has. (`Decls.uninhabited` of
`Stilt.Inhabited`, which the typing of a `match` asks, only ever says that a type has none when
it has none: it reads a declared type without its arguments.)

Whether a declared type has values depends on its arguments only through which of them have
values, so the set is one of `Shape`s: a declared type, and one Boolean for each argument. They
are finitely many, and each round adds those that a rule gives from the ones found before, so
the rounds stop adding within as many as there are shapes (`Decls.shown_closed`).
-/

namespace Stilt.Coverage

/-- A declared type, whether it is a record, its name, and which of its arguments have
values. -/
abbrev Shape := Bool × Name × List Bool

mutual

/-- Whether a type has values, when the declared types that do are those of `shown` and the
type parameters that do are those of `env`. -/
def valuedIn (shown : List Shape) (env : Name → Bool) : Ty → Bool
  | .never | .value _ => false
  | .param T => env T
  | .tuple τs => (valuedAll shown env τs).all id
  | .record R τs => shown.contains (true, R, valuedAll shown env τs)
  | .variant T τs => shown.contains (false, T, valuedAll shown env τs)
  | _ => true

/-- Which of a list of types have values. -/
def valuedAll (shown : List Shape) (env : Name → Bool) : List Ty → List Bool
  | [] => []
  | τ :: τs => valuedIn shown env τ :: valuedAll shown env τs

end

theorem valuedAll_eq (shown : List Shape) (env : Name → Bool) :
    ∀ τs, valuedAll shown env τs = τs.map (valuedIn shown env)
  | [] => rfl
  | τ :: τs => by simp [valuedAll, valuedAll_eq shown env τs]

/-- The type parameters `names`, each with values when its Boolean says so. A name that isn't
one of them has values, as every type parameter in scope does. -/
def envOf (names : List Name) (bs : List Bool) (T : Name) : Bool :=
  ((names.zip bs).lookup T).getD true

/-- Whether a rule gives a declared type values from those of `shown`: a record whose fields'
types all have values, or a variant type with a variant whose payload's types all do. -/
def builds (D : Decls) (shown : List Shape) : Shape → Bool
  | (true, R, bs) =>
    match D.record? R with
    | some r => bs.length == r.typeParams.length &&
        r.fields.all fun f => valuedIn shown (envOf r.typeParams bs) f.2
    | none => false
  | (false, T, bs) =>
    match D.variant? T with
    | some t => bs.length == t.typeParams.length &&
        t.ctors.any fun c => c.2.all (valuedIn shown (envOf t.typeParams bs))
    | none => false

/-- Every list of `n` Booleans. -/
def choices : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (choices n).flatMap fun bs => [true :: bs, false :: bs]

theorem mem_choices : ∀ bs : List Bool, bs ∈ choices bs.length
  | [] => by simp [choices]
  | b :: bs => by
    simp only [List.length_cons, choices, List.mem_flatMap]
    exact ⟨bs, mem_choices bs, by cases b <;> simp⟩

/-- Every shape of the declared types. -/
def shapes (D : Decls) : List Shape :=
  (D.records.flatMap fun r => (choices r.typeParams.length).map fun bs => (true, r.name, bs)) ++
  D.variants.flatMap fun t => (choices t.typeParams.length).map fun bs => (false, t.name, bs)

/-- The shapes that one round finds to have values, with those already found. -/
def round (D : Decls) (found : List Shape) : List Shape :=
  (shapes D).filter fun s => found.contains s || builds D found s

/-- The shapes that `n` rounds find to have values, from none. -/
def rounds (D : Decls) : Nat → List Shape
  | 0 => []
  | n + 1 => round D (rounds D n)

/-- The shapes of the declared types with values. -/
def shown (D : Decls) : List Shape := rounds D ((shapes D).length + 1)

/-- Whether a type has values (patterns.types-without-values). A type parameter has. -/
def _root_.Stilt.Decls.valued (D : Decls) (τ : Ty) : Bool :=
  valuedIn (shown D) (fun _ => true) τ

/-! ## The rounds stop -/

private theorem filter_lt {α : Type} {p q : α → Bool} (hpq : ∀ a, p a = true → q a = true) :
    ∀ {l : List α}, (∃ a ∈ l, q a = true ∧ p a = false) →
      (l.filter p).length < (l.filter q).length := by
  have le : ∀ l : List α, (l.filter p).length ≤ (l.filter q).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases hp : p a = true
      · simp [hp, hpq a hp, ih]
      · by_cases hq : q a = true <;> simp [hp, hq] <;> omega
  intro l
  induction l with
  | nil => rintro ⟨a, h, _⟩; exact nomatch h
  | cons a l ih =>
    rintro ⟨b, hb, hq, hp⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · have := le l
      simp [hq, hp]
      omega
    · have := ih ⟨b, hb, hq, hp⟩
      by_cases hp' : p a = true
      · simp [hp', hpq a hp']; exact this
      · by_cases hq' : q a = true <;> simp [hp', hq'] <;> omega

/-- No rule gives a shape that isn't already in `found`. -/
def Closed (D : Decls) (found : List Shape) : Prop :=
  ∀ s ∈ shapes D, builds D found s = true → s ∈ found

theorem rounds_sub (D : Decls) : ∀ n, ∀ s ∈ rounds D n, s ∈ shapes D
  | 0, _, h => nomatch h
  | _ + 1, _, h => (List.mem_filter.1 h).1

/-- A round either finds nothing, now or later, or adds a shape. -/
theorem rounds_grow (D : Decls) : ∀ n, Closed D (rounds D n) ∨ n ≤ (rounds D n).length
  | 0 => .inr (Nat.zero_le _)
  | n + 1 => by
    have eq : (shapes D).filter (fun s => (rounds D n).contains s) = rounds D n := by
      cases n with
      | zero => simp [rounds]
      | succ n =>
        conv => rhs; rw [rounds, round]
        refine List.filter_congr fun s hs => ?_
        rw [Bool.eq_iff_iff, List.contains_iff_mem, rounds, round, List.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    by_cases hc : Closed D (rounds D n)
    · refine .inl ?_
      have : rounds D (n + 1) = rounds D n := by
        rw [rounds, round, ← eq]
        refine List.filter_congr fun s hs => ?_
        rw [eq, Bool.eq_iff_iff, Bool.or_eq_true]
        exact ⟨fun h => h.elim id fun h => List.contains_iff_mem.2 (hc s hs h), .inl⟩
      rw [this]; exact hc
    · refine .inr ?_
      have hn := (rounds_grow D n).resolve_left hc
      simp only [Closed, Classical.not_forall] at hc
      obtain ⟨s, hs, hb, hnot⟩ := hc
      have := filter_lt (p := fun s => (rounds D n).contains s)
        (q := fun s => (rounds D n).contains s || builds D (rounds D n) s) (l := shapes D)
        (fun a h => by simp only [h, Bool.true_or])
        ⟨s, hs, by simp only [hb, Bool.or_true], by simpa using hnot⟩
      rw [eq] at this
      rw [rounds, round]
      omega

/-- The set found is closed under the rules: one more round adds nothing. -/
theorem shown_closed (D : Decls) : Closed D (shown D) := by
  refine (rounds_grow D _).resolve_right fun h => ?_
  have := List.length_filter_le (fun s => (rounds D (shapes D).length).contains s ||
    builds D (rounds D (shapes D).length) s) (shapes D)
  rw [rounds, round] at h
  omega

/-! ## What is found has values -/

private theorem lookup_zip_map {α β : Type} (f : α → β) (T : Name) :
    ∀ (names : List Name) (as : List α),
      (names.zip (as.map f)).lookup T = ((names.zip as).lookup T).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | n :: names, a :: as => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    cases T == n
    · exact lookup_zip_map f T names as
    · rfl

/-- Each shape found has values at every arguments of that shape. -/
def Right (D : Decls) (found : List Shape) : Prop :=
  ∀ s ∈ found, ∀ args : List Ty, args.length = s.2.2.length →
    (∀ p ∈ args.zip s.2.2, p.2 = true → Ty.Inhabited D p.1) →
    Ty.Inhabited D (if s.1 then .record s.2.1 args else .variant s.2.1 args)

section

variable {D : Decls}

mutual

/-- A type that has values by right shapes has values, once its type parameters are replaced
by types that do. -/
theorem valuedIn_right {found : List Shape} (hf : Right D found) {env : Name → Bool}
    {s : TySubst} (he : ∀ T, env T = true → Ty.Inhabited D ((Ty.param T).substTys s)) :
    ∀ τ : Ty, valuedIn found env τ = true → Ty.Inhabited D (τ.substTys s)
  | .never, h | .value _, h => by simp [valuedIn] at h
  | .param T, h => he T h
  | .tuple τs, h => by
    simp only [valuedIn, valuedAll_eq, List.all_map, List.all_eq_true] at h
    rw [Ty.substTys, substTyList_eq_map]
    refine .tuple fun τ' hτ' => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hτ'
    exact valuedList_right hf he τs τ hτ (h τ hτ)
  | .record R τs, h => by
    simp only [valuedIn, valuedAll_eq, List.contains_iff_mem] at h
    rw [Ty.substTys, substTyList_eq_map]
    refine hf _ h _ (by simp) fun p hp hb => ?_
    simp only [List.zip_map, List.mem_map] at hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
    obtain ⟨hz, rfl⟩ : a ∈ τs ∧ a = b := by
      have := List.of_mem_zip hab
      refine ⟨this.1, ?_⟩
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hab
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      exact he.1.symm.trans he.2
    exact valuedList_right hf he τs a hz hb
  | .variant T τs, h => by
    simp only [valuedIn, valuedAll_eq, List.contains_iff_mem] at h
    rw [Ty.substTys, substTyList_eq_map]
    refine hf _ h _ (by simp) fun p hp hb => ?_
    simp only [List.zip_map, List.mem_map] at hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
    obtain ⟨hz, rfl⟩ : a ∈ τs ∧ a = b := by
      have := List.of_mem_zip hab
      refine ⟨this.1, ?_⟩
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hab
      simp only [List.getElem_zip, Prod.mk.injEq] at he
      exact he.1.symm.trans he.2
    exact valuedList_right hf he τs a hz hb
  | .int _, _ | .float _, _ | .bool, _ | .str, _ | .unit, _ | .list _, _ | .map _ _, _
  | .set _, _ | .view _, _ | .shared _, _ | .fn _ _ _, _ => by constructor

theorem valuedList_right {found : List Shape} (hf : Right D found) {env : Name → Bool}
    {s : TySubst} (he : ∀ T, env T = true → Ty.Inhabited D ((Ty.param T).substTys s)) :
    ∀ τs : List Ty, ∀ τ ∈ τs, valuedIn found env τ = true → Ty.Inhabited D (τ.substTys s)
  | τ :: τs, τ', h', h => by
    rcases List.mem_cons.1 h' with e | h'
    · cases e; exact valuedIn_right hf he _ h
    · exact valuedList_right hf he τs τ' h' h

end

/-- The parameters of a declaration at arguments that have values where the shape says so. -/
theorem envOf_right {names : List Name} {bs : List Bool} {args : List Ty}
    (h : ∀ p ∈ args.zip bs, p.2 = true → Ty.Inhabited D p.1) (hl : args.length = bs.length) (T : Name)
    (hT : envOf names bs T = true) : Ty.Inhabited D ((Ty.param T).substTys (names.zip args)) := by
  induction names generalizing args bs with
  | nil => exact .param T
  | cons n names ih =>
    match args, bs, hl with
    | [], [], _ => exact .param T
    | a :: args, b :: bs, hl =>
      simp only [envOf, List.zip_cons_cons, List.lookup_cons, Ty.substTys] at hT ⊢
      cases hn : T == n
      · simp only [hn] at hT ⊢
        exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) (by simpa using hl) hT
      · simp only [hn, Option.getD_some] at hT ⊢
        exact h (a, b) List.mem_cons_self hT

/-- What a rule gives from right shapes is right. -/
theorem builds_right {found : List Shape} (hf : Right D found) {s : Shape}
    (h : builds D found s = true) {args : List Ty} (hl : args.length = s.2.2.length)
    (ha : ∀ p ∈ args.zip s.2.2, p.2 = true → Ty.Inhabited D p.1) :
    Ty.Inhabited D (if s.1 then .record s.2.1 args else .variant s.2.1 args) := by
  obtain ⟨_ | _, N, bs⟩ := s
  · simp only [builds] at h
    split at h
    · rename_i t ht
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at h
      obtain ⟨hn, c, hc, hp⟩ := h
      refine .variant (c := (c.1, c.2.map (Ty.substTys (t.typeArgs args)))) ht (hl.trans hn)
        (List.mem_map_of_mem hc) fun τ hτ => ?_
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hτ
      exact valuedIn_right hf (envOf_right ha hl) σ (hp σ hσ)
    · exact nomatch h
  · simp only [builds] at h
    split at h
    · rename_i r hr
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      refine .record hr (hl.trans h.1) fun f hf' => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf'
      exact valuedIn_right hf (envOf_right ha hl) g.2 (h.2 g hg)
    · exact nomatch h

theorem rounds_right : ∀ n, Right D (rounds D n)
  | 0 => fun _ h => nomatch h
  | n + 1 => fun s hs args hl ha => by
    obtain ⟨-, h⟩ := List.mem_filter.1 hs
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact rounds_right n s (List.contains_iff_mem.1 h) args hl ha
    · exact builds_right (rounds_right n) h hl ha

/-! ## What has values is found -/

mutual

/-- Whether an instance of a type has values is whether the type has, its parameters read as
the types that replace them. -/
theorem valuedIn_substTys (found : List Shape) (env : Name → Bool) (s : TySubst) :
    ∀ τ : Ty, valuedIn found env (τ.substTys s) =
      valuedIn found (fun T => valuedIn found env ((Ty.param T).substTys s)) τ
  | .param T => by simp only [valuedIn]
  | .tuple τs => by
    simp only [Ty.substTys, valuedIn, valuedAll_substTys found env s τs]
  | .record _ τs | .variant _ τs => by
    simp only [Ty.substTys, valuedIn, valuedAll_substTys found env s τs]
  | .never | .value _ | .int _ | .float _ | .bool | .str | .unit | .list _ | .map _ _
  | .set _ | .view _ | .shared _ | .fn _ _ _ => rfl

theorem valuedAll_substTys (found : List Shape) (env : Name → Bool) (s : TySubst) :
    ∀ τs : List Ty, valuedAll found env (substTyList s τs) =
      valuedAll found (fun T => valuedIn found env ((Ty.param T).substTys s)) τs
  | [] => rfl
  | τ :: τs => by
    simp only [substTyList, valuedAll, valuedIn_substTys found env s τ,
      valuedAll_substTys found env s τs]

end

/-- The parameters of a declaration at arguments are read as the shape of the arguments. -/
theorem envOf_args (found : List Shape) (names : List Name) (args : List Ty) :
    (fun T => valuedIn found (fun _ => true) ((Ty.param T).substTys (names.zip args))) =
      envOf names (args.map (valuedIn found fun _ => true)) := by
  funext T
  simp only [envOf, lookup_zip_map, Ty.substTys]
  cases (names.zip args).lookup T <;> rfl

/-- Shapes closed under the rules hold every declared type with values. -/
theorem valued_of_inhabited {found : List Shape} (hc : Closed D found) {τ : Ty}
    (h : Ty.Inhabited D τ) : valuedIn found (fun _ => true) τ = true := by
  induction h with
  | tuple _ ih =>
    simp only [valuedIn, valuedAll_eq, List.all_map, List.all_eq_true]
    exact fun τ hτ => ih τ hτ
  | @record R args r hR hl _ ih =>
    have hname : r.name = R := by simpa using List.find?_some hR
    simp only [valuedIn, valuedAll_eq, List.contains_iff_mem]
    refine hc _ ?_ ?_
    · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_of_find?_eq_some hR, ?_⟩)
      refine List.mem_map.2 ⟨_, ?_, by rw [hname]⟩
      rw [← hl]
      simpa using mem_choices (args.map (valuedIn found fun _ => true))
    · simp only [builds, hR, List.length_map, hl, beq_self_eq_true, Bool.true_and, List.all_eq_true]
      intro f hf
      rw [← envOf_args, ← valuedIn_substTys]
      exact ih (f.1, f.2.substTys (r.typeArgs args)) (List.mem_map_of_mem hf)
  | @variant T args t c hT hl hc' _ ih =>
    have hname : t.name = T := by simpa using List.find?_some hT
    simp only [valuedIn, valuedAll_eq, List.contains_iff_mem]
    refine hc _ ?_ ?_
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_of_find?_eq_some hT, ?_⟩)
      refine List.mem_map.2 ⟨_, ?_, by rw [hname]⟩
      rw [← hl]
      simpa using mem_choices (args.map (valuedIn found fun _ => true))
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
      simp only [builds, hT, List.length_map, hl, beq_self_eq_true, Bool.true_and,
        List.any_eq_true, List.all_eq_true]
      refine ⟨c₀, hc₀, fun σ hσ => ?_⟩
      rw [← envOf_args, ← valuedIn_substTys]
      exact ih _ (List.mem_map_of_mem hσ)
  | _ => rfl

/-- **Which types have values** is decided: `valued` says yes exactly for the types that the
smallest set of patterns.types-without-values holds. -/
theorem _root_.Stilt.Decls.valued_iff {τ : Ty} : D.valued τ = true ↔ Ty.Inhabited D τ := by
  refine ⟨fun h => ?_, valued_of_inhabited (shown_closed D)⟩
  have := valuedIn_right (s := []) (rounds_right (D := D) _) (fun T _ => .param T) τ h
  rwa [Ty.substTys_nil] at this

end

end Stilt.Coverage
