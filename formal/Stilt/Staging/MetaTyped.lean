import Stilt.Staging.Meta

/-!
# A macro's run never goes wrong, and writes no name of its own

`Typed` is the type system of the macro calculus. A quote is typed when its holes are the only
names that it leaves free, which resolves its names where it is written (macros.quote-hygiene),
and when each splice has a type that stands as code: code, or a number, a Boolean or a string, as
a literal (macros.splices, macros.literal-splices). A list spliced as one element is no such type
(E0311, macros.spreads).

`eval_ok` is the soundness of the calculus: a typed run ends with a value of its type, with a
raise of an error, or stopped by a limit or a panic, and never otherwise. A value of the type of
code is one whose free names satisfy `U`, whatever `U` holds of the parts' names, so the result
of a macro names no variable but those of its parts (`runMacro_sound`).
-/

namespace Stilt.Staging.Meta

inductive MTy | int | bool | str | code | list (τ : MTy)

/-- The types whose values are spliced. -/
def MTy.splices : MTy → Bool
  | .list _ => false
  | _ => true

/-- A value of a type. Code of the parts uses the names that `U` gives. -/
inductive ValTy (U : Name → Prop) : Val → MTy → Prop
  | int {n : Int} : ValTy U (.int n) .int
  | bool {b : Bool} : ValTy U (.bool b) .bool
  | str {s : String} : ValTy U (.str s) .str
  | list {vs : List Val} {τ : MTy} : (∀ v ∈ vs, ValTy U v τ) → ValTy U (.list vs) (.list τ)
  | code {e : Expr} : (∀ x, e.free x = true → U x) → ValTy U (.code e) .code

inductive NativeTy : Native → List MTy → MTy → Prop
  | add : NativeTy .add [.int, .int] .int
  | join : NativeTy .join [.str, .str] .str
  | less : NativeTy .less [.int, .int] .bool
  | len {τ : MTy} : NativeTy .len [.list τ] .int
  | get {τ : MTy} : NativeTy .get [.list τ, .int] τ

/-- A quote whose names are resolved: it leaves free only its holes, and it binds only names of
the expansion, whatever stands for the holes. -/
structure Resolved (hs : List Name) (code : Nat → Expr) : Prop where
  free : ∀ k x, (code k).free x = true → x ∈ hs
  binds : ∀ k (ρ : Fragments), ρ.map Prod.fst = hs →
    (∀ p ∈ ρ, ∀ z, p.2.free z = true → Unmarked z) → hygienic ρ (code k) = true

/-- The signature of each function: its parameters' types and its result's. -/
abbrev Sigs := List (Name × List MTy × MTy)

abbrev TCtx := List (Name × MTy)

inductive Typed (S : Sigs) : TCtx → Term → MTy → Prop
  | var {Γ x τ} : Γ.lookup x = some τ → Typed S Γ (.var x) τ
  | int {Γ n} : Typed S Γ (.int n) .int
  | bool {Γ b} : Typed S Γ (.bool b) .bool
  | str {Γ s} : Typed S Γ (.str s) .str
  | list {Γ es τ} : (∀ e ∈ es, Typed S Γ e τ) → Typed S Γ (.list es) (.list τ)
  | letE {Γ x e b σ τ} : Typed S Γ e σ → Typed S ((x, σ) :: Γ) b τ → Typed S Γ (.letE x e b) τ
  | ite {Γ c a b τ} : Typed S Γ c .bool → Typed S Γ a τ → Typed S Γ b τ → Typed S Γ (.ite c a b) τ
  | native {Γ p es τs τ} : NativeTy p τs τ → es.length = τs.length →
      (∀ q ∈ es.zip τs, Typed S Γ q.1 q.2) → Typed S Γ (.native p es) τ
  | call {Γ f es τs τ} : S.lookup f = some (τs, τ) → es.length = τs.length →
      (∀ q ∈ es.zip τs, Typed S Γ q.1 q.2) → Typed S Γ (.call f es) τ
  | loop {Γ a x i xs b σ τ} : Typed S Γ i τ → Typed S Γ xs (.list σ) →
      Typed S ((x, σ) :: (a, τ) :: Γ) b τ → Typed S Γ (.loop a x i xs b) τ
  | quote {Γ hs code es τs} : Resolved hs code → hs.length = es.length → es.length = τs.length →
      (∀ τ ∈ τs, τ.splices = true) → (∀ q ∈ es.zip τs, Typed S Γ q.1 q.2) →
      Typed S Γ (.quote hs code es) .code
  /-- `raise e`, of a `meta.Error`, whose message is a string here. It has every type. -/
  | raise {Γ e τ} : Typed S Γ e .str → Typed S Γ (.raise e) τ

/-- Each function has its signature. -/
def FnsTyped (S : Sigs) (fns : List Fn) : Prop := ∀ f τs τ, S.lookup f = some (τs, τ) →
  ∃ d, fns.find? (·.name == f) = some d ∧ d.params.length = τs.length ∧
    Typed S (d.params.zip τs) d.body τ

variable {U : Name → Prop} {α β : Type}

/-- How a typed run may end. -/
def EndOk (U : Name → Prop) (P : α → Prop) : End α → Prop
  | .val a => P a
  | .raised e => ValTy U e .str
  | .stopped _ => True
  | .stuck => False

def RunOk (U : Name → Prop) (P : α → Prop) (m : Run α) : Prop :=
  ∀ n r n', m n = some (r, n') → EndOk U P r

theorem RunOk.pure {P : α → Prop} {a : α} (h : P a) : RunOk U P (Pure.pure a : Run α) := by
  intro n r n' hr; cases hr; exact h

theorem RunOk.bind {P : α → Prop} {Q : β → Prop} {m : Run α} {f : α → Run β} (hm : RunOk U P m)
    (hf : ∀ a, P a → RunOk U Q (f a)) : RunOk U Q (m >>= f) := by
  intro n r n' hr
  change Run.bind m f n = _ at hr
  unfold Run.bind at hr
  split at hr
  · cases hr
  · rename_i a n₁ h; exact hf a (hm _ _ _ h) _ _ _ hr
  · rename_i e n₁ h; cases hr; exact hm _ _ _ h
  · cases hr; trivial
  · rename_i n₁ h; exact (hm _ _ _ h).elim

theorem RunOk.step {P : α → Prop} {m : Run α} (hm : RunOk U P m) : RunOk U P m.step := by
  intro n r n' hr
  cases n with
  | zero => cases hr; trivial
  | succ n => exact hm _ _ _ hr

theorem RunOk.stopped {P : α → Prop} (s : Stop) : RunOk U P (.ends (.stopped s) : Run α) := by
  intro n r n' hr; cases hr; trivial

/-- Values of a list of types. -/
def ValsTy (U : Name → Prop) (vs : List Val) (τs : List MTy) : Prop :=
  vs.length = τs.length ∧ ∀ q ∈ vs.zip τs, ValTy U q.1 q.2

theorem evalAll_ok {ev : Term → Run Val} : ∀ {es : List Term} {τs : List MTy},
    es.length = τs.length → (∀ q ∈ es.zip τs, RunOk U (ValTy U · q.2) (ev q.1)) →
    RunOk U (ValsTy U · τs) (evalAll ev es)
  | [], [], _, _ => .pure ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h
  | e :: es, τ :: τs, hl, h =>
    .bind (h (e, τ) (by simp)) fun v hv =>
      .bind (evalAll_ok (es := es) (τs := τs) (by simpa using hl)
        fun q hq => h q (List.mem_cons_of_mem _ hq)) fun vs hvs =>
        .pure ⟨by simp [hvs.1], fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hv
          · exact hvs.2 q hq⟩

theorem native_ok {p : Native} {τs : List MTy} {τ : MTy} (hp : NativeTy p τs τ) {vs : List Val}
    (h : ValsTy U vs τs) : RunOk U (ValTy U · τ) (p.run vs) := by
  obtain ⟨hl, h⟩ := h
  cases hp with
  | add | less =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValTy U v .int ∧ ValTy U w .int := by simpa using h
      cases h₁; cases h₂
      exact .pure (by constructor)
  | join =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValTy U v .str ∧ ValTy U w .str := by simpa using h
      cases h₁; cases h₂
      exact .pure .str
  | @len σ =>
    match vs, hl, h with
    | [v], _, h =>
      have h₁ : ValTy U v (.list σ) := by simpa using h
      cases h₁; exact .pure .int
  | get =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValTy U v (.list τ) ∧ ValTy U w .int := by simpa using h
      cases h₁ with
      | list hvs =>
        cases h₂
        simp only [Native.run]
        split
        · rename_i u hu
          split
          · exact .stopped _
          · exact .pure (hvs u (List.mem_of_getElem? hu))
        · exact .stopped _

theorem turns_ok {body : Val → Val → Run Val} {σ τ : MTy}
    (h : ∀ a v, ValTy U a τ → ValTy U v σ → RunOk U (ValTy U · τ) (body a v)) :
    ∀ (vs : List Val) (a : Val), ValTy U a τ → (∀ v ∈ vs, ValTy U v σ) →
      RunOk U (ValTy U · τ) (turns body a vs)
  | [], _, ha, _ => .pure ha
  | v :: vs, a, ha, hvs => .step (.bind (h a v ha (hvs v (by simp))) fun a' ha' =>
      turns_ok h vs a' ha' fun v hv => hvs v (List.mem_cons_of_mem _ hv))

/-- The code that a spliced value stands for uses the names of the parts only. -/
theorem splice_ok {v : Val} {τ : MTy} (h : ValTy U v τ) (hτ : τ.splices = true) :
    ∃ e, v.spliced? = some e ∧ ∀ x, e.free x = true → U x := by
  cases h with
  | int => exact ⟨_, rfl, fun _ h => by cases h⟩
  | bool => exact ⟨_, rfl, fun _ h => by cases h⟩
  | str => exact ⟨_, rfl, fun _ h => by cases h⟩
  | list => cases hτ
  | code h => exact ⟨_, rfl, h⟩

theorem splices_ok : ∀ {vs : List Val} {τs : List MTy}, ValsTy U vs τs →
    (∀ τ ∈ τs, τ.splices = true) →
    ∃ cs, vs.mapM Val.spliced? = some cs ∧ cs.length = vs.length ∧ ∀ e ∈ cs, ∀ x, e.free x = true → U x
  | [], [], _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by cases h.1
  | v :: vs, τ :: τs, ⟨hl, h⟩, hs => by
    obtain ⟨e, he, hf⟩ := splice_ok (h (v, τ) (by simp)) (hs τ (by simp))
    obtain ⟨cs, hcs, hlen, hfs⟩ := splices_ok (vs := vs) (τs := τs)
      ⟨by simpa using hl, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
      fun τ hτ => hs τ (List.mem_cons_of_mem _ hτ)
    refine ⟨e :: cs, by simp [List.mapM_cons, he, hcs], by simp [hlen], fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hf
    · exact hfs e' he'

/-- **A quote writes no name of its own**: its code uses the names of what it splices only. -/
theorem quote_ok {hs : List Name} {code : Nat → Expr} (hr : Resolved hs code) (hU : ∀ x, U x → Unmarked x)
    (k : Nat) {cs : List Expr} (hl : hs.length = cs.length)
    (hc : ∀ e ∈ cs, ∀ x, e.free x = true → U x) : ∀ x, (fill (hs.zip cs) (code k)).free x = true → U x := by
  have hfst : (hs.zip cs).map Prod.fst = hs := List.map_fst_zip (Nat.le_of_eq hl)
  have hmem : ∀ p ∈ hs.zip cs, p.2 ∈ cs := fun p hp => (List.of_mem_zip hp).2
  intro x hx
  have hh := hr.binds k (hs.zip cs) hfst fun p hp z hz => hU z (hc _ (hmem p hp) z hz)
  rcases (fill_free (code k) hh).1 hx with ⟨h, hn⟩ | ⟨z, e, hz, _, he⟩
  · have hin := hr.free k x h
    rw [← hfst] at hin
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hin
    exact absurd hn (by rw [List.lookup_eq_none_iff]; exact fun h => by simpa using h p hp)
  · exact hc e (hmem (z, e) (mem_of_lookup hz)) x he

/-- An environment gives each variable of a context a value of its type. -/
def EnvOk (U : Name → Prop) (env : Env) (Γ : TCtx) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → ∃ v, env.lookup x = some v ∧ ValTy U v τ

theorem EnvOk.bind {env : Env} {Γ : TCtx} (h : EnvOk U env Γ) (x : Name) {v : Val} {τ : MTy}
    (hv : ValTy U v τ) : EnvOk U ((x, v) :: env) ((x, τ) :: Γ) := fun y σ hy => by
  rw [List.lookup_cons] at hy ⊢
  cases hyx : y == x with
  | true => rw [hyx] at hy; cases hy; exact ⟨v, rfl, hv⟩
  | false => rw [hyx] at hy; exact h y σ hy

theorem envOk_zip : ∀ {xs : List Name} {vs : List Val} {τs : List MTy}, ValsTy U vs τs →
    xs.length = τs.length → EnvOk U (xs.zip vs) (xs.zip τs)
  | [], _, _, _, _ => fun _ _ h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | _ :: _, [], _ :: _, h, _ => by cases h.1
  | x :: xs, v :: vs, τ :: τs, ⟨hl, h⟩, hx =>
    (envOk_zip (xs := xs) (vs := vs) (τs := τs)
      ⟨by simpa using hl, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩ (by simpa using hx)).bind x
      (h (v, τ) (by simp))

/-- **The soundness of macros**: a typed run ends with a value of its type, raising an error, or
stopped, and never stuck. -/
theorem eval_ok {S : Sigs} {fns : List Fn} (hfns : FnsTyped S fns) (hU : ∀ x, U x → Unmarked x)
    (k : Nat) : ∀ (fuel frames : Nat) {env : Env} {Γ : TCtx} {t : Term} {τ : MTy}, Typed S Γ t τ →
      EnvOk U env Γ → RunOk U (ValTy U · τ) (eval fns k fuel frames env t)
  | 0, _, _, _, _, _, _, _ => fun _ _ _ h => by cases h
  | fuel + 1, frames, env, Γ, t, τ, ht, he => by
    have ih := @eval_ok S fns hfns hU k fuel
    have all : ∀ {es : List Term} {τs : List MTy}, es.length = τs.length →
        (∀ q ∈ es.zip τs, Typed S Γ q.1 q.2) →
        RunOk U (ValsTy U · τs) (evalAll (eval fns k fuel frames env) es) := fun hl h =>
      evalAll_ok hl fun q hq => ih frames (h q hq) he
    cases ht with
    | var hx => obtain ⟨v, hv, hτ⟩ := he _ _ hx; simp only [eval, hv]; exact .pure hτ
    | int => exact .pure .int
    | bool => exact .pure .bool
    | str => exact .pure .str
    | @list _ es τ h =>
      refine .bind (all (τs := List.replicate es.length τ) (by simp) fun q hq => ?_) fun vs hvs =>
        .pure (.list fun v hv => ?_)
      · obtain ⟨h₁, h₂⟩ := List.of_mem_zip hq
        rw [List.eq_of_mem_replicate h₂]; exact h _ h₁
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        have hlen : vs.length = es.length := by simpa using hvs.1
        have := hvs.2 (vs[i], τ) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
        exact this
    | letE h₁ h₂ => exact .bind (ih _ h₁ he) fun v hv => ih _ h₂ (he.bind _ hv)
    | ite hc ha hb =>
      refine .bind (ih _ hc he) fun v hv => ?_
      cases hv with
      | @bool b => cases b <;> first | exact ih _ ha he | exact ih _ hb he
    | native hp hl h => exact .bind (all hl h) fun vs hvs => .step (native_ok hp hvs)
    | call hf hl h =>
      refine .bind (all hl h) fun vs hvs => ?_
      obtain ⟨d, hd, hps, hb⟩ := hfns _ _ _ hf
      rw [hd]
      dsimp only
      rw [ite_eq_left (by rw [hps, hvs.1])]
      refine .step ?_
      cases frames with
      | zero => exact .stopped _
      | succ frames => exact ih _ hb (envOk_zip hvs hps)
    | loop hi hxs hb =>
      refine .bind (ih _ hi he) fun v hv => .bind (ih _ hxs he) fun w hw => ?_
      cases hw with
      | list hvs => exact turns_ok (fun a' v ha' hv => ih _ hb ((he.bind _ ha').bind _ hv)) _ v hv hvs
    | quote hr hlen hl hs h =>
      refine .bind (all hl h) fun vs hvs => ?_
      obtain ⟨cs, hcs, hclen, hc⟩ := splices_ok hvs hs
      have hle := hlen.trans (hl.trans (hvs.1.symm.trans hclen.symm))
      rw [hcs]
      dsimp only
      rw [ite_eq_left hle]
      exact .pure (.code (quote_ok hr hU k hle hc))
    | raise h => exact .bind (ih _ h he) fun v hv n r n' hr => by cases hr; exact hv

/-- **A macro's use expands, raises, or is stopped** (macros.running, macros.raised-errors,
macros.step-limits), whatever its limits, and the code that it gives names no variable but those
of its parts, `U`. -/
theorem runMacro_sound {S : Sigs} {fns : List Fn} {m : Fn} {τs : List MTy} {parts : List Val}
    {k fuel steps frames n : Nat} {r : End Val} (hfns : FnsTyped S fns)
    (hm : Typed S (m.params.zip τs) m.body .code) (hl : m.params.length = τs.length)
    (hU : ∀ x, U x → Unmarked x) (hp : ValsTy U parts τs)
    (hr : runMacro fns k fuel m parts steps frames = some (r, n)) : EndOk U (ValTy U · .code) r := by
  refine RunOk.step ?_ steps r n hr
  cases frames with
  | zero => exact .stopped _
  | succ frames => exact eval_ok hfns hU k fuel frames hm (envOk_zip hp hl)

end Stilt.Staging.Meta
