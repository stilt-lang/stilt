import Stilt.Staging.MetaEnds
import Stilt.Staging.MetaNames

/-!
# A macro's run never goes wrong, and writes no name but the user's and fresh ones

`Typed` is the type system of the macro calculus. A quote is typed when its holes and the names
that it splices are the only ones that it leaves free, which resolves its names where it is written
(macros.quote-hygiene), and when each splice has a type that stands as code: code, a name, or a
number, a Boolean or a string, as a literal (macros.splices, macros.literal-splices). A list spliced
as one element is no such type (E0311, macros.spreads).

`eval_ok` is the soundness of the calculus: a typed run ends with a value of its type, with a
raise of an error, or stopped by a limit or a panic, and never otherwise. The names of its values
are those of its parts, `U`, or ones that `fresh` made, and the code that it makes binds these and
the names that its own quotes mark (`runMacro_sound`).
-/

namespace Stilt.Staging.Meta

inductive MTy | int | bool | str | name | code | list (τ : MTy)

/-- The types whose values are spliced. -/
def MTy.splices : MTy → Bool
  | .list _ => false
  | _ => true

/-- A value of a type in the expansion `k`, whose names satisfy `N`: names, and code that uses only
such names and binds only such names and the expansion's own. -/
inductive ValTy (k : Nat) (N : Name → Prop) : Val → MTy → Prop
  | int {n : Int} : ValTy k N (.int n) .int
  | bool {b : Bool} : ValTy k N (.bool b) .bool
  | str {s : String} : ValTy k N (.str s) .str
  | list {vs : List Val} {τ : MTy} : (∀ v ∈ vs, ValTy k N v τ) → ValTy k N (.list vs) (.list τ)
  | name {x : Name} : N x → ValTy k N (.name x) .name
  | code {e : Expr} : (∀ x, e.free x = true → N x) → (∀ x ∈ binds e, N x ∨ Own k x) → ValTy k N (.code e) .code

inductive NativeTy : Native → List MTy → MTy → Prop
  | add : NativeTy .add [.int, .int] .int
  | join : NativeTy .join [.str, .str] .str
  | less : NativeTy .less [.int, .int] .bool
  | len {τ : MTy} : NativeTy .len [.list τ] .int
  | get {τ : MTy} : NativeTy .get [.list τ, .int] τ
  | text : NativeTy .text [.name] .str

/-- A quote whose names are resolved, whatever names `xs` it splices: it leaves free only its holes
and these, it binds only these and names of the expansion, and it binds no hole. A hole's name
begins with a `$`. -/
structure Resolved (hs : List Name) (code : Nat → List Name → Expr) : Prop where
  dollar : ∀ h ∈ hs, h.toList.head? = some '$'
  free : ∀ k xs x, (code k xs).free x = true → x ∈ hs ∨ x ∈ xs
  binds : ∀ k xs, ∀ x ∈ binds (code k xs), x ∈ xs ∨ Own k x
  holes : ∀ k xs, (∀ x ∈ xs, x ∉ hs) → hygienic (blank hs) (code k xs) = true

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
  | fresh {Γ e} : Typed S Γ e .str → Typed S Γ (.fresh e) .name
  /-- `raise e`, of a `meta.Error`, whose message is a string here. It has every type. -/
  | raise {Γ e τ} : Typed S Γ e .str → Typed S Γ (.raise e) τ

/-- Each function has its signature. -/
def FnsTyped (S : Sigs) (fns : List Fn) : Prop := ∀ f τs τ, S.lookup f = some (τs, τ) →
  ∃ d, fns.find? (·.name == f) = some d ∧ d.params.length = τs.length ∧
    Typed S (d.params.zip τs) d.body τ

variable {U : Name → Prop} {k n : Nat} {α β : Type}

theorem ValTy.mono {N N' : Name → Prop} (hN : ∀ x, N x → N' x) {v : Val} {τ : MTy} (h : ValTy k N v τ) :
    ValTy k N' v τ := by
  induction h with
  | list _ ih => exact .list ih
  | name h => exact .name (hN _ h)
  | code h h' => exact .code (fun x hx => hN x (h x hx)) fun x hx => (h' x hx).imp (hN x) id
  | _ => constructor

/-- A value that a run may have with `n` steps left. -/
abbrev ValAt (U : Name → Prop) (k n : Nat) : Val → MTy → Prop := ValTy k (Known U k n)

theorem ValTy.later {n' : Nat} {v : Val} {τ : MTy} (h : ValAt U k n v τ) (hn : n' ≤ n) : ValAt U k n' v τ :=
  h.mono fun _ => .mono hn

/-- How a typed run may end. -/
def EndOk (P : α → Prop) : End α → Prop
  | .val a => P a
  | .raised e => ∃ s, e = .str s
  | .stopped _ => True
  | .stuck => False

/-- From `n` steps, a run ends as it may, with `n` steps left or fewer. -/
def RunOk (P : Nat → α → Prop) (m : Run α) (n : Nat) : Prop :=
  ∀ r n', m n = some (r, n') → n' ≤ n ∧ EndOk (P n') r

theorem RunOk.pure {P : Nat → α → Prop} {a : α} (h : P n a) : RunOk P (Pure.pure a : Run α) n := by
  intro r n' hr; cases hr; exact ⟨Nat.le_refl _, h⟩

theorem RunOk.bind {P : Nat → α → Prop} {Q : Nat → β → Prop} {m : Run α} {f : α → Run β} (hm : RunOk P m n)
    (hf : ∀ a n', n' ≤ n → P n' a → RunOk Q (f a) n') : RunOk Q (m >>= f) n := by
  intro r n' hr
  change Run.bind m f n = _ at hr
  unfold Run.bind at hr
  split at hr
  · cases hr
  · rename_i a n₁ h
    have h₁ := hm _ _ h
    have h₂ := hf a _ h₁.1 h₁.2 _ _ hr
    exact ⟨Nat.le_trans h₂.1 h₁.1, h₂.2⟩
  · rename_i e n₁ h; cases hr; exact hm _ _ h
  · rename_i h; cases hr; exact ⟨(hm _ _ h).1, trivial⟩
  · rename_i n₁ h; exact (hm _ _ h).2.elim

theorem RunOk.step {P : Nat → α → Prop} {m : Run α} (hm : ∀ n' < n, RunOk P m n') : RunOk P m.step n := by
  intro r n' hr
  cases n with
  | zero => cases hr; exact ⟨Nat.le_refl _, trivial⟩
  | succ n => have := hm n (Nat.lt_succ_self n) _ _ hr; exact ⟨Nat.le_succ_of_le this.1, this.2⟩

theorem RunOk.stopped {P : Nat → α → Prop} (s : Stop) : RunOk P (.ends (.stopped s) : Run α) n := by
  intro r n' hr; cases hr; exact ⟨Nat.le_refl _, trivial⟩

/-- Values of a list of types. -/
def ValsAt (U : Name → Prop) (k n : Nat) (vs : List Val) (τs : List MTy) : Prop :=
  vs.length = τs.length ∧ ∀ q ∈ vs.zip τs, ValAt U k n q.1 q.2

theorem evalAll_ok {ev : Term → Run Val} : ∀ {es : List Term} {τs : List MTy} {n : Nat},
    es.length = τs.length → (∀ q ∈ es.zip τs, ∀ n' ≤ n, RunOk (ValAt U k · · q.2) (ev q.1) n') →
    RunOk (ValsAt U k · · τs) (evalAll ev es) n
  | [], [], _, _, _ => .pure ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h
  | e :: es, τ :: τs, n, hl, h =>
    .bind (h (e, τ) (by simp) n (Nat.le_refl n)) fun v n₁ hn₁ hv =>
      .bind (evalAll_ok (es := es) (τs := τs) (by simpa using hl)
        fun q hq n' hn' => h q (List.mem_cons_of_mem _ hq) n' (Nat.le_trans hn' hn₁)) fun vs n₂ hn₂ hvs =>
        .pure ⟨by simp [hvs.1], fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hv.later hn₂
          · exact hvs.2 q hq⟩

theorem native_ok {p : Native} {τs : List MTy} {τ : MTy} (hp : NativeTy p τs τ) {vs : List Val}
    (h : ValsAt U k n vs τs) : RunOk (ValAt U k · · τ) (p.run vs) n := by
  obtain ⟨hl, h⟩ := h
  cases hp with
  | add | less =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValAt U k n v .int ∧ ValAt U k n w .int := by simpa using h
      cases h₁; cases h₂
      exact .pure (by constructor)
  | join =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValAt U k n v .str ∧ ValAt U k n w .str := by simpa using h
      cases h₁; cases h₂
      exact .pure .str
  | text =>
    match vs, hl, h with
    | [v], _, h =>
      have h₁ : ValAt U k n v .name := by simpa using h
      cases h₁; exact .pure .str
  | @len σ =>
    match vs, hl, h with
    | [v], _, h =>
      have h₁ : ValAt U k n v (.list σ) := by simpa using h
      cases h₁; exact .pure .int
  | get =>
    match vs, hl, h with
    | [v, w], _, h =>
      obtain ⟨h₁, h₂⟩ : ValAt U k n v (.list τ) ∧ ValAt U k n w .int := by simpa using h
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

theorem turns_ok {body : Val → Val → Run Val} {σ τ : MTy} : ∀ (vs : List Val) (a : Val) (n : Nat),
    (∀ a v, ∀ n' ≤ n, ValAt U k n' a τ → ValAt U k n' v σ → RunOk (ValAt U k · · τ) (body a v) n') →
    ValAt U k n a τ → (∀ v ∈ vs, ValAt U k n v σ) → RunOk (ValAt U k · · τ) (turns body a vs) n
  | [], _, _, _, ha, _ => .pure ha
  | v :: vs, a, n, h, ha, hvs => .step fun n₁ hn₁ =>
      .bind (h a v n₁ (Nat.le_of_lt hn₁) (ha.later (Nat.le_of_lt hn₁)) ((hvs v (by simp)).later (Nat.le_of_lt hn₁)))
        fun a' n₂ hn₂ ha' =>
          have hn : n₂ ≤ n := Nat.le_trans hn₂ (Nat.le_of_lt hn₁)
          turns_ok vs a' n₂ (fun a v n' hn' => h a v n' (Nat.le_trans hn' hn)) ha'
            fun v hv => (hvs v (List.mem_cons_of_mem _ hv)).later hn

/-! ## Quotes -/

/-- Code whose names are a value's. -/
def CodeOk (k : Nat) (N : Name → Prop) (e : Expr) : Prop :=
  (∀ x, e.free x = true → N x) ∧ ∀ x ∈ binds e, N x ∨ Own k x

/-- The code that a spliced value stands for has the names of the value only. -/
theorem splice_ok {N : Name → Prop} {v : Val} {τ : MTy} (h : ValTy k N v τ) (hτ : τ.splices = true) :
    ∃ e, v.spliced? = some e ∧ CodeOk k N e := by
  cases h with
  | int | bool | str => exact ⟨_, rfl, fun _ h => (by cases h), fun _ h => by cases h⟩
  | list => cases hτ
  | @name x h => exact ⟨_, rfl, fun y hy => beq_iff_eq.1 hy ▸ h, fun _ h => by cases h⟩
  | code h h' => exact ⟨_, rfl, h, h'⟩

theorem splices_ok : ∀ {vs : List Val} {τs : List MTy}, ValsAt U k n vs τs → (∀ τ ∈ τs, τ.splices = true) →
    ∃ cs, vs.mapM Val.spliced? = some cs ∧ cs.length = vs.length ∧ ∀ e ∈ cs, CodeOk k (Known U k n) e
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

theorem names_ok : ∀ {vs : List Val} {τs : List MTy}, ValsAt U k n vs τs → ∀ x ∈ names vs, Known U k n x
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by cases h.1
  | v :: vs, τ :: τs, ⟨hl, h⟩, x, hx => by
    have ih := names_ok (vs := vs) (τs := τs)
      ⟨by simpa using hl, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩ x
    have hv := h (v, τ) (by simp)
    cases hv with
    | name hy =>
      rcases List.mem_cons.1 (show x ∈ _ :: names vs from hx) with rfl | hx
      · exact hy
      · exact ih hx
    | _ => exact ih hx

/-- **A quote writes no name of its own that isn't fresh**: its code uses the names of what it
splices only, and binds these and names that the expansion marks. -/
theorem quote_ok {N : Name → Prop} (hN : ∀ x, N x → x.toList.head? ≠ some '$') {hs : List Name}
    {code : Nat → List Name → Expr} (hr : Resolved hs code) {xs : List Name} (hxs : ∀ x ∈ xs, N x)
    {cs : List Expr} (hl : hs.length = cs.length) (hc : ∀ e ∈ cs, CodeOk k N e) :
    CodeOk k N (fill (hs.zip cs) (code k xs)) := by
  have hfst : (hs.zip cs).map Prod.fst = hs := List.map_fst_zip (Nat.le_of_eq hl)
  have hmem : ∀ p ∈ hs.zip cs, p.2 ∈ cs := fun p hp => (List.of_mem_zip hp).2
  have hh := hr.holes k xs fun x hx hm => hN x (hxs x hx) (hr.dollar x hm)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases fill_holes (ρ := hs.zip cs) (by rw [hfst]; exact hh) hx with ⟨h, hn⟩ | ⟨p, hp, h⟩
    · rw [hfst] at hn
      exact hxs x ((hr.free k xs x h).resolve_left hn)
    · exact (hc _ (hmem p hp)).1 x h
  · rcases fill_binds (code k xs) hx with h | ⟨z, e, hz, h⟩
    · exact (hr.binds k xs x h).imp (hxs x) id
    · exact (hc e (hmem (z, e) (mem_of_lookup hz))).2 x h

/-- **A quote hides none of the user's names** (macros.quote-hygiene): a name that it doesn't splice
as a name is free in its code exactly when it is in a fragment that the quote uses. -/
theorem quote_hides_none {hs : List Name} {code : Nat → List Name → Expr} (hr : Resolved hs code)
    {xs : List Name} (hxs : ∀ x ∈ xs, x.toList.head? ≠ some '$') {cs : List Expr} (hl : hs.length = cs.length)
    {x : Name} (hx : Apart k x) (hn : x ∉ xs) : (fill (hs.zip cs) (code k xs)).free x = true ↔
      ∃ z e, (hs.zip cs).lookup z = some e ∧ (code k xs).free z = true ∧ e.free x = true := by
  have hfst : (hs.zip cs).map Prod.fst = hs := List.map_fst_zip (Nat.le_of_eq hl)
  have hh := hr.holes k xs fun y hy hm => hxs y hy (hr.dollar y hm)
  rw [fill_free_at (by rw [hfst]; exact hh) fun h => (hr.binds k xs x h).elim hn hx.own]
  refine ⟨fun h => h.resolve_left fun ⟨h, _⟩ => ?_, .inr⟩
  exact (hr.free k xs x h).elim (fun h => hx.hole (hr.dollar x h)) hn

/-! ## Soundness -/

/-- An environment gives each variable of a context a value of its type. -/
def EnvOk (U : Name → Prop) (k n : Nat) (env : Env) (Γ : TCtx) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → ∃ v, env.lookup x = some v ∧ ValAt U k n v τ

theorem EnvOk.later {n' : Nat} {env : Env} {Γ : TCtx} (h : EnvOk U k n env Γ) (hn : n' ≤ n) :
    EnvOk U k n' env Γ := fun x τ hx =>
  let ⟨v, hv, hτ⟩ := h x τ hx
  ⟨v, hv, hτ.later hn⟩

theorem EnvOk.bind {env : Env} {Γ : TCtx} (h : EnvOk U k n env Γ) (x : Name) {v : Val} {τ : MTy}
    (hv : ValAt U k n v τ) : EnvOk U k n ((x, v) :: env) ((x, τ) :: Γ) := fun y σ hy => by
  rw [List.lookup_cons] at hy ⊢
  cases hyx : y == x with
  | true => rw [hyx] at hy; cases hy; exact ⟨v, rfl, hv⟩
  | false => rw [hyx] at hy; exact h y σ hy

theorem envOk_zip : ∀ {xs : List Name} {vs : List Val} {τs : List MTy}, ValsAt U k n vs τs →
    xs.length = τs.length → EnvOk U k n (xs.zip vs) (xs.zip τs)
  | [], _, _, _, _ => fun _ _ h => by cases h
  | _ :: _, _, [], _, h => by cases h
  | _ :: _, [], _ :: _, h, _ => by cases h.1
  | x :: xs, v :: vs, τ :: τs, ⟨hl, h⟩, hx =>
    (envOk_zip (xs := xs) (vs := vs) (τs := τs)
      ⟨by simpa using hl, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩ (by simpa using hx)).bind x
      (h (v, τ) (by simp))

/-- **The soundness of macros**: a typed run ends with a value of its type, raising an error, or
stopped, and never stuck. -/
theorem eval_ok {S : Sigs} {fns : List Fn} (hfns : FnsTyped S fns) (hU : ∀ x, U x → Apart k x) :
    ∀ (fuel frames n : Nat) {env : Env} {Γ : TCtx} {t : Term} {τ : MTy}, Typed S Γ t τ →
      EnvOk U k n env Γ → RunOk (ValAt U k · · τ) (eval fns k fuel frames env t) n
  | 0, _, _, _, _, _, _, _, _ => fun _ _ h => by cases h
  | fuel + 1, frames, n, env, Γ, t, τ, ht, he => by
    have ih := @eval_ok S fns hfns hU fuel
    have all : ∀ {es : List Term} {τs : List MTy}, es.length = τs.length →
        (∀ q ∈ es.zip τs, Typed S Γ q.1 q.2) →
        RunOk (ValsAt U k · · τs) (evalAll (eval fns k fuel frames env) es) n := fun hl h =>
      evalAll_ok hl fun q hq n' hn' => ih frames n' (h q hq) (he.later hn')
    cases ht with
    | var hx => obtain ⟨v, hv, hτ⟩ := he _ _ hx; simp only [eval, hv]; exact .pure hτ
    | int => exact .pure .int
    | bool => exact .pure .bool
    | str => exact .pure .str
    | @list _ es τ h =>
      refine .bind (all (τs := List.replicate es.length τ) (by simp) fun q hq => ?_) fun vs n' _ hvs =>
        .pure (.list fun v hv => ?_)
      · obtain ⟨h₁, h₂⟩ := List.of_mem_zip hq
        rw [List.eq_of_mem_replicate h₂]; exact h _ h₁
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        have hlen : vs.length = es.length := by simpa using hvs.1
        have := hvs.2 (vs[i], τ) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
        exact this
    | letE h₁ h₂ => exact .bind (ih _ _ h₁ he) fun v n' hn hv => ih _ _ h₂ ((he.later hn).bind _ hv)
    | ite hc ha hb =>
      refine .bind (ih _ _ hc he) fun v n' hn hv => ?_
      cases hv with
      | @bool b => cases b <;> first | exact ih _ _ ha (he.later hn) | exact ih _ _ hb (he.later hn)
    | native hp hl h =>
      exact .bind (all hl h) fun vs n' _ hvs => .step fun n'' hn => native_ok hp
        ⟨hvs.1, fun q hq => (hvs.2 q hq).later (Nat.le_of_lt hn)⟩
    | call hf hl h =>
      refine .bind (all hl h) fun vs n' _ hvs => ?_
      obtain ⟨d, hd, hps, hb⟩ := hfns _ _ _ hf
      rw [hd]
      dsimp only
      rw [ite_eq_left (by rw [hps, hvs.1])]
      refine .step fun n'' hn => ?_
      cases frames with
      | zero => exact .stopped _
      | succ frames => exact ih _ _ hb ((envOk_zip hvs hps).later (Nat.le_of_lt hn))
    | loop hi hxs hb =>
      refine .bind (ih _ _ hi he) fun v n₁ hn₁ hv => .bind (ih _ _ hxs (he.later hn₁)) fun w n₂ hn₂ hw => ?_
      cases hw with
      | list hvs =>
        exact turns_ok _ v n₂ (fun a' v n' hn' ha' hv => ih _ _ hb
          (((he.later (Nat.le_trans hn' (Nat.le_trans hn₂ hn₁))).bind _ ha').bind _ hv)) (hv.later hn₂) hvs
    | quote hr hlen hl hs h =>
      refine .bind (all hl h) fun vs n' _ hvs => ?_
      obtain ⟨cs, hcs, hclen, hc⟩ := splices_ok hvs hs
      have hle := hlen.trans (hl.trans (hvs.1.symm.trans hclen.symm))
      rw [hcs]
      dsimp only
      rw [ite_eq_left hle]
      have := quote_ok (fun x hx => hx.hole hU) hr (names_ok hvs) hle hc
      exact .pure (.code this.1 this.2)
    | fresh h =>
      refine .bind (ih _ _ h he) fun v n' _ hv => ?_
      cases hv with
      | @str s =>
        refine .step fun n'' _ r m hr => ?_
        cases hr
        exact ⟨Nat.le_refl _, .name (.inr ⟨n'', s, Nat.le_refl _, rfl⟩)⟩
    | raise h =>
      refine .bind (ih _ _ h he) fun v n' _ hv r m hr => ?_
      cases hr; cases hv; exact ⟨Nat.le_refl _, _, rfl⟩

/-- **A macro's use expands, raises, or is stopped** (macros.running, macros.raised-errors,
macros.step-limits), whatever its limits. The only names that it writes and that the user didn't are
fresh (macros.tokens-and-code): a name that the code uses is one of its parts', `U`, or made by a
call of `fresh`, and a name that the code binds is one of these or one that a quote marked.

Missing from macros.tokens-and-code: spans, the kinds of tokens and what `lex` reads, `Text`, files,
and the names that a quote writes as a field or a member. -/
theorem runMacro_sound {S : Sigs} {fns : List Fn} {m : Fn} {τs : List MTy} {parts : List Val}
    {fuel steps frames n : Nat} {r : End Val} (hfns : FnsTyped S fns)
    (hm : Typed S (m.params.zip τs) m.body .code) (hl : m.params.length = τs.length)
    (hU : ∀ x, U x → Apart k x) (hp : ValsAt U k steps parts τs)
    (hr : runMacro fns k fuel m parts steps frames = some (r, n)) :
    EndOk (fun v => ∃ e, v = .code e ∧ CodeOk k (Known U k n) e) r := by
  have : RunOk (ValAt U k · · .code) (runMacro fns k fuel m parts · frames) steps := by
    refine RunOk.step fun n' hn => ?_
    cases frames with
    | zero => exact .stopped _
    | succ frames => exact eval_ok hfns hU fuel frames n' hm ((envOk_zip hp hl).later (Nat.le_of_lt hn))
  have := (this r n hr).2
  cases r with
  | val v => cases this with | code h h' => exact ⟨_, rfl, h, h'⟩
  | _ => exact this

end Stilt.Staging.Meta
