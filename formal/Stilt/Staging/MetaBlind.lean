import Stilt.Staging.MetaNames

/-!
# Quotes and fresh names in an ordinary run

A function that writes a quote is an ordinary function, which a program may call when it runs, and
nothing that the run does shows the code that the quote made. `blind` runs one macro calculus twice:
with other code in its quotes (`Term.recode`), in another expansion, whose fresh names differ, and
from values whose code differs. Both runs take the same steps and end alike: with the same numbers,
Booleans and strings, with names of the same text, and with code where the other has code.
-/

namespace Stilt.Staging.Meta

/-- What a quote writes, changed. -/
abbrev Recode := (Nat → List Name → Expr) → Nat → List Name → Expr

mutual

/-- `t` with the code of each of its quotes changed. -/
def Term.recode (f : Recode) : Term → Term
  | .var x => .var x
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .list es => .list (recodeAll f es)
  | .letE x e b => .letE x (e.recode f) (b.recode f)
  | .ite c a b => .ite (c.recode f) (a.recode f) (b.recode f)
  | .native p es => .native p (recodeAll f es)
  | .call g es => .call g (recodeAll f es)
  | .loop a x i xs b => .loop a x (i.recode f) (xs.recode f) (b.recode f)
  | .quote hs code es => .quote hs (f code) (recodeAll f es)
  | .fresh e => .fresh (e.recode f)
  | .raise e => .raise (e.recode f)

def recodeAll (f : Recode) : List Term → List Term
  | [] => []
  | e :: es => e.recode f :: recodeAll f es

end

def Fn.recode (f : Recode) (d : Fn) : Fn := { d with body := d.body.recode f }

/-- Values that no observable of a run tells apart: names of one text, and code of any kind. -/
inductive Same : Val → Val → Prop
  | int {n : Int} : Same (.int n) (.int n)
  | bool {b : Bool} : Same (.bool b) (.bool b)
  | str {s : String} : Same (.str s) (.str s)
  | nil : Same (.list []) (.list [])
  | cons {v w : Val} {vs ws : List Val} : Same v w → Same (.list vs) (.list ws) →
      Same (.list (v :: vs)) (.list (w :: ws))
  | name {x y : Name} : textOf x = textOf y → Same (.name x) (.name y)
  | code {e e' : Expr} : Same (.code e) (.code e')

/-- Lists of values that are the same one by one. -/
abbrev SameAll (vs ws : List Val) : Prop := Same (.list vs) (.list ws)

variable {α β α' β' : Type}

inductive EndSame (R : α → α' → Prop) : End α → End α' → Prop
  | val {a : α} {b : α'} : R a b → EndSame R (.val a) (.val b)
  | raised {v w : Val} : Same v w → EndSame R (.raised v) (.raised w)
  | stopped {s : Stop} : EndSame R (.stopped s) (.stopped s)
  | stuck : EndSame R .stuck .stuck

/-- Two runs that end alike from each number of steps, with as many left. -/
inductive ResSame (R : α → α' → Prop) : Option (End α × Nat) → Option (End α' × Nat) → Prop
  | none : ResSame R none none
  | some {r : End α} {r' : End α'} {n : Nat} : EndSame R r r' → ResSame R (some (r, n)) (some (r', n))

def RunSame (R : α → α' → Prop) (m : Run α) (m' : Run α') : Prop := ∀ n, ResSame R (m n) (m' n)

theorem RunSame.pure {R : α → α' → Prop} {a : α} {b : α'} (h : R a b) :
    RunSame R (Pure.pure a : Run α) (Pure.pure b : Run α') := fun _ => .some (.val h)

theorem RunSame.ends {R : α → α' → Prop} {r : End α} {r' : End α'} (h : EndSame R r r') :
    RunSame R (.ends r) (.ends r') := fun _ => .some h

theorem RunSame.bind {R : α → α' → Prop} {Q : β → β' → Prop} {m : Run α} {m' : Run α'} {f : α → Run β}
    {f' : α' → Run β'} (hm : RunSame R m m') (hf : ∀ a b, R a b → RunSame Q (f a) (f' b)) :
    RunSame Q (m >>= f) (m' >>= f') := by
  intro n
  change ResSame Q (Run.bind m f n) (Run.bind m' f' n)
  unfold Run.bind
  have h := hm n
  generalize m n = a at h ⊢
  generalize m' n = b at h ⊢
  cases h with
  | none => exact .none
  | some h => cases h with
    | val h => exact hf _ _ h _
    | raised h => exact .some (.raised h)
    | stopped => exact .some .stopped
    | stuck => exact .some .stuck

theorem RunSame.step {R : α → α' → Prop} {m : Run α} {m' : Run α'} (h : RunSame R m m') :
    RunSame R m.step m'.step
  | 0 => .some .stopped
  | n + 1 => h n

theorem SameAll.get : ∀ {vs ws : List Val} (i : Nat), SameAll vs ws →
    (vs[i]? = none ∧ ws[i]? = none) ∨ ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ Same v w
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, 0, .cons h _ => .inr ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _ :: _, i + 1, .cons _ h => by simpa using SameAll.get i h
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem SameAll.length : ∀ {vs ws : List Val}, SameAll vs ws → vs.length = ws.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg (· + 1) (SameAll.length h)
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem len_same {vs ws : List Val} (h : SameAll vs ws) :
    RunSame Same (Native.len.run [.list vs]) (Native.len.run [.list ws]) := by
  change RunSame Same (Pure.pure (.int vs.length)) (Pure.pure (.int ws.length))
  rw [h.length]; exact .pure .int

theorem get_same {vs ws : List Val} (i : Int) (h : SameAll vs ws) :
    RunSame Same (Native.get.run [.list vs, .int i]) (Native.get.run [.list ws, .int i]) := by
  simp only [Native.run]
  rcases h.get i.toNat with ⟨h₁, h₂⟩ | ⟨v, w, h₁, h₂, h⟩ <;> rw [h₁, h₂]
  · exact .ends .stopped
  · dsimp only
    split
    · exact .ends .stopped
    · exact .pure h

theorem native_same (p : Native) {vs ws : List Val} (h : SameAll vs ws) : RunSame Same (p.run vs) (p.run ws) := by
  cases h with
  | nil => cases p <;> exact .ends .stuck
  | cons hv hs => cases hs with
    | nil => cases p <;> cases hv <;>
        first | exact .ends .stuck | exact .pure .int | (rename_i h; exact .pure (h ▸ .str)) |
          exact len_same .nil | (rename_i h hs; exact len_same (.cons h hs))
    | cons hw hs => cases hs with
      | cons _ _ => cases p <;> cases hv <;> cases hw <;> exact .ends .stuck
      | nil => cases p <;> cases hv <;> cases hw <;>
          first | exact .ends .stuck | exact .pure .int | exact .pure .bool | exact .pure .str |
            exact get_same _ .nil | (rename_i h hs _; exact get_same _ (.cons h hs))

theorem spliced_same {v w : Val} (h : Same v w) : v.spliced?.isSome = w.spliced?.isSome := by
  cases h <;> rfl

theorem splices_same : ∀ {vs ws : List Val}, SameAll vs ws →
    (vs.mapM Val.spliced? = none ∧ ws.mapM Val.spliced? = none) ∨
      ∃ cs cs', vs.mapM Val.spliced? = some cs ∧ ws.mapM Val.spliced? = some cs' ∧ cs.length = cs'.length
  | [], [], _ => .inr ⟨[], [], rfl, rfl, rfl⟩
  | v :: vs, w :: ws, .cons h hs => by
    have hv := spliced_same h
    simp only [List.mapM_cons]
    cases h₁ : v.spliced? <;> cases h₂ : w.spliced? <;> rw [h₁, h₂] at hv
    · exact .inl ⟨rfl, rfl⟩
    · cases hv
    · cases hv
    · rcases splices_same hs with ⟨h, h'⟩ | ⟨cs, cs', h, h', hl⟩
      · exact .inl ⟨by simp [h], by simp [h']⟩
      · exact .inr ⟨_, _, by simp [h]; rfl, by simp [h']; rfl, by simp [hl]⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- Environments that bind the same names, to values that nothing tells apart. -/
inductive EnvSame : Env → Env → Prop
  | nil : EnvSame [] []
  | cons {x : Name} {v w : Val} {env env' : Env} : Same v w → EnvSame env env' →
      EnvSame ((x, v) :: env) ((x, w) :: env')

theorem EnvSame.lookup {env env' : Env} (h : EnvSame env env') (x : Name) :
    (env.lookup x = none ∧ env'.lookup x = none) ∨
      ∃ v w, env.lookup x = some v ∧ env'.lookup x = some w ∧ Same v w := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons y v w _ _ h _ ih =>
    rw [List.lookup_cons, List.lookup_cons]
    cases x == y with
    | true => exact .inr ⟨v, w, rfl, rfl, h⟩
    | false => exact ih

theorem EnvSame.zip : ∀ (xs : List Name) {vs ws : List Val}, SameAll vs ws → EnvSame (xs.zip vs) (xs.zip ws)
  | [], _, _, _ => .nil
  | _ :: _, [], [], _ => .nil
  | _ :: xs, _ :: _, _ :: _, .cons h hs => .cons h (EnvSame.zip xs hs)
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by cases h

theorem evalAll_same {ev ev' : Term → Run Val} {f : Recode} (h : ∀ t, RunSame Same (ev t) (ev' (t.recode f))) :
    ∀ ts, RunSame SameAll (evalAll ev ts) (evalAll ev' (recodeAll f ts))
  | [] => .pure .nil
  | t :: ts => .bind (h t) fun _ _ hv => .bind (evalAll_same h ts) fun _ _ hvs => .pure (.cons hv hvs)

theorem turns_same {body body' : Val → Val → Run Val}
    (h : ∀ a b v w, Same a b → Same v w → RunSame Same (body a v) (body' b w)) :
    ∀ {vs ws : List Val} (a b : Val), SameAll vs ws → Same a b → RunSame Same (turns body a vs) (turns body' b ws)
  | [], [], _, _, _, ha => .pure ha
  | _ :: _, _ :: _, a, b, .cons hv hvs, ha => .step (.bind (h a b _ _ ha hv) fun a' b' ha' => turns_same h a' b' hvs ha')
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

theorem find_recode (f : Recode) (g : Name) : ∀ fns : List Fn,
    (fns.map (·.recode f)).find? (·.name == g) = (fns.find? (·.name == g)).map (·.recode f)
  | [] => rfl
  | d :: fns => by
    simp only [List.map_cons, List.find?_cons]
    change (match d.name == g with | true => _ | false => _) = _
    cases d.name == g with
    | true => rfl
    | false => exact find_recode f g fns

/-- **A run is blind to code** (macros.outside-run): with other code in every quote, in another
expansion, and from values that differ in their code and in the names that `fresh` made, a run
takes the same steps and ends alike. -/
theorem blind {fns : List Fn} {k k' : Nat} (f : Recode) : ∀ (fuel frames : Nat) {env env' : Env} (t : Term),
    EnvSame env env' → RunSame Same (eval fns k fuel frames env t)
      (eval (fns.map (·.recode f)) k' fuel frames env' (t.recode f))
  | 0, _, _, _, _, _ => fun _ => .none
  | fuel + 1, frames, env, env', t, he => by
    have ih := fun t {frames} {env env'} he => @blind fns k k' f fuel frames env env' t he
    have all := fun ts => evalAll_same (f := f) (fun t => ih t (frames := frames) he) ts
    cases t with
    | var x =>
      simp only [Term.recode, eval]
      rcases he.lookup x with ⟨h₁, h₂⟩ | ⟨v, w, h₁, h₂, h⟩ <;> rw [h₁, h₂]
      · exact .ends .stuck
      · exact .pure h
    | int n => exact .pure .int
    | bool b => exact .pure .bool
    | str s => exact .pure .str
    | list es => exact .bind (all es) fun _ _ h => .pure h
    | letE x e b => exact .bind (ih e he) fun _ _ h => ih b (.cons h he)
    | ite c a b =>
      refine .bind (ih c he) fun v w h => ?_
      cases h with
      | @bool v => cases v; exact ih b he; exact ih a he
      | _ => exact .ends .stuck
    | native p es => exact .bind (all es) fun _ _ h => .step (native_same p h)
    | call g es =>
      refine .bind (all es) fun vs ws h => ?_
      rw [find_recode]
      cases fns.find? (·.name == g) with
      | none => exact .ends .stuck
      | some d =>
        change RunSame Same (if d.params.length = vs.length then _ else _) (if d.params.length = ws.length then _ else _)
        rw [← h.length]
        split
        · refine .step ?_
          cases frames with
          | zero => exact .ends .stopped
          | succ frames => exact ih d.body (.zip _ h)
        · exact .ends .stuck
    | loop a x i xs b =>
      refine .bind (ih i he) fun v w h => .bind (ih xs he) fun vs ws hs => ?_
      cases hs with
      | nil => exact .pure h
      | cons h₁ h₂ => exact turns_same (fun _ _ _ _ ha hv => ih b (.cons hv (.cons ha he))) v w (.cons h₁ h₂) h
      | _ => exact .ends .stuck
    | quote hs code es =>
      refine .bind (all es) fun vs ws h => ?_
      rcases splices_same h with ⟨h₁, h₂⟩ | ⟨cs, cs', h₁, h₂, hl⟩ <;> rw [h₁, h₂]
      · exact .ends .stuck
      · dsimp only
        rw [hl]
        split
        · exact .pure .code
        · exact .ends .stuck
    | fresh e =>
      refine .bind (ih e he) fun v w h => ?_
      cases h with
      | str => exact fun
        | 0 => .some .stopped
        | n + 1 => .some (.val (.name (by rw [text_fresh, text_fresh])))
      | _ => exact .ends .stuck
    | raise e => exact .bind (ih e he) fun _ _ h => .ends (.raised h)

/-- A value with no code and no name in it, which a program can write, compare or return. -/
inductive Shown : Val → Prop
  | int {n : Int} : Shown (.int n)
  | bool {b : Bool} : Shown (.bool b)
  | str {s : String} : Shown (.str s)
  | list {vs : List Val} : (∀ v ∈ vs, Shown v) → Shown (.list vs)

theorem Same.shown {v w : Val} (h : Same v w) (hv : Shown v) : v = w := by
  induction h with
  | cons _ _ ih ih' =>
    cases hv with
    | list hv =>
      rw [ih (hv _ List.mem_cons_self), Val.list.inj (ih' (.list fun v h => hv v (List.mem_cons_of_mem _ h)))]
  | name | code => cases hv
  | _ => rfl

/-- **No observable shows a quote or a fresh name** (macros.outside-run): a function called in an
ordinary run, whose result is no code, gives the same result whatever its quotes write, whatever
names `fresh` makes, and whatever code it is given.

Missing from macros.outside-run: the spans of what a quote and `fresh` make, and that no token can
be made in such a run. -/
theorem outside_run {fns : List Fn} {k k' fuel frames n n' : Nat} (f : Recode) {env env' : Env} {t : Term}
    {v : Val} (he : EnvSame env env') (hv : Shown v)
    (h : eval fns k fuel frames env t n = some (.val v, n')) :
    eval (fns.map (·.recode f)) k' fuel frames env' (t.recode f) n = some (.val v, n') := by
  have := blind (fns := fns) (k := k) (k' := k') f fuel frames t he n
  rw [h] at this
  generalize eval (fns.map (·.recode f)) k' fuel frames env' (t.recode f) n = r at this ⊢
  cases this with
  | some h => cases h with
    | val h => rw [h.shown hv]

/-- `fresh("tmp").text()` is `tmp` in every run, and two calls make two names. -/
example : (eval [] 0 9 1 [] (.native .text [.fresh (.str "tmp")]) 9).map Prod.fst = some (.val (.str "tmp")) ∧
    freshName 0 8 "tmp" ≠ freshName 0 7 "tmp" := ⟨rfl, by decide⟩

/-- `[quote { 1 }].len()` is 1, whatever the quote writes. -/
example : (eval [] 0 9 1 [] (.native .len [.list [.quote [] (fun _ _ => .int 1) []]]) 9).map Prod.fst =
    some (.val (.int 1)) := rfl

end Stilt.Staging.Meta
