import Stilt.Grammar.Placement

/-!
# The inside of a declaration

`LeavesOpen` says of some tokens that they begin a `fn`, a `type`, a `const` or a `test` and leave
a bracket of it open. The points of the productions that the parser can be at after them are
`Outer` and `Inner`, and `outer_at` and `inner_at` say what those go on with. `production_balance`
says that a production closes each bracket that it opens.

The blocks of an `impl`, a `trait`, an `effect` and a `handler` hold declarations, and a use of a
macro holds any tokens. `LeavesOpen` leaves them out.
-/

namespace Stilt.Grammar

open Stilt.Lexical

/-! ## Classes, without what the tokens after them say -/

/-- The class that a token has whatever comes after it. -/
def Class.plain : Class → Class
  | .recordBrace | .nameBrace => .punct .lbrace
  | .spliceDollar | .spreadDollar => .punct .dollar
  | .lowerColon | .word _ | .wordColon _ | .withoutBrace | .withoutDot => .lower
  | .upperColon => .upper
  | c => c

def Class.opens (c : Class) : Bool :=
  c.plain == .punct .lparen || c.plain == .punct .lbracket || c.plain == .punct .lbrace

def Class.weight (c : Class) : Int :=
  if c.opens then 1
  else if c = .punct .rparen ∨ c = .punct .rbracket ∨ c = .punct .rbrace then -1 else 0

/-- How many brackets some tokens leave open. -/
def depth : List Class → Int
  | [] => 0
  | c :: cs => c.weight + depth cs

theorem depth_append (a b : List Class) : depth (a ++ b) = depth a + depth b := by
  induction a with
  | nil => simp [depth]
  | cons c a ih => simp only [List.cons_append, depth, ih]; omega

/-- The words that begin a declaration (errors.parts). -/
def declaring : List Class :=
  [.use, .impl, .pub, .extern, .fn, .type, .trait, .const, .test, .syntax, .effect, .macro].map
    .keyword

/-- What `fn` and `type` come before, where they begin no declaration. -/
def Class.follows (c : Class) : Bool := c.opens || c == .punct .lt

/-- The words before a block that holds declarations, and `module` and `use`. -/
def holders : List Keyword :=
  [.module, .use, .impl, .trait, .effect, .syntax, .macro, .handler]

/-- Some tokens, by their plain classes, that begin a `fn`, a `type`, a `const` or a `test` and
leave a bracket of it open. -/
structure LeavesOpen (cs : List Class) : Prop where
  /-- No block in them holds declarations. -/
  held : ∀ k ∈ holders, .keyword k ∉ cs
  /-- No macro is used: a name and `!` before a bracket. -/
  used : ∀ i < cs.length, cs[i]? = some .lower → cs[i + 1]? = some (.punct .bang) →
    (cs[i + 2]?).any Class.opens = false
  opened : 0 < depth cs
  /-- No separator ends the declaration. -/
  whole : ∀ i < cs.length, cs[i]? = some (.punct .semi) → depth (cs.take i) ≠ 0
  ended : .endOfFile ∉ cs

instance (cs : List Class) : Decidable (LeavesOpen cs) :=
  decidable_of_iff ((∀ k ∈ holders, .keyword k ∉ cs)
      ∧ (∀ i < cs.length, cs[i]? = some .lower → cs[i + 1]? = some (.punct .bang) →
        (cs[i + 2]?).any Class.opens = false)
      ∧ 0 < depth cs
      ∧ (∀ i < cs.length, cs[i]? = some (.punct .semi) → depth (cs.take i) ≠ 0)
      ∧ .endOfFile ∉ cs)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
      fun h => ⟨h.held, h.used, h.opened, h.whole, h.ended⟩⟩

/-- Doc comments after the tokens change nothing. -/
theorem LeavesOpen.docs {cs ds : List Class} (h : LeavesOpen cs)
    (hd : ∀ d ∈ ds, d = .doc ∨ d = .strayDoc) : LeavesOpen (cs ++ ds) := by
  have at_ : ∀ {i : Nat} {c : Class}, (cs ++ ds)[i]? = some c → c ≠ .doc → c ≠ .strayDoc →
      cs[i]? = some c ∧ i < cs.length := by
    intro i c hi h₁ h₂
    by_cases hl : i < cs.length
    · exact ⟨by rwa [List.getElem?_append_left hl] at hi, hl⟩
    · rw [List.getElem?_append_right (by omega)] at hi
      rcases hd c (List.mem_of_getElem? hi) with h | h
      · exact absurd h h₁
      · exact absurd h h₂
  have zero : ∀ ds : List Class, (∀ d ∈ ds, d = .doc ∨ d = .strayDoc) → depth ds = 0 := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro h
      have := ih fun e he => h e (List.mem_cons_of_mem _ he)
      rcases h d List.mem_cons_self with rfl | rfl <;> simp only [depth, this] <;> rfl
  refine ⟨fun k hk hm => ?_, fun i _ h₁ h₂ => ?_, ?_, fun i _ h₁ => ?_, fun hm => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.held k hk hm
    · rcases hd _ hm with h | h <;> cases h
  · obtain ⟨h₁, hl⟩ := at_ h₁ nofun nofun
    obtain ⟨h₂, _⟩ := at_ h₂ nofun nofun
    have := h.used i hl h₁ h₂
    cases h₃ : (cs ++ ds)[i + 2]? with
    | none => rfl
    | some e =>
      rw [Option.any_some, ← Bool.not_eq_true]
      intro he
      obtain ⟨h₃, _⟩ := at_ h₃ (by rintro rfl; cases he) (by rintro rfl; cases he)
      rw [h₃, Option.any_some, he] at this
      cases this
  · rw [depth_append, zero ds hd, Int.add_zero]; exact h.opened
  · obtain ⟨h₁, hl⟩ := at_ h₁ nofun nofun
    rw [List.take_append_of_le_length (by omega)]
    exact h.whole i hl h₁
  · rcases List.mem_append.1 hm with hm | hm
    · exact h.ended hm
    · rcases hd _ hm with h | h <;> cases h

/-! ## Brackets close in the production that opens them -/

/-- The weight of the tokens of a symbol. -/
def symWeight : Sym Term Name → Int
  | .term t => (t.classes.head?.map (·.weight)).getD 0
  | .node _ => 0

theorem symWeight_eq (t : Term) : ∀ c ∈ t.classes, c.weight = symWeight (.term t) := by
  have : t.classes.all (·.weight = symWeight (.term t)) := by
    cases t with
    | punct p => cases p <;> decide +kernel
    | keyword k => cases k <;> decide +kernel
    | word w => cases w <;> decide +kernel
    | _ => decide +kernel
  simpa using this

/-- How many brackets what a right-hand side generates leaves open, if it is the same for all. -/
def balance : Rx Term Name → Option Int
  | .eps => some 0
  | .sym s => some (symWeight s)
  | .seq a b => (balance a).bind fun m => (balance b).map (m + ·)
  | .alt a b => if balance a = balance b then balance a else none
  | .star a => if balance a = some 0 then some 0 else none

theorem balance_gen {r : Side} {w : List (Sym Term Name)} (h : r.Gen w) :
    ∀ {b : Int}, balance r = some b → (w.map symWeight).sum = b := by
  induction h with
  | eps => intro b hb; simpa [balance] using hb
  | sym s => intro b hb; simpa [balance] using hb
  | seq _ _ iha ihb =>
    intro b hb
    simp only [balance, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨m, hm, n, hn, rfl⟩ := hb
    simp [iha hm, ihb hn]
  | left _ ih =>
    intro b hb
    simp only [balance] at hb
    split at hb
    · exact ih hb
    · cases hb
  | right _ ih =>
    intro b hb
    simp only [balance] at hb
    split at hb
    · rename_i e; exact ih (e ▸ hb)
    · cases hb
  | none =>
    intro b hb
    simp only [balance] at hb
    split at hb <;> simp_all
  | more _ _ iha ihb =>
    intro b hb
    have := ihb hb
    simp only [balance] at hb
    split at hb
    · rename_i e; simp [iha e, this]
    · cases hb

theorem balance_checked : Name.all.all (fun n => balance (production n) = some 0) := by
  decide +kernel

/-- A production closes each bracket that it opens. -/
theorem production_balance (n : Name) : balance (production n) = some 0 := by
  simpa using List.all_eq_true.1 balance_checked n n.mem_all

/-- The brackets that trees leave open are those of their symbols. -/
theorem depth_derives {f : Forest Term Name Seen} (h : grammar.Derives Seen.index f) :
    depth (f.yield.map (·.class_)) = (f.syms.map symWeight).sum := by
  induction f with
  | nil => rfl
  | leaf t a r ih =>
    simp only [Forest.yield, Forest.syms, List.map_cons, depth, List.sum_cons, ih h.2,
      symWeight_eq t a.class_ (mem_classes.1 h.1)]
  | node n k r ihk ihr =>
    have := balance_gen h.1 (production_balance n)
    simp only [Forest.yield, Forest.syms, List.map_append, depth_append, List.map_cons,
      List.sum_cons, ihk h.2.1, ihr h.2.2, this]
    rfl

/-- Tokens, by their plain classes. -/
def kinds (us : List Seen) : List Class := us.map (·.class_.plain)

theorem plain_plain (c : Class) : c.plain.plain = c.plain := by cases c <;> rfl

theorem opens_plain (c : Class) : c.plain.opens = c.opens := by simp [Class.opens, plain_plain]

theorem weight_plain (c : Class) : c.plain.weight = c.weight := by
  cases c <;> first | rfl | simp [Class.plain]

theorem depth_kinds (us : List Seen) : depth (us.map (·.class_)) = depth (kinds us) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [kinds, List.map_cons, depth, weight_plain] at ih ⊢; rw [ih]

/-- So does what the parser reads as a name. -/
theorem balanced {n : Name} {f : Forest Term Name Seen} {rest : List Seen}
    (h : grammar.Canon Seen.index [production n] f rest) : depth (kinds f.yield) = 0 := by
  obtain ⟨⟨r, hr, hg⟩, hd⟩ := h.derives
  rw [List.mem_singleton.1 hr] at hg
  rw [← depth_kinds, depth_derives hd]
  exact balance_gen hg (production_balance n)

/-! ## The points inside a declaration -/

/-- What can come before the word of a declaration. -/
def isPrefix : Sym Term Name → Bool
  | .term t => t ∈ [.doc, .keyword .pub, .keyword .extern, .word .meta]
  | .node _ => false

/-- Whether a `!` at a point is that of a macro. -/
def usesMacro (p : Point Term Name) : Bool :=
  p.heads.contains (.term (.punct .bang))
    && (p.next (.term (.punct .bang))).heads.contains (.node .paren)

/-- Whether a point goes on with a symbol in the tokens that `LeavesOpen` allows. -/
def allowed (p : Point Term Name) : Sym Term Name → Bool
  | .term (.keyword k) => k ∉ holders
  | .term (.punct .bang) => !usesMacro p
  | _ => true

/-- The names whose productions begin with the word of a declaration, and `item`. -/
def declared : List Name := [.item, .fn, .typeDecl, .const, .test]

/-- The names that can be read inside a declaration. -/
def inside : List Name := Name.all.filter (· ∉ declared ++ [.file, .inherentMember, .implMember,
  .implWhere, .trait, .traitMember, .effect, .operation, .syntax, .macroArm, .matcher,
  .templateItem, .paren, .bracket, .brace, .macro])

/-- A point before the word of a declaration. -/
inductive Outer (n : Name) : Point Term Name → Prop where
  | start : Outer n [production n]
  | step {p s} : Outer n p → s ∈ p.heads → isPrefix s → Outer n (p.next s)

/-- A point after it. -/
inductive Inner (n : Name) : Point Term Name → Prop where
  | start : n ∉ declared → Inner n [production n]
  | enter {p s} : n ∈ declared → Outer n p → s ∈ p.heads → isPrefix s = false → allowed p s →
      Inner n (p.next s)
  | step {p s} : Inner n p → s ∈ p.heads → allowed p s → Inner n (p.next s)

def outerPoints (n : Name) : Option (List (Point Term Name)) :=
  Grammar.collect (fun p => (p.heads.filter isPrefix).map p.next) tables.fuel [[production n]] []

def innerPoints (n : Name) (outer : List (Point Term Name)) : Option (List (Point Term Name)) :=
  Grammar.collect (fun p => (p.heads.filter (allowed p)).map p.next) tables.fuel
    (if n ∈ declared then outer.flatMap fun p =>
      (p.heads.filter fun s => !isPrefix s && allowed p s).map p.next
    else [[production n]]) []

theorem mem_outerPoints {n : Name} {ps : List (Point Term Name)} (h : outerPoints n = some ps)
    {p : Point Term Name} (hp : Outer n p) : p ∈ ps := by
  obtain ⟨h₁, _, h₃⟩ := Grammar.collect_spec h (by simp)
  induction hp with
  | start => exact h₁ _ (by simp)
  | step _ hs hf ih =>
    exact h₃ _ ih _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, hf⟩))

theorem mem_innerPoints {n : Name} {os ps : List (Point Term Name)} (ho : outerPoints n = some os)
    (h : innerPoints n os = some ps) {p : Point Term Name} (hp : Inner n p) : p ∈ ps := by
  obtain ⟨h₁, _, h₃⟩ := Grammar.collect_spec h (by simp)
  induction hp with
  | start hn => exact h₁ _ (by simp [hn])
  | enter hn hp hs hx ha =>
    refine h₁ _ ?_
    rw [ite_eq_left hn, List.mem_flatMap]
    exact ⟨_, mem_outerPoints ho hp, List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simp [hx, ha]⟩)⟩
  | step _ hs ha ih => exact h₃ _ ih _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, ha⟩))

/-! ## What the points go on with -/

/-- The set of the classes that are as `f` says. -/
def setWhere (f : Class → Bool) : Nat := setOf (allClasses.filter f)

theorem mem_setWhere {f : Class → Bool} {c : Class} : (setWhere f).testBit c.index ↔ f c := by
  rw [setWhere, mem_setOf, List.mem_filter]
  exact and_iff_right (List.mem_of_find?_eq_some (classOf_index c))

def opensSet : Nat := literal% setWhere Class.opens
def followsSet : Nat := literal% setWhere Class.follows
def declaringSet : Nat := literal% setWhere (· ∈ declaring)
def lowerSet : Nat := literal% setWhere (·.plain = .lower)

/-- The sets above, written out once, are what they say. -/
theorem sets_eq : opensSet = setWhere Class.opens ∧ followsSet = setWhere Class.follows
    ∧ declaringSet = setWhere (· ∈ declaring) ∧ lowerSet = setWhere (·.plain = .lower) := by
  decide +kernel

/-- Whether the first tokens of the symbols of a point are all in a set. -/
def beginWith (p : Point Term Name) (cs : Nat) : Bool :=
  Grammar.subset (grammar.union p.heads) cs

/-- Whether a terminal stands for no token of a set. -/
def avoids (t : Term) (cs : Nat) : Bool := grammar.mask t &&& cs == 0

theorem avoids_spec {t : Term} {f : Class → Bool} (h : avoids t (setWhere f)) {c : Class}
    (hc : c ∈ t.classes) : f c = false := by
  rw [avoids, beq_iff_eq] at h
  have := congrArg (·.testBit c.index) h
  simp only [Nat.testBit_and, mem_classes.2 hc, Bool.true_and, Nat.zero_testBit] at this
  rw [← Bool.not_eq_true, ← mem_setWhere, this]
  exact Bool.false_ne_true

/-- Before a `!` of a macro there is a name, and a bracket after it. -/
def macroAt (p : Point Term Name) (s : Sym Term Name) : Bool :=
  (match s with
    | .term t => !usesMacro (p.next s) || Grammar.subset (grammar.mask t) lowerSet
    | .node _ => !usesMacro (p.next s))
  && (!usesMacro p || beginWith (p.next (.term (.punct .bang))) opensSet)

/-- Inside a declaration, a word that begins one is before a bracket. -/
def innerAt (p : Point Term Name) : Bool :=
  p.heads.all fun s => macroAt p s && match s with
    | .term t => t ≠ .token && (avoids t declaringSet
        || !(p.next s).nullable && beginWith (p.next s) followsSet)
    | .node n => n ∈ inside && !usesMacro [production n]

/-- Before the word of a declaration there is no bracket. -/
def outerAt (p : Point Term Name) : Bool :=
  !usesMacro p && p.heads.all fun s => macroAt p s && match s with
    | .term t => t ≠ .token && (!isPrefix s || avoids t opensSet)
    | .node n => n ∈ declared && !usesMacro [production n]
        || n ∈ inside && !usesMacro [production n]
        || Grammar.subset (grammar.first n) (setOf (holders.map .keyword))

theorem points_checked : Name.all.all (fun n => !(n ∈ declared || n ∈ inside) ||
    match outerPoints n with
    | none => false
    | some os => (n ∉ declared || os.all outerAt) &&
      match innerPoints n os with
      | none => false
      | some ps => ps.all innerAt) := by decide +kernel

theorem outer_at {n : Name} {p : Point Term Name} (hn : n ∈ declared) (hp : Outer n p) :
    outerAt p := by
  have := List.all_eq_true.1 points_checked n n.mem_all
  simp only [hn, decide_true, Bool.true_or, Bool.not_true, Bool.false_or, not_true_eq_false,
    decide_false] at this
  split at this
  · cases this
  · rename_i os ho
    exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 this).1 p (mem_outerPoints ho hp)

theorem inner_at {n : Name} {p : Point Term Name} (hn : n ∈ declared ∨ n ∈ inside)
    (hp : Inner n p) : innerAt p := by
  have := List.all_eq_true.1 points_checked n n.mem_all
  have hn : (decide (n ∈ declared) || decide (n ∈ inside)) = true := by simpa using hn
  simp only [hn, Bool.not_true, Bool.false_or] at this
  split at this
  · cases this
  · rename_i os ho
    have := (Bool.and_eq_true_iff.1 this).2
    split at this
    · cases this
    · rename_i ps hi
      exact List.all_eq_true.1 this p (mem_innerPoints ho hi hp)

end Stilt.Grammar
