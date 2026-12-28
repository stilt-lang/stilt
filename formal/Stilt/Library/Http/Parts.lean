import Stilt.Library.Http.Messages

/-!
# The parts of a message

Each part of a message on its own, as the Reference describes it (std.http-messages): a request
line, a status line, headers up to an empty line, chunks up to one of size 0. The readers of
`std.http` read a part exactly when the connection holds it. `Errors.lean` says which part they
name when it doesn't.
-/

namespace Stilt.Library.Http

variable (N : Natives)

/-- Headers up to an empty line, and what follows them. -/
inductive Heads : List Nat → Headers → List Nat → Prop
  | done {conn rest} : readLine N conn = some ([], rest) → Heads conn [] rest
  | more {conn name value conn' hs rest} : readLine N conn = some (name ++ 58 :: value, conn') →
      58 ∉ name → name ≠ [] → trim name = name → Heads conn' hs rest →
      Heads conn ((name, trim value) :: hs) rest

/-- The size of the chunk that `l` starts: its hexadecimal digits, before a `;`. -/
def Size (l : Text) (n : Nat) : Prop :=
  hexNumber (trim (((splitOnce 59 l).map Prod.fst).getD l)) = some n

/-- Chunks up to one of size 0: their bytes, and what follows the line of that one. -/
inductive Pieces : List Nat → List Nat → List Nat → Prop
  | last {conn l rest} : readLine N conn = some (l, rest) → Size l 0 → Pieces conn [] rest
  | more {conn l conn' n next bytes rest} : readLine N conn = some (l, conn') → Size l (n + 1) →
      n + 1 ≤ conn'.length → readLine N (conn'.drop (n + 1)) = some ([], next) →
      Pieces next bytes rest → Pieces conn (conn'.take (n + 1) ++ bytes) rest

/-- A request line of three parts separated by single spaces, the last starting with `HTTP/1.`. -/
def RequestLine (conn : List Nat) (method target : Text) (rest : List Nat) : Prop :=
  ∃ v, readLine N conn = some (method ++ 32 :: (target ++ 32 :: v), rest) ∧
    32 ∉ method ∧ 32 ∉ target ∧ 32 ∉ v ∧ version.isPrefixOf v

/-- A status line: a version starting with `HTTP/1.`, a space and a code of three ASCII digits,
then nothing or a space and a reason. -/
def StatusLine (conn : List Nat) (status : Int) (rest : List Nat) : Prop :=
  ∃ v code reason, readLine N conn = some (v ++ 32 :: (code ++ reason), rest) ∧ 32 ∉ v ∧
    version.isPrefixOf v ∧ code.length = 3 ∧ (∀ b ∈ code, 48 ≤ b ∧ b ≤ 57) ∧
    (reason = [] ∨ ∃ r, reason = 32 :: r) ∧ N.toI64 code = some status

/-- Whether `Transfer-Encoding` is `chunked`, in any case. -/
def InChunks (hs : Headers) : Prop :=
  sameText ((headerOf hs (ascii "Transfer-Encoding")).getD []) (ascii "chunked") = true

/-- The parts of a body that can be missing, after the headers `hs`. -/
inductive BodyFails (hs : Headers) (conn : List Nat) : Part → Prop
  | chunk : InChunks hs → (∀ b r, ¬ Pieces N conn b r) → BodyFails hs conn .chunk
  | trailer {b r} : InChunks hs → Pieces N conn b r → (∀ t r', ¬ Heads N r t r') →
      BodyFails hs conn .header
  | length {t} : ¬ InChunks hs → headerOf hs lengthName = some t →
      (∀ n : Nat, N.toI64 t ≠ some (n : Int)) → BodyFails hs conn .contentLength
  | short {t} {n : Nat} : ¬ InChunks hs → headerOf hs lengthName = some t →
      N.toI64 t = some (n : Int) → conn.length < n → BodyFails hs conn .body

variable {N}

theorem readLine_shorter {conn l rest} (h : readLine N conn = some (l, rest)) :
    rest.length < conn.length := by
  unfold readLine at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have := List.length_pos_iff.2 hc
    have := (List.dropWhile_sublist (l := conn) (· != 10)).length_le
    rw [List.length_tail]; omega

theorem Heads.line {conn l conn' : List Nat} {hs : Headers} {rest : List Nat}
    (h : Heads N conn hs rest) (hl : readLine N conn = some (l, conn')) :
    l = [] ∨ ∃ name value hs', l = name ++ 58 :: value ∧ 58 ∉ name ∧ name ≠ [] ∧
      trim name = name ∧ Heads N conn' hs' rest := by
  cases h with
  | done h => rw [hl] at h; exact .inl (Prod.mk.inj (Option.some.inj h)).1
  | more h h1 h2 h3 h4 =>
    rw [hl] at h
    obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨_, _, _, h5, h1, h2, h3, h6 ▸ h4⟩

theorem readHeaders_reads : ∀ {turns : Nat} (acc : Headers) {conn : List Nat},
    conn.length < turns →
    (∃ hs rest, Heads N conn hs rest ∧ readHeaders N turns acc conn = .ok (acc ++ hs, rest)) ∨
    (readHeaders N turns acc conn = .error .header ∧ ∀ hs rest, ¬ Heads N conn hs rest) := by
  intro turns
  induction turns with
  | zero => intro acc conn h; exact absurd h (Nat.not_lt_zero _)
  | succ turns ih =>
    intro acc conn h
    unfold readHeaders
    cases hl : readLine N conn with
    | none =>
      refine .inr ⟨rfl, fun hs rest hh => ?_⟩
      cases hh with
      | done h' => rw [hl] at h'; cases h'
      | more h' => rw [hl] at h'; cases h'
    | some p =>
      obtain ⟨l, conn'⟩ := p
      dsimp only
      by_cases he : l = []
      · subst he
        exact .inl ⟨[], conn', .done hl, by simp⟩
      rw [ite_eq_right he]
      cases hs : splitOnce 58 l with
      | none =>
        refine .inr ⟨rfl, fun hs' rest hh => ?_⟩
        rcases hh.line hl with h' | ⟨name, value, _, rfl, _⟩
        · exact he h'
        · exact splitOnce_none.1 hs (by simp)
      | some q =>
        obtain ⟨name, value⟩ := q
        obtain ⟨hv, hn⟩ := splitOnce_some.1 hs
        dsimp only
        have hno : ∀ {hs' rest}, Heads N conn hs' rest → name ≠ [] ∧ trim name = name ∧
            ∃ hs'', Heads N conn' hs'' rest := by
          intro hs' rest hh
          rcases hh.line hl with h' | ⟨name', value', hs'', h1, h2, h3, h4, h5⟩
          · exact absurd h' he
          · rw [splitOnce_some.2 ⟨h1, h2⟩] at hs; cases hs
            exact ⟨h3, h4, hs'', h5⟩
        by_cases hb : name = [] ∨ trim name ≠ name
        · rw [ite_eq_left hb]
          exact .inr ⟨rfl, fun hs' rest hh => hb.elim (hno hh).1 fun h => h (hno hh).2.1⟩
        · rw [ite_eq_right hb]
          have hb := not_or.1 hb
          have hb2 : trim name = name := Classical.not_not.1 hb.2
          have hlt := readLine_shorter hl
          rcases ih (acc ++ [(name, trim value)]) (conn := conn') (by omega) with
            ⟨hs', rest, hh, hr⟩ | ⟨hr, hnone⟩
          · exact .inl ⟨_, rest, .more (hv ▸ hl) hn hb.1 hb2 hh, by rw [hr]; simp⟩
          · refine .inr ⟨hr, fun hs' rest hh => ?_⟩
            obtain ⟨_, _, hs'', h5⟩ := hno hh
            exact hnone _ _ h5

theorem Size.unique {l : Text} {n m : Nat} (h : Size l n) (h' : Size l m) : n = m :=
  Option.some.inj (h.symm.trans h')

theorem Pieces.line {conn l conn' bs rest : List Nat} (h : Pieces N conn bs rest)
    (hl : readLine N conn = some (l, conn')) :
    (Size l 0 ∧ rest = conn') ∨ ∃ n next bs', Size l (n + 1) ∧ n + 1 ≤ conn'.length ∧
      readLine N (conn'.drop (n + 1)) = some ([], next) ∧ Pieces N next bs' rest := by
  cases h with
  | last h h1 =>
    rw [hl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨h1, rfl⟩
  | more h h1 h2 h3 h4 =>
    rw [hl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inr ⟨_, _, _, h1, h2, h3, h4⟩

theorem Pieces.end_unique {conn bs rest : List Nat} (h : Pieces N conn bs rest) :
    ∀ {bs' rest'}, Pieces N conn bs' rest' → rest' = rest := by
  induction h with
  | last hl hz =>
    intro bs' rest' h'
    rcases h'.line hl with ⟨_, h⟩ | ⟨n, _, _, hs, _⟩
    · exact h
    · exact absurd (hz.unique hs) (by omega)
  | more hl hz _ hn _ ih =>
    intro bs' rest' h'
    rcases h'.line hl with ⟨hs, _⟩ | ⟨n, _, _, hs, _, hn', h''⟩
    · exact absurd (hz.unique hs) (by omega)
    · cases Nat.succ.inj (hz.unique hs)
      rw [hn] at hn'; cases hn'
      exact ih h''

theorem readChunks_more {conn l conn' : List Nat} {n : Nat} (hl : readLine N conn = some (l, conn'))
    (hs : Size l (n + 1)) (turns : Nat) (acc : List Nat) :
    readChunks N (turns + 1) acc conn =
      if (conn'.take (n + 1)).length ≠ n + 1 then .error .chunk
      else match readLine N (conn'.drop (n + 1)) with
        | some ([], next) => readChunks N turns (acc ++ conn'.take (n + 1)) next
        | _ => .error .chunk := by
  conv => lhs; unfold readChunks
  rw [hl]
  dsimp only
  rw [show hexNumber (trim (((splitOnce 59 l).map Prod.fst).getD l)) = some (n + 1) from hs]
  rfl

theorem readChunks_reads : ∀ {turns : Nat} (acc : List Nat) {conn : List Nat},
    conn.length < turns →
    (∃ bs rest, Pieces N conn bs rest ∧ readChunks N turns acc conn =
      (readHeaders N (rest.length + 1) [] rest).map fun r => (N.repair (acc ++ bs), r.2)) ∨
    (readChunks N turns acc conn = .error .chunk ∧ ∀ bs rest, ¬ Pieces N conn bs rest) := by
  intro turns
  induction turns with
  | zero => intro acc conn h; exact absurd h (Nat.not_lt_zero _)
  | succ turns ih =>
    intro acc conn h
    cases hl : readLine N conn with
    | none =>
      unfold readChunks
      rw [hl]
      refine .inr ⟨rfl, fun bs rest hh => ?_⟩
      cases hh with
      | last h' => rw [hl] at h'; cases h'
      | more h' => rw [hl] at h'; cases h'
    | some p =>
      obtain ⟨l, conn'⟩ := p
      have hlt := readLine_shorter hl
      cases hs : hexNumber (trim (((splitOnce 59 l).map Prod.fst).getD l)) with
      | none =>
        unfold readChunks
        rw [hl]; dsimp only; rw [hs]
        refine .inr ⟨rfl, fun bs rest hh => ?_⟩
        rcases hh.line hl with ⟨h', _⟩ | ⟨_, _, _, h', _⟩ <;>
          exact absurd (hs.symm.trans h') (by simp)
      | some size =>
        cases size with
        | zero =>
          unfold readChunks
          rw [hl]; dsimp only; rw [hs]
          exact .inl ⟨[], conn', .last hl hs, by simp⟩
        | succ n =>
          rw [readChunks_more hl hs]
          have only : ∀ {bs rest}, Pieces N conn bs rest → n + 1 ≤ conn'.length ∧
              ∃ next bs', readLine N (conn'.drop (n + 1)) = some ([], next) ∧
                Pieces N next bs' rest := by
            intro bs rest hh
            rcases hh.line hl with ⟨h', _⟩ | ⟨m, next, bs', h', h1, h2, h3⟩
            · exact absurd (Size.unique hs h') (by omega)
            · cases Nat.succ.inj (Size.unique hs h'); exact ⟨h1, next, bs', h2, h3⟩
          by_cases hc : (conn'.take (n + 1)).length ≠ n + 1
          · rw [ite_eq_left hc]
            refine .inr ⟨rfl, fun bs rest hh => hc ?_⟩
            rw [List.length_take]; have := (only hh).1; omega
          · rw [ite_eq_right hc]
            have hc : n + 1 ≤ conn'.length := by rw [List.length_take] at hc; omega
            cases hn : readLine N (conn'.drop (n + 1)) with
            | none =>
              refine .inr ⟨rfl, fun bs rest hh => ?_⟩
              obtain ⟨_, _, _, h', _⟩ := only hh
              rw [hn] at h'; cases h'
            | some q =>
              obtain ⟨m, next⟩ := q
              cases m with
              | cons b m =>
                refine .inr ⟨rfl, fun bs rest hh => ?_⟩
                obtain ⟨_, _, _, h', _⟩ := only hh
                rw [hn] at h'; cases h'
              | nil =>
                have hlt' := readLine_shorter hn
                rw [List.length_drop] at hlt'
                dsimp only
                rcases ih (acc ++ conn'.take (n + 1)) (conn := next) (by omega) with
                  ⟨bs, rest, hp, hr⟩ | ⟨hr, hno⟩
                · exact .inl ⟨_, rest, .more hl hs hc hn hp, by rw [hr, List.append_assoc]⟩
                · refine .inr ⟨hr, fun bs rest hh => ?_⟩
                  obtain ⟨_, _, bs', h', hp⟩ := only hh
                  rw [hn] at h'; cases h'
                  exact hno _ _ hp

/-- A body fails with the part that it lacks. -/
theorem readBody_fails {conn : List Nat} {hs : Headers} {response : Bool} {p : Part} :
    readBody N conn hs response = .error p ↔ BodyFails N hs conn p := by
  unfold readBody
  by_cases hc : InChunks hs <;> unfold InChunks at hc
  · rw [ite_eq_left hc]
    rcases readChunks_reads [] (Nat.lt_succ_self conn.length) with ⟨bs, r, hp, hr⟩ | ⟨hr, hno⟩
    · rw [hr]
      rcases readHeaders_reads [] (Nat.lt_succ_self r.length) with ⟨t, r', hh, ht⟩ | ⟨ht, hno⟩
      · rw [ht]
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        cases h with
        | chunk _ h => exact absurd hp (h _ _)
        | trailer _ hp' h => exact absurd (hp.end_unique hp' ▸ hh) (h _ _)
        | length h => exact absurd hc h
        | short h => exact absurd hc h
      · rw [ht]
        refine ⟨fun h => (by cases h; exact .trailer hc hp hno), fun h => ?_⟩
        cases h with
        | chunk _ h => exact absurd hp (h _ _)
        | trailer => rfl
        | length h => exact absurd hc h
        | short h => exact absurd hc h
    · rw [hr]
      refine ⟨fun h => (by cases h; exact .chunk hc hno), fun h => ?_⟩
      cases h with
      | chunk => rfl
      | trailer _ hp => exact absurd hp (hno _ _)
      | length h => exact absurd hc h
      | short h => exact absurd hc h
  · rw [ite_eq_right hc]
    have only : BodyFails N hs conn p → ∃ t, headerOf hs lengthName = some t ∧
        ((p = .contentLength ∧ ∀ n : Nat, N.toI64 t ≠ some (n : Int)) ∨
          (p = .body ∧ ∃ n : Nat, N.toI64 t = some (n : Int) ∧ conn.length < n)) := by
      intro h
      cases h with
      | chunk h => exact absurd h hc
      | trailer h => exact absurd h hc
      | length _ h h' => exact ⟨_, h, .inl ⟨rfl, h'⟩⟩
      | short _ h h' h'' => exact ⟨_, h, .inr ⟨rfl, _, h', h''⟩⟩
    cases ht : headerOf hs lengthName with
    | none =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · dsimp only at h; split at h <;> cases h
      · obtain ⟨_, h', _⟩ := only h; rw [ht] at h'; cases h'
    | some t =>
      dsimp only
      cases hn : N.toI64 t with
      | none =>
        refine ⟨fun h => (by cases h; exact .length hc ht (by simp [hn])), fun h => ?_⟩
        obtain ⟨_, h', h⟩ := only h
        rw [ht] at h'; cases h'
        rcases h with ⟨rfl, _⟩ | ⟨_, _, h, _⟩
        · rfl
        · rw [hn] at h; cases h
      | some n =>
        dsimp only
        by_cases h0 : n < 0
        · rw [ite_eq_left h0]
          have hneg : ∀ m : Nat, N.toI64 t ≠ some (m : Int) := by
            intro m h; rw [hn] at h; cases h; omega
          refine ⟨fun h => (by cases h; exact .length hc ht hneg), fun h => ?_⟩
          obtain ⟨_, h', h⟩ := only h
          rw [ht] at h'; cases h'
          rcases h with ⟨rfl, _⟩ | ⟨_, m, h, _⟩
          · rfl
          · exact absurd h (hneg m)
        · rw [ite_eq_right h0]
          obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
          rw [Int.toNat_natCast, List.length_take]
          by_cases hm : min m conn.length ≠ m
          · rw [ite_eq_left hm]
            refine ⟨fun h => (by cases h; exact .short hc ht hn (by omega)), fun h => ?_⟩
            obtain ⟨_, h', h⟩ := only h
            rw [ht] at h'; cases h'
            rcases h with ⟨_, h⟩ | ⟨rfl, _⟩
            · exact absurd hn (h m)
            · rfl
          · rw [ite_eq_right hm]
            refine ⟨fun h => (by cases h), fun h => ?_⟩
            obtain ⟨_, h', h⟩ := only h
            rw [ht] at h'; cases h'
            rcases h with ⟨_, h⟩ | ⟨_, k, h, hk⟩
            · exact absurd hn (h m)
            · rw [hn] at h; cases h; omega

theorem bind_fails {α β : Type} {x : Except Part α} {f : α → Except Part β} {p : Part} :
    x >>= f = .error p ↔ x = .error p ∨ ∃ a, x = .ok a ∧ f a = .error p := by
  cases x with
  | error q => exact ⟨fun h => .inl (by cases h; rfl), fun h =>
      h.elim (fun h => by cases h; rfl) fun ⟨_, h, _⟩ => by cases h⟩
  | ok a => exact ⟨fun h => .inr ⟨a, rfl, h⟩, fun h => h.elim (fun h => by cases h)
      fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

theorem Heads.unique {conn : List Nat} {hs : Headers} {rest : List Nat} (h : Heads N conn hs rest)
    {hs' : Headers} {rest' : List Nat} (h' : Heads N conn hs' rest') : hs' = hs ∧ rest' = rest := by
  have read : ∀ {hs rest}, Heads N conn hs rest →
      readHeaders N (conn.length + 1) [] conn = .ok (hs, rest) := by
    clear h h'
    intro hs rest h
    suffices ∀ turns acc, conn.length < turns →
        readHeaders N turns acc conn = .ok (acc ++ hs, rest) by simpa using this _ [] (by omega)
    induction h with
    | done hl =>
      intro turns acc ht
      obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by omega⟩
      unfold readHeaders; rw [hl]; simp
    | more hl h1 h2 h3 _ ih =>
      intro turns acc ht
      obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by omega⟩
      have := readLine_shorter hl
      unfold readHeaders; rw [hl]; dsimp only
      rw [ite_eq_right (by simp), splitOnce_some.2 ⟨rfl, h1⟩]; dsimp only
      rw [ite_eq_right (by simp [h2, h3]), ih n _ (by omega)]; simp
  have := (read h').symm.trans (read h)
  cases this; exact ⟨rfl, rfl⟩

/-- What reads headers and then a body fails as the headers do, and then as the body does. -/
theorem rest_fails {α : Type} {conn : List Nat} {read : Headers → List Nat → Reading Text}
    {give : Headers → Text → List Nat → α × List Nat} {p : Part} :
    (readHeaders N (conn.length + 1) [] conn >>= fun h =>
      read h.1 h.2 >>= fun b => pure (give h.1 b.1 b.2)) = .error p ↔
    (p = .header ∧ ∀ hs r, ¬ Heads N conn hs r) ∨
      ∃ hs r, Heads N conn hs r ∧ read hs r = .error p := by
  rw [bind_fails]
  rcases readHeaders_reads [] (Nat.lt_succ_self conn.length) with ⟨hs, r, hh, hr⟩ | ⟨hr, hno⟩
  · rw [hr]
    constructor
    · rintro (h | ⟨a, h, h'⟩)
      · cases h
      · cases h
        rcases bind_fails.1 h' with h' | ⟨_, _, h'⟩
        · exact .inr ⟨_, _, hh, h'⟩
        · cases h'
    · rintro (⟨_, h⟩ | ⟨hs', r', h, h'⟩)
      · exact absurd hh (h _ _)
      · obtain ⟨rfl, rfl⟩ := hh.unique h
        exact .inr ⟨_, rfl, bind_fails.2 (.inl h')⟩
  · rw [hr]
    constructor
    · rintro (h | ⟨a, h, _⟩)
      · cases h; exact .inl ⟨rfl, hno⟩
      · cases h
    · rintro (⟨rfl, _⟩ | ⟨hs', r', h, _⟩)
      · exact .inl rfl
      · exact absurd h (hno _ _)

end Stilt.Library.Http
