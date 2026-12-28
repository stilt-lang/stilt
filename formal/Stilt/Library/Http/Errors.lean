import Stilt.Library.Http.Parts

/-!
# What a message that isn't HTTP names

`read_request` and `read_response` raise `Message` with the part of the message that isn't
HTTP/1.1 (std.http-messages). Each fails exactly when the message lacks a part that it needs, and
names the first such part.
-/

namespace Stilt.Library.Http

variable (N : Natives)

/-- The first part that a request lacks. -/
inductive RequestFails (conn : List Nat) : Part → Prop
  | line : (∀ m t r, ¬ RequestLine N conn m t r) → RequestFails conn .requestLine
  | header {m t r} : RequestLine N conn m t r → (∀ hs r', ¬ Heads N r hs r') →
      RequestFails conn .header
  | body {m t r hs r' p} : RequestLine N conn m t r → Heads N r hs r' → BodyFails N hs r' p →
      RequestFails conn p

/-- The first part that a response to `method` lacks. One that has no body lacks no part of it. -/
inductive ResponseFails (method : Text) (conn : List Nat) : Part → Prop
  | line : (∀ s r, ¬ StatusLine N conn s r) → ResponseFails method conn .statusLine
  | header {s r} : StatusLine N conn s r → (∀ hs r', ¬ Heads N r hs r') →
      ResponseFails method conn .header
  | body {s r hs r' p} : StatusLine N conn s r → bodiless method s.toNat = false →
      Heads N r hs r' → BodyFails N hs r' p → ResponseFails method conn p

variable {N}

theorem pieces_first {sep : Nat} {t a : Text} {rest : List Text}
    (h : pieces sep t = a :: rest) : sep ∉ a ∧ (rest = [] ∧ t = a ∨
      ∃ t', t = a ++ sep :: t' ∧ pieces sep t' = rest) := by
  cases hs : splitOnce sep t with
  | none =>
    have hn := splitOnce_none.1 hs
    rw [pieces_one hn] at h
    cases h; exact ⟨hn, .inl ⟨rfl, rfl⟩⟩
  | some q =>
    obtain ⟨rfl, hn⟩ := splitOnce_some.1 hs
    rw [pieces_append hn] at h
    cases h; exact ⟨hn, .inr ⟨_, rfl, rfl⟩⟩

theorem pieces_three {sep : Nat} {t a b c : Text} : pieces sep t = [a, b, c] ↔
    t = a ++ sep :: (b ++ sep :: c) ∧ sep ∉ a ∧ sep ∉ b ∧ sep ∉ c := by
  constructor
  · intro h
    obtain ⟨ha, ⟨h₁, _⟩ | ⟨_, rfl, h₁⟩⟩ := pieces_first h
    · cases h₁
    obtain ⟨hb, ⟨h₂, _⟩ | ⟨_, rfl, h₂⟩⟩ := pieces_first h₁
    · cases h₂
    obtain ⟨hc, ⟨_, rfl⟩ | ⟨t, rfl, h₃⟩⟩ := pieces_first h₂
    · exact ⟨rfl, ha, hb, hc⟩
    · cases ht : splitOnce sep t with
      | none => rw [pieces_one (splitOnce_none.1 ht)] at h₃; cases h₃
      | some q =>
        obtain ⟨rfl, hn⟩ := splitOnce_some.1 ht
        rw [pieces_append hn] at h₃; cases h₃
  · rintro ⟨rfl, ha, hb, hc⟩
    rw [pieces_append ha, pieces_append hb, pieces_one hc]

theorem RequestLine.unique {conn : List Nat} {m t m' t' : Text} {r r' : List Nat}
    (h : RequestLine N conn m t r) (h' : RequestLine N conn m' t' r') : r' = r := by
  obtain ⟨_, h, _⟩ := h
  obtain ⟨_, h', _⟩ := h'
  rw [h] at h'
  exact (Prod.mk.inj (Option.some.inj h')).2.symm

/-- `read_request` fails with the first part that the request lacks (std.http-messages), which is
what `Message` holds (std.http).

Missing from std.http: `Io`, which holds a failure of the connection, and the capability `net` of the
functions that reach one. -/
theorem readRequest_fails {conn : List Nat} {p : Part} :
    readRequest N conn = .error p ↔ RequestFails N conn p := by
  have bad : (∀ m t r, ¬ RequestLine N conn m t r) →
      ((Except.error Part.requestLine : Reading Request) = .error p ↔ RequestFails N conn p) := by
    intro hno
    refine ⟨fun h => (by cases h; exact .line hno), fun h => ?_⟩
    cases h with
    | line => rfl
    | header h => exact absurd h (hno _ _ _)
    | body h => exact absurd h (hno _ _ _)
  unfold readRequest
  cases hl : readLine N conn with
  | none => exact bad fun m t r ⟨v, h, _⟩ => by rw [hl] at h; cases h
  | some q =>
    obtain ⟨l, conn'⟩ := q
    dsimp only
    split
    · rename_i m t v hp
      obtain ⟨rfl, h1, h2, h3⟩ := pieces_three.1 hp
      by_cases hv : version.isPrefixOf v = true
      · rw [ite_eq_left hv]
        have hq : RequestLine N conn m t conn' := ⟨v, hl, h1, h2, h3, hv⟩
        refine (rest_fails (give := fun hs b r => ((⟨m, t, hs, b⟩ : Request), r))
          (read := fun hs r => readBody N r hs false)).trans ?_
        constructor
        · rintro (⟨rfl, h⟩ | ⟨hs, r, h, h'⟩)
          · exact .header hq h
          · exact .body hq h (readBody_fails.1 h')
        · intro h
          cases h with
          | line h => exact absurd hq (h _ _ _)
          | header h h' => exact .inl ⟨rfl, hq.unique h ▸ h'⟩
          | body h h' h'' => exact .inr ⟨_, _, hq.unique h ▸ h', readBody_fails.2 h''⟩
      · rw [ite_eq_right hv]
        refine bad fun m' t' r ⟨v', h, h1', h2', h3', hv'⟩ => hv ?_
        rw [hl] at h
        have h := (Prod.mk.inj (Option.some.inj h)).1
        have h := (pieces_three.2 ⟨h, h1', h2', h3'⟩).symm.trans (pieces_three.2 ⟨rfl, h1, h2, h3⟩)
        cases h; exact hv'
    · rename_i hp
      refine bad fun m t r ⟨v, h, h1, h2, h3, _⟩ => ?_
      rw [hl] at h
      exact hp _ _ _ (pieces_three.2 ⟨(Prod.mk.inj (Option.some.inj h)).1, h1, h2, h3⟩)

/-- The code that a status line holds before a space, or to its end. -/
theorem code_of {rest code : Text} (hd : ∀ b ∈ code, 48 ≤ b ∧ b ≤ 57) :
    ((splitOnce 32 rest).map Prod.fst).getD rest = code ↔
      ∃ reason, rest = code ++ reason ∧ (reason = [] ∨ ∃ r, reason = 32 :: r) := by
  have hn : 32 ∉ code := fun h => by have := hd 32 h; omega
  constructor
  · intro h
    cases hs : splitOnce 32 rest with
    | none => rw [hs] at h; exact ⟨[], by simpa using h, .inl rfl⟩
    | some q =>
      rw [hs] at h
      obtain ⟨h1, -⟩ := splitOnce_some.1 hs
      exact ⟨32 :: q.2, by rw [← h]; exact h1, .inr ⟨_, rfl⟩⟩
  · rintro ⟨_, rfl, rfl | ⟨r, rfl⟩⟩
    · rw [splitOnce_none.2 (by simpa using hn)]; simp
    · rw [splitOnce_some.2 ⟨rfl, hn⟩]; rfl

theorem StatusLine.unique {conn : List Nat} {s s' : Int} {r r' : List Nat}
    (h : StatusLine N conn s r) (h' : StatusLine N conn s' r') : s' = s ∧ r' = r := by
  obtain ⟨v, code, reason, h, hv, _, _, hd, hr, hs⟩ := h
  obtain ⟨v', code', reason', h', hv', _, _, hd', hr', hs'⟩ := h'
  rw [h] at h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h')
  have h3 := (splitOnce_some.2 ⟨rfl, hv⟩).symm.trans (splitOnce_some.2 ⟨h1, hv'⟩)
  have h4 := (Prod.mk.inj (Option.some.inj h3)).2
  have h5 := ((code_of hd).2 ⟨_, rfl, hr⟩).symm.trans ((code_of hd').2 ⟨_, h4, hr'⟩)
  subst h5
  exact ⟨Option.some.inj (hs'.symm.trans hs), h2.symm⟩

/-- `read_response` fails with the first part that the response lacks (std.http-messages). -/
theorem readResponse_fails {conn : List Nat} {method : Text} {p : Part} :
    readResponse N conn method = .error p ↔ ResponseFails N method conn p := by
  have bad : (∀ s r, ¬ StatusLine N conn s r) →
      ((Except.error Part.statusLine : Reading Response) = .error p ↔
        ResponseFails N method conn p) := by
    intro hno
    refine ⟨fun h => (by cases h; exact .line hno), fun h => ?_⟩
    cases h with
    | line => rfl
    | header h => exact absurd h (hno _ _)
    | body h => exact absurd h (hno _ _)
  unfold readResponse
  cases hl : readLine N conn with
  | none => exact bad fun s r ⟨_, _, _, h, _⟩ => by rw [hl] at h; cases h
  | some q =>
    obtain ⟨l, conn'⟩ := q
    dsimp only
    -- What a status line says of this line.
    have shape : ∀ {s r}, StatusLine N conn s r → ∃ v rest, splitOnce 32 l = some (v, rest) ∧
        version.isPrefixOf v = true ∧
        (((splitOnce 32 rest).map Prod.fst).getD rest).length = 3 ∧
        (((splitOnce 32 rest).map Prod.fst).getD rest).all (fun b => 48 ≤ b && b ≤ 57) = true ∧
        N.toI64 (((splitOnce 32 rest).map Prod.fst).getD rest) = some s := by
      rintro s r ⟨v, code, reason, h, hv, hp, h3, hd, hr, hs⟩
      rw [hl] at h
      refine ⟨v, _, splitOnce_some.2 ⟨(Prod.mk.inj (Option.some.inj h)).1, hv⟩, hp, ?_⟩
      rw [(code_of hd).2 ⟨_, rfl, hr⟩]
      exact ⟨h3, by simpa using hd, hs⟩
    cases hs : splitOnce 32 l with
    | none => exact bad fun s r h => by obtain ⟨_, _, h, _⟩ := shape h; rw [hs] at h; cases h
    | some q =>
      obtain ⟨v, rest⟩ := q
      have shape : ∀ {s r}, StatusLine N conn s r → version.isPrefixOf v = true ∧
          (((splitOnce 32 rest).map Prod.fst).getD rest).length = 3 ∧
          (((splitOnce 32 rest).map Prod.fst).getD rest).all (fun b => 48 ≤ b && b ≤ 57) = true ∧
          N.toI64 (((splitOnce 32 rest).map Prod.fst).getD rest) = some s := by
        intro s r h
        obtain ⟨_, _, h, h'⟩ := shape h
        rw [hs] at h; cases h; exact h'
      dsimp only
      generalize hcode : ((splitOnce 32 rest).map Prod.fst).getD rest = code at shape ⊢
      by_cases hc : version.isPrefixOf v = true ∧ code.length = 3 ∧
          code.all (fun b => 48 ≤ b && b ≤ 57) = true
      · rw [ite_eq_left hc]
        cases hn : N.toI64 code with
        | none => exact bad fun s r h => by have := (shape h).2.2.2; rw [hn] at this; cases this
        | some status =>
          have hd : ∀ b ∈ code, 48 ≤ b ∧ b ≤ 57 := by simpa using hc.2.2
          obtain ⟨hv, hv'⟩ := splitOnce_some.1 hs
          have hq : StatusLine N conn status conn' := by
            obtain ⟨reason, hr, hr'⟩ := (code_of hd).1 hcode
            exact ⟨v, code, reason, by rw [hl, hv, hr], hv', hc.1, hc.2.1, hd, hr', hn⟩
          dsimp only
          -- The headers fail as in a request, and then the body, if there is one.
          have split : ∀ {read : Headers → List Nat → Reading Text},
              (∀ hs r, read hs r = .error p ↔
                bodiless method status.toNat = false ∧ BodyFails N hs r p) →
              ((readHeaders N (conn'.length + 1) [] conn' >>= fun h => read h.1 h.2 >>= fun b =>
                pure ((⟨status.toNat, h.1, b.1⟩ : Response), b.2)) = .error p ↔
                ResponseFails N method conn p) := by
            intro read hread
            refine (rest_fails (give := fun hs b r => ((⟨status.toNat, hs, b⟩ : Response), r))
              (read := read)).trans ?_
            constructor
            · rintro (⟨rfl, h⟩ | ⟨hs, r, h, h'⟩)
              · exact .header hq h
              · exact .body hq ((hread hs r).1 h').1 h ((hread hs r).1 h').2
            · intro h
              cases h with
              | line h => exact absurd hq (h _ _)
              | header h h' => exact .inl ⟨rfl, (hq.unique h).2 ▸ h'⟩
              | body h hb h' h'' =>
                obtain ⟨rfl, rfl⟩ := hq.unique h
                exact .inr ⟨_, _, h', (hread _ _).2 ⟨hb, h''⟩⟩
          by_cases hb : bodiless method status.toNat = true
          · simp only [hb, ite_true]
            exact split (read := fun _ r => pure ([], r)) fun hs r =>
              ⟨fun h => (by cases h), fun h => absurd hb (by simp [h.1])⟩
          · have hb : bodiless method status.toNat = false := by simpa using hb
            simp only [hb, Bool.false_eq_true, ite_false]
            exact split (read := fun hs r => readBody N r hs true) fun hs r =>
              readBody_fails.trans ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
      · rw [ite_eq_right hc]
        exact bad fun s r h => hc ⟨(shape h).1, (shape h).2.1, (shape h).2.2.1⟩

end Stilt.Library.Http
