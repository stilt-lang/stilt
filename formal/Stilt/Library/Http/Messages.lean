import Stilt.Library.Http.Source

/-!
# Reading what was written

`read_request` reads the request that `write_request` writes, and `read_response` the response
that `write_response` writes, each with the `Content-Length` that the writer added
(std.http-messages). What follows the message on the connection stays there. The hypotheses are
those of a message that HTTP can write: a header's name holds no colon, and nothing but the
body holds a line feed.
-/

namespace Stilt.Library.Http

variable {N : Natives}

theorem readLine_line {l : Text} (h : 10 ∉ l) (r : List Nat) :
    readLine N (line l ++ r) = some (N.repair l, r) := by
  have hp : ∀ x ∈ l ++ [13], (x != 10) = true := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simpa using fun he : x = 10 => h (he ▸ hx)
    · cases List.mem_singleton.1 hx; rfl
  have he : line l ++ r = (l ++ [13]) ++ 10 :: r := by simp [line]
  unfold readLine
  rw [he, ite_eq_right (by simp), List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]
  simp

/-- A header that reads back: its name isn't empty and holds no colon, and neither its name nor
its value has whitespace at its ends or a line feed. -/
structure Writable (N : Natives) (h : Text × Text) : Prop where
  name : h.1 ≠ [] ∧ trim h.1 = h.1 ∧ 58 ∉ h.1
  value : trim h.2 = h.2
  line : 10 ∉ headerText h
  valid : N.valid (headerText h)

theorem trim_space (v : Text) : trim (32 :: v) = trim v := rfl

theorem readHeaders_written {hs : Headers} (h : ∀ x ∈ hs, Writable N x) (r : List Nat)
    {turns : Nat} (ht : hs.length < turns) (acc : Headers) :
    readHeaders N turns acc ((hs.flatMap fun h => line (headerText h)) ++ (line [] ++ r)) =
      .ok (acc ++ hs, r) := by
  induction hs generalizing turns acc with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by simp at ht; omega⟩
    rw [List.flatMap_nil, List.nil_append]
    unfold readHeaders
    rw [readLine_line (by simp), N.repair_valid _ (N.valid_ascii _ fun _ h => by cases h)]
    simp
  | cons x hs ih =>
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by simp at ht; omega⟩
    have hx := h x (by simp)
    have hs' := (splitOnce_some (b := 32 :: x.2)).2 ⟨rfl, hx.name.2.2⟩
    rw [List.flatMap_cons, List.append_assoc]
    unfold readHeaders
    rw [readLine_line hx.line, N.repair_valid _ hx.valid]
    dsimp only
    rw [ite_eq_right (by unfold headerText; simp)]
    rw [show headerText x = x.1 ++ 58 :: 32 :: x.2 from rfl, hs']
    dsimp only
    rw [ite_eq_right (by simp [hx.name.1, hx.name.2.1]), trim_space, hx.value,
      ih (fun y hy => h y (by simp [hy])) (by simp at ht; omega)]
    simp

theorem length_headers (hs : Headers) (r : List Nat) :
    hs.length < ((hs.flatMap fun h => line (headerText h)) ++ (line [] ++ r)).length + 1 := by
  have : hs.length ≤ (hs.flatMap fun h => line (headerText h)).length := by
    induction hs with
    | nil => simp
    | cons h hs ih => rw [List.flatMap_cons, List.length_append]; simp [line] at ih ⊢; omega
  rw [List.length_append]; omega

theorem headerOf_append (a b : Headers) (name : Text) :
    headerOf (a ++ b) name = (headerOf a name).or (headerOf b name) := by
  induction a with
  | nil => simp [headerOf]
  | cons x a ih =>
    rw [List.cons_append, headerOf, headerOf]
    split
    · rfl
    · exact ih

theorem digitText_range {n x : Nat} (h : x ∈ digitText n) : 48 ≤ x ∧ x ≤ 57 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  have := Text.isDigit_digits hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at this
  exact this

theorem trim_of {t : Text} (h : ∀ x ∈ t, whitespace x = false) : trim t = t := by
  have key : ∀ t : Text, (∀ x ∈ t, whitespace x = false) → t.dropWhile whitespace = t := by
    intro t h
    cases t with
    | nil => rfl
    | cons b t => rw [List.dropWhile_cons, ite_eq_right (by simp [h b (by simp)])]
  unfold trim
  rw [key t h, key _ (fun x hx => h x (List.mem_reverse.1 hx)), List.reverse_reverse]

theorem length_writable (n : Nat) : Writable N (lengthName, digitText n) := by
  have hd : ∀ x ∈ headerText (lengthName, digitText n), x < 128 ∧ x ≠ 10 := by
    intro x hx
    unfold headerText at hx
    have h0 : ∀ y ∈ lengthName, y < 128 ∧ y ≠ 10 := by decide
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · exact h0 x hx
    · decide
    · decide
    · have := digitText_range hx; omega
  have hn : lengthName ≠ [] ∧ trim lengthName = lengthName ∧ 58 ∉ lengthName := by decide
  refine ⟨hn, trim_of fun x hx => ?_, fun h => (hd 10 h).2 rfl,
    N.valid_ascii _ fun x hx => (hd x hx).1⟩
  have := digitText_range hx
  simp [whitespace]; omega

/-! ## Bodies -/

/-- What a message's own headers may say of its body: that it isn't in chunks, and its length
in bytes. -/
structure Framed (N : Natives) (hs : Headers) (body : Text) : Prop where
  whole : sameText ((headerOf hs (ascii "Transfer-Encoding")).getD []) (ascii "chunked") = false
  length : ∀ t ∈ headerOf hs lengthName, N.toI64 t = some (body.length : Int)
  valid : N.valid body
  size : body.length < 2 ^ 63

theorem readBody_written {hs : Headers} {body : Text} {length response : Bool}
    (h : Framed N hs body) (hl : length = false → body = [] ∧ response = false) (r : List Nat) :
    readBody N (body ++ r) (written hs body length) response = .ok (body, r) := by
  have hc : sameText ((headerOf (written hs body length) (ascii "Transfer-Encoding")).getD [])
      (ascii "chunked") = false := by
    unfold written
    split
    · rw [headerOf_append]
      have : headerOf [(lengthName, digitText body.length)] (ascii "Transfer-Encoding") = none := by
        unfold headerOf headerOf; rw [ite_eq_right (by decide)]
      rw [this, Option.or_none]; exact h.whole
    · exact h.whole
  have hsize : ∀ t, headerOf (written hs body length) lengthName = some t →
      N.toI64 t = some (body.length : Int) := by
    intro t ht
    unfold written at ht
    split at ht
    · rename_i hn
      rw [headerOf_append, hn.2, Option.none_or] at ht
      unfold headerOf at ht
      rw [ite_eq_left (by decide)] at ht
      cases ht; exact N.toI64_digits _ h.size
    · exact h.length t ht
  have hnone : headerOf (written hs body length) lengthName = none → length = false := by
    intro hn
    cases length with
    | false => rfl
    | true =>
      unfold written at hn
      by_cases hh : headerOf hs lengthName = none
      · rw [ite_eq_left ⟨rfl, hh⟩, headerOf_append, hh, Option.none_or] at hn
        unfold headerOf at hn
        rw [ite_eq_left (by decide)] at hn; cases hn
      · rw [ite_eq_right fun h => hh h.2] at hn; exact absurd hn hh
  unfold readBody
  rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]
  cases hv : headerOf (written hs body length) lengthName with
  | none =>
    obtain ⟨rfl, rfl⟩ := hl (hnone hv)
    rfl
  | some t =>
    dsimp only
    rw [hsize t hv]
    dsimp only
    rw [ite_eq_right (by omega), Int.toNat_natCast, List.take_left', List.drop_left',
      ite_eq_right (by simp), N.repair_valid _ h.valid] <;> rfl

theorem written_writable {hs : Headers} (h : ∀ x ∈ hs, Writable N x) (body : Text) (length : Bool) :
    ∀ x ∈ written hs body length, Writable N x := by
  unfold written
  split
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · cases List.mem_singleton.1 hx; exact length_writable _
  · exact h

/-! ## Requests -/

theorem startsVersion (n : Nat) : version.isPrefixOf (version ++ [n]) = true := by
  simp

/-- `read_request` reads what `write_request` wrote (std.http-messages).

Missing from std.http-messages: that each writer raises `Io` when the connection can't be
written. -/
theorem readRequest_written {r : Request} (hm : 32 ∉ r.method ∧ 10 ∉ r.method)
    (ht : 32 ∉ r.target ∧ 10 ∉ r.target) (hv : N.valid (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")))
    (hh : ∀ x ∈ r.headers, Writable N x) (hb : Framed N r.headers r.body) (rest : List Nat) :
    readRequest N (writeRequest r ++ rest) =
      .ok ({ r with headers := written r.headers r.body (needsLength r) }, rest) := by
  have h10 : 10 ∉ r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1") := by
    have : 10 ∉ ascii "HTTP/1.1" := by decide
    simp [hm.2, ht.2, this]
  have hp : pieces 32 (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")) =
      [r.method, r.target, ascii "HTTP/1.1"] := by
    rw [pieces_append hm.1, pieces_append ht.1, pieces_one (by decide)]
  have hw := written_writable hh r.body (needsLength r)
  unfold readRequest writeRequest
  rw [writeMessage_eq, List.append_assoc, readLine_line h10, N.repair_valid _ hv]
  dsimp only
  rw [hp]
  dsimp only
  rw [ite_eq_left (by decide)]
  simp only [List.append_assoc]
  rw [readHeaders_written hw _ (length_headers _ _)]
  show (readBody N (r.body ++ rest) (written r.headers r.body (needsLength r)) false >>= _) = _
  rw [readBody_written hb (fun h => ⟨?_, rfl⟩)]
  · rfl
  · unfold needsLength at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
    exact h.1

/-! ## Responses -/

theorem length_status : ∀ s : Fin 1000, 100 ≤ s.1 → (Text.digits s.1).length = 3 := by
  decide +kernel

theorem reason_ascii (s : Nat) : ∀ x ∈ reason s, x < 128 ∧ x ≠ 10 := by
  unfold reason
  split <;> decide

/-- `read_response` reads what `write_response` wrote, for a status of three digits
(std.http-messages). A response to `HEAD`, and one with a status of 1xx, 204 or 304, has no
body, and what it wrote as one would stay on the connection. -/
theorem readResponse_written {r : Response} {method : Text} (hs : 100 ≤ r.status ∧ r.status < 1000)
    (hh : ∀ x ∈ r.headers, Writable N x) (hb : Framed N r.headers r.body)
    (hn : bodiless method r.status = true → r.body = []) (rest : List Nat) :
    readResponse N (writeResponse r ++ rest) method =
      .ok ({ r with headers := written r.headers r.body true }, rest) := by
  have hd := fun x (hx : x ∈ digitText r.status) => digitText_range hx
  have hr := reason_ascii r.status
  have h0 : ∀ x ∈ ascii "HTTP/1.1 ", x < 128 ∧ x ≠ 10 := by decide
  have hall : ∀ x ∈ ascii "HTTP/1.1 " ++ (digitText r.status ++ 32 :: reason r.status),
      x < 128 ∧ x ≠ 10 := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | hx | rfl | hx
    · exact h0 x hx
    · have := hd x hx; omega
    · decide
    · exact hr x hx
  have h1 : splitOnce 32 (ascii "HTTP/1.1 " ++ (digitText r.status ++ 32 :: reason r.status)) =
      some (ascii "HTTP/1.1", digitText r.status ++ 32 :: reason r.status) :=
    splitOnce_some.2 ⟨rfl, by decide⟩
  have h2 : splitOnce 32 (digitText r.status ++ 32 :: reason r.status) =
      some (digitText r.status, reason r.status) :=
    splitOnce_some.2 ⟨rfl, fun h => by have := hd 32 h; omega⟩
  have h3 : (digitText r.status).length = 3 := by
    unfold digitText; rw [List.length_map]; exact length_status ⟨r.status, hs.2⟩ hs.1
  have h4 : (digitText r.status).all (fun b => 48 ≤ b && b ≤ 57) = true := by
    rw [List.all_eq_true]; intro x hx; have := hd x hx; simp [this]
  have hw := written_writable hh r.body true
  unfold readResponse writeResponse
  rw [writeMessage_eq, List.append_assoc, readLine_line fun h => (hall 10 h).2 rfl,
    N.repair_valid _ (N.valid_ascii _ fun x hx => (hall x hx).1)]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only [Option.map_some, Option.getD_some]
  rw [ite_eq_left ⟨by decide, h3, h4⟩, N.toI64_digits _ (by omega)]
  dsimp only
  simp only [List.append_assoc]
  rw [readHeaders_written hw _ (length_headers _ _)]
  simp only [bind, Except.bind, List.nil_append, Int.toNat_natCast]
  split
  · rename_i hc
    have := hn hc
    obtain ⟨status, headers, body⟩ := r
    dsimp only at this ⊢
    subst this; rfl
  · rw [readBody_written hb (fun h => by cases h)]; rfl

end Stilt.Library.Http
