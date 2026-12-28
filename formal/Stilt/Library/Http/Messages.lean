import Stilt.Library.Http.Source

/-!
# Reading what was written

`read_request` reads the request that `write_request` writes, and `read_response` the response
that `write_response` writes, each with the `Content-Length` that the writer added
(std.http-messages). What follows the message on the connection stays there. The writers raise for
a message whose request line or headers wouldn't be read back, so this holds of each message that
they write whose own headers say nothing false of its body.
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

/-! ## What the writers refuse -/

/-- What `write_request` refuses in a method or a target (std.http-messages): that it is empty, or
holds a space, `\r`, `\n` or `\0`. -/
def LineRefused (t : Text) : Prop := t = [] ∨ 32 ∈ t ∨ 13 ∈ t ∨ 10 ∈ t ∨ 0 ∈ t

/-- What the writers refuse in a header (std.http-messages): a name that is empty, holds a `:`,
`\r`, `\n` or `\0`, or has ASCII whitespace at an end, and a value that holds `\r`, `\n` or `\0`. -/
def HeaderRefused (h : Text × Text) : Prop :=
  h.1 = [] ∨ 58 ∈ h.1 ∨ 13 ∈ h.1 ∨ 10 ∈ h.1 ∨ 0 ∈ h.1 ∨ trim h.1 ≠ h.1 ∨
    13 ∈ h.2 ∨ 10 ∈ h.2 ∨ 0 ∈ h.2

theorem endsLine_iff {t : Text} : endsLine t = true ↔ 13 ∈ t ∨ 10 ∈ t ∨ 0 ∈ t := by
  simp [endsLine]

theorem lineFits_iff {t : Text} : lineFits t = true ↔ ¬ LineRefused t := by
  unfold LineRefused lineFits
  rw [← endsLine_iff]
  cases endsLine t <;> simp

theorem headerFits_iff {h : Text × Text} : headerFits h = true ↔ ¬ HeaderRefused h := by
  have h1 : headerFits h = true ↔ ((h.1 ≠ [] ∧ trim h.1 = h.1) ∧ 58 ∉ h.1) ∧
      ¬ (13 ∈ h.1 ∨ 10 ∈ h.1 ∨ 0 ∈ h.1) ∧ ¬ (13 ∈ h.2 ∨ 10 ∈ h.2 ∨ 0 ∈ h.2) := by
    rw [← endsLine_iff, ← endsLine_iff]; simp [headerFits, isName, and_assoc]
  rw [h1]
  simp only [HeaderRefused, not_or, Decidable.not_not]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨d, e, f⟩, g⟩ => ⟨a, c, d, e, f, b, g⟩,
    fun ⟨a, c, d, e, f, b, g⟩ => ⟨⟨⟨a, b⟩, c⟩, ⟨d, e, f⟩, g⟩⟩

theorem writeMessage_refuses {start : Text} {headers : Headers} {body : Text} {length : Bool}
    {p : Part} : writeMessage start headers body length = .error p ↔
      p = .header ∧ ∃ h ∈ headers, HeaderRefused h := by
  have hr : ¬ headers.all headerFits = true ↔ ∃ h ∈ headers, HeaderRefused h := by
    simp only [List.all_eq_true, headerFits_iff]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Classical.not_forall.1 h
      obtain ⟨hm, hx⟩ := Classical.not_imp.1 hx
      exact ⟨x, hm, Classical.not_not.1 hx⟩
    · rintro ⟨x, hm, hx⟩ h; exact h x hm hx
  rw [writeMessage_eq, ← hr]
  split
  · rename_i h; exact ⟨fun h' => (by cases h'), fun h' => absurd h h'.2⟩
  · rename_i h; exact ⟨fun h' => ⟨by cases h'; rfl, h⟩, fun h' => by rw [h'.1]⟩

/-- `write_request` raises `Message("request line")` for a method or a target that it refuses, and
otherwise `Message("header")` for a header that it refuses, and it raises `Message` for nothing else
(std.http-messages). A request that it raises for has no bytes here: nothing is written. -/
theorem writeRequest_refuses {r : Request} {p : Part} : writeRequest r = .error p ↔
    (p = .requestLine ∧ (LineRefused r.method ∨ LineRefused r.target)) ∨
    (p = .header ∧ ¬ (LineRefused r.method ∨ LineRefused r.target) ∧
      ∃ h ∈ r.headers, HeaderRefused h) := by
  have hl : (lineFits r.method && lineFits r.target) = true ↔
      ¬ (LineRefused r.method ∨ LineRefused r.target) := by
    rw [Bool.and_eq_true, lineFits_iff, lineFits_iff, not_or]
  rw [writeRequest_eq]
  split
  · rename_i h
    rw [writeMessage_refuses]
    exact ⟨fun h' => .inr ⟨h'.1, hl.1 h, h'.2⟩,
      fun h' => h'.elim (fun h' => absurd h'.2 (hl.1 h)) fun h' => ⟨h'.1, h'.2.2⟩⟩
  · rename_i h
    have h := Classical.not_not.1 fun h' => h (hl.2 h')
    exact ⟨fun h' => .inl ⟨by cases h'; rfl, h⟩,
      fun h' => h'.elim (fun h' => by rw [h'.1]) fun h' => absurd h h'.2.1⟩

/-- `write_response` raises `Message("header")` for a header that it refuses, and `Message` for
nothing else (std.http-messages). -/
theorem writeResponse_refuses {r : Response} {p : Part} : writeResponse r = .error p ↔
    p = .header ∧ ∃ h ∈ r.headers, HeaderRefused h := writeMessage_refuses

/-! ## Headers -/

/-- A header that the writers accept, of two texts. -/
structure Writable (N : Natives) (h : Text × Text) : Prop where
  fits : headerFits h = true
  name : N.valid h.1
  value : N.valid h.2

theorem Writable.line {h : Text × Text} (hw : Writable N h) : 10 ∉ headerText h := by
  have := headerFits_iff.1 hw.fits
  simp only [HeaderRefused, not_or] at this
  simp [headerText, this]

theorem Writable.valid {h : Text × Text} (hw : Writable N h) : N.valid (headerText h) :=
  N.valid_append _ _ hw.name (N.valid_append [58, 32] _ (N.valid_ascii _ (by decide)) hw.value)

/-- A header as it is read back: its value without the ASCII whitespace at its ends. -/
def trimmed (h : Text × Text) : Text × Text := (h.1, trim h.2)

theorem trim_space (v : Text) : trim (32 :: v) = trim v := rfl

theorem readHeaders_written {hs : Headers} (h : ∀ x ∈ hs, Writable N x) (r : List Nat)
    {turns : Nat} (ht : hs.length < turns) (acc : Headers) :
    readHeaders N turns acc ((hs.flatMap fun h => line (headerText h)) ++ (line [] ++ r)) =
      .ok (acc ++ hs.map trimmed, r) := by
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
    have hf := headerFits_iff.1 hx.fits
    simp only [HeaderRefused, not_or, Decidable.not_not] at hf
    have hs' := (splitOnce_some (b := 32 :: x.2)).2 ⟨rfl, hf.2.1⟩
    rw [List.flatMap_cons, List.append_assoc]
    unfold readHeaders
    rw [readLine_line hx.line, N.repair_valid _ hx.valid]
    dsimp only
    rw [ite_eq_right (by unfold headerText; simp)]
    rw [show headerText x = x.1 ++ 58 :: 32 :: x.2 from rfl, hs']
    dsimp only
    rw [ite_eq_right (by simp [hf.1, hf.2.2.2.2.2.1]), trim_space,
      ih (fun y hy => h y (by simp [hy])) (by simp at ht; omega)]
    simp [trimmed]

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

theorem headerOf_trimmed (hs : Headers) (name : Text) :
    headerOf (hs.map trimmed) name = (headerOf hs name).map trim := by
  induction hs with
  | nil => rfl
  | cons x hs ih =>
    rw [List.map_cons, headerOf, headerOf]
    show (if sameText x.1 name then _ else _) = _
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

theorem trim_digits (n : Nat) : trim (digitText n) = digitText n :=
  trim_of fun x hx => by have := digitText_range hx; simp [whitespace]; omega

theorem length_writable (n : Nat) : Writable N (lengthName, digitText n) := by
  have ha : ∀ x ∈ lengthName, x < 128 := by decide
  refine ⟨headerFits_iff.2 ?_, N.valid_ascii _ ha,
    N.valid_ascii _ fun x hx => by have := digitText_range hx; omega⟩
  have hn : lengthName ≠ [] ∧ 58 ∉ lengthName ∧ 13 ∉ lengthName ∧ 10 ∉ lengthName ∧
      0 ∉ lengthName ∧ trim lengthName = lengthName := by decide
  have hd : ∀ b, b < 48 → b ∉ digitText n := fun b hb h => by have := digitText_range h; omega
  simp [HeaderRefused, hn, hd]

/-! ## Bodies -/

/-- What a message's own headers may say of its body: that it isn't in chunks, and its length
in bytes. -/
structure Framed (N : Natives) (hs : Headers) (body : Text) : Prop where
  whole : sameText (((headerOf hs (ascii "Transfer-Encoding")).map trim).getD [])
    (ascii "chunked") = false
  length : ∀ t ∈ headerOf hs lengthName, N.toI64 (trim t) = some (body.length : Int)
  valid : N.valid body
  size : body.length < 2 ^ 63

theorem readBody_written {hs : Headers} {body : Text} {length response : Bool}
    (h : Framed N hs body) (hl : length = false → body = [] ∧ response = false) (r : List Nat) :
    readBody N (body ++ r) ((written hs body length).map trimmed) response = .ok (body, r) := by
  have hc : sameText (((headerOf (written hs body length)
      (ascii "Transfer-Encoding")).map trim).getD []) (ascii "chunked") = false := by
    unfold written
    split
    · rw [headerOf_append]
      have : headerOf [(lengthName, digitText body.length)] (ascii "Transfer-Encoding") = none := by
        unfold headerOf headerOf; rw [ite_eq_right (by decide)]
      rw [this, Option.or_none]; exact h.whole
    · exact h.whole
  have hsize : ∀ t, headerOf (written hs body length) lengthName = some t →
      N.toI64 (trim t) = some (body.length : Int) := by
    intro t ht
    unfold written at ht
    split at ht
    · rename_i hn
      rw [headerOf_append, hn.2, Option.none_or] at ht
      unfold headerOf at ht
      rw [ite_eq_left (by decide)] at ht
      cases ht; rw [trim_digits]; exact N.toI64_digits _ h.size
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
  rw [headerOf_trimmed, headerOf_trimmed, ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]
  cases hv : headerOf (written hs body length) lengthName with
  | none =>
    obtain ⟨rfl, rfl⟩ := hl (hnone hv)
    rfl
  | some t =>
    dsimp only [Option.map_some]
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

/-- The texts of a request are UTF-8, as those of every `str` are. -/
structure Request.Utf8 (N : Natives) (r : Request) : Prop where
  method : N.valid r.method
  target : N.valid r.target
  headers : ∀ h ∈ r.headers, N.valid h.1 ∧ N.valid h.2

theorem written_of_ok {start : Text} {hs : Headers} {body : Text} {length : Bool} {text : Text}
    (h : writeMessage start hs body length = .ok text)
    (hu : ∀ h ∈ hs, N.valid h.1 ∧ N.valid h.2) :
    (∀ x ∈ written hs body length, Writable N x) ∧
    text = line start ++ (((written hs body length).flatMap fun h => line (headerText h)) ++
      (line [] ++ body)) := by
  rw [writeMessage_eq] at h
  split at h
  · rename_i hf
    refine ⟨written_writable (fun x hx => ?_) body length, (Except.ok.inj h).symm⟩
    exact ⟨List.all_eq_true.1 hf x hx, (hu x hx).1, (hu x hx).2⟩
  · cases h

/-- The headers of a request that was written, as they are read back. -/
def Request.readBack (r : Request) : Headers :=
  (written r.headers r.body (needsLength r)).map trimmed

/-- `read_request` finds the method, the target and each header of every request that
`write_request` writes, but for the ASCII whitespace at the ends of a value, and then reads a body
as these headers say (std.http-messages). -/
theorem readRequest_head {r : Request} (hu : r.Utf8 N) {text : Text} (h : writeRequest r = .ok text)
    (rest : List Nat) : readRequest N (text ++ rest) =
      (readBody N (r.body ++ rest) r.readBack false).map
        fun b => ({ r with headers := r.readBack, body := b.1 }, b.2) := by
  rw [writeRequest_eq] at h
  split at h
  case isFalse => cases h
  rename_i hf
  obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.1 hf
  have hm := lineFits_iff.1 hm
  have ht := lineFits_iff.1 ht
  simp only [LineRefused, not_or] at hm ht
  obtain ⟨hw, rfl⟩ := written_of_ok h hu.headers
  have hv : N.valid (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")) :=
    N.valid_append _ _ hu.method (N.valid_append [32] _ (N.valid_ascii _ (by decide))
      (N.valid_append _ _ hu.target (N.valid_ascii _ (by decide))))
  have h10 : 10 ∉ r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1") := by
    have : 10 ∉ ascii "HTTP/1.1" := by decide
    simp [hm, ht, this]
  have hp : pieces 32 (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")) =
      [r.method, r.target, ascii "HTTP/1.1"] := by
    rw [pieces_append hm.2.1, pieces_append ht.2.1, pieces_one (by decide)]
  unfold readRequest
  rw [List.append_assoc, readLine_line h10, N.repair_valid _ hv]
  dsimp only
  rw [hp]
  dsimp only
  rw [ite_eq_left (by decide)]
  simp only [List.append_assoc]
  rw [readHeaders_written hw _ (length_headers _ _)]
  simp only [bind, Except.bind, List.nil_append]
  unfold Request.readBack
  generalize (written r.headers r.body (needsLength r)).map trimmed = hs
  cases readBody N (r.body ++ rest) hs false <;> rfl

/-- `read_request` reads what `write_request` wrote (std.http-messages), for a request whose own
headers say nothing false of its body.

Missing from std.http-messages: that each writer raises `Io` when the connection can't be
written. -/
theorem readRequest_written {r : Request} (hu : r.Utf8 N) (hb : Framed N r.headers r.body)
    {text : Text} (h : writeRequest r = .ok text) (rest : List Nat) :
    readRequest N (text ++ rest) =
      .ok ({ r with headers := r.readBack }, rest) := by
  rw [readRequest_head hu h, Request.readBack, readBody_written hb (fun h => ⟨?_, rfl⟩)]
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
    (hu : ∀ h ∈ r.headers, N.valid h.1 ∧ N.valid h.2) (hb : Framed N r.headers r.body)
    (hn : bodiless method r.status = true → r.body = []) {text : Text}
    (h : writeResponse r = .ok text) (rest : List Nat) :
    readResponse N (text ++ rest) method =
      .ok ({ r with headers := (written r.headers r.body true).map trimmed }, rest) := by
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
  obtain ⟨hw, rfl⟩ := written_of_ok h hu
  unfold readResponse
  rw [List.append_assoc, readLine_line fun h => (hall 10 h).2 rfl,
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
